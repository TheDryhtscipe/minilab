"""Calibrate the pre-encoding hostile referee gate against the 28-record audit fixture.

Usage:
    uv run python scripts/calibrate_referee.py --dry-run
    uv run python scripts/calibrate_referee.py --limit 5
    uv run python scripts/calibrate_referee.py --ids g-0e791b3d,g-a803d3c7 --output out.json
"""

import json
import tempfile
from collections import Counter
from collections.abc import Mapping
from datetime import UTC, datetime
from pathlib import Path
from typing import Annotated, Literal, cast

import typer
from pydantic import BaseModel, ConfigDict, JsonValue

from minilab.ledger import Ledger
from minilab.models.adapter import Budget, default_backends
from minilab.models.backends import Backend, ModelReply
from minilab.pipeline import DriverSettings, start_run
from minilab.records import Family, Provenance, Record, RecordStore, Status
from minilab.referee import NoveltyDelta, RefereeOutput, referee_check
from minilab.run import DEFAULT_MODELS, FamilyModel, MemoryPolicy, RunManifest
from minilab.scheduler import canonical_pair

DEFAULT_FIXTURE = (
    Path(__file__).resolve().parent.parent / "tests" / "fixtures" / "referee_calibration.json"
)

app = typer.Typer(add_completion=False, help="Calibrate the pre-encoding hostile referee gate.")


class CalibrationEntry(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)

    record_id: str
    source_run: str
    pair: tuple[str, str]
    mode: Literal["plain", "structured"]
    statement: str
    objects: list[str]
    assumptions: list[str]
    domain_of_validity: str
    instance_family: str | None
    provenance_family: Family
    expected: Literal["pass", "reject"]
    category: Literal[
        "known_textbook",
        "paper_trivial",
        "untestable_limit",
        "nontrivial_open",
        "false_for_falsifier",
    ]
    audit_reason: str


class CalibrationResult(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)

    record_id: str
    expected: Literal["pass", "reject"]
    category: str
    actual: Literal["pass", "reject"]
    matched: bool
    verdict: str
    initial_verdict: str
    verified: bool | None
    overturned: bool
    tokens: int
    referee_output: RefereeOutput


class _DryRunBackend:
    """Offline mock backend used by `--dry-run` to exercise the full calibration loop."""

    def __init__(self, family: Family, model: str, expected_by_stmt: Mapping[str, str]) -> None:
        self.family = family
        self.model = model
        self._expected_by_stmt = expected_by_stmt

    def run(
        self, prompt: str, *, cwd: Path, env: Mapping[str, str], timeout_s: float
    ) -> ModelReply:
        _ = (cwd, env, timeout_s)
        if "Audit the proposed rejection" in prompt:
            payload: dict[str, JsonValue] = {
                "decision": "uphold",
                "reason": "Dry-run audit upheld the proposed rejection.",
            }
            return ModelReply(
                text=json.dumps(payload),
                tokens_in=200,
                tokens_out=60,
                estimated=True,
                model=self.model,
            )

        category = "nontrivial_open"
        for stmt, cat in self._expected_by_stmt.items():
            if stmt in prompt:
                category = cat
                break
        if category in ("known_textbook", "paper_trivial", "untestable_limit"):
            verdict = category
            citation = "Dry-run textbook citation" if verdict != "untestable_limit" else ""
            proof = "Dry-run 2-line proof." if verdict == "paper_trivial" else ""
        else:
            verdict = "pass"
            citation = ""
            proof = ""
        draft: dict[str, JsonValue] = {
            "canonical_terms": ["dry-run-term"],
            "canonical_statement": "Dry-run canonical statement.",
            "verdict": verdict,
            "rationale": "Dry-run classification.",
            "citation": citation,
            "short_proof": proof,
            "novelty_delta": {
                "closest_known": "Dry-run closest known",
                "claimed_delta": "Dry-run delta",
            },
        }
        return ModelReply(
            text=json.dumps(draft),
            tokens_in=500,
            tokens_out=150,
            estimated=True,
            model=self.model,
        )


def load_fixture(path: Path) -> list[CalibrationEntry]:
    raw: JsonValue = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, list):
        raise ValueError(f"{path}: expected a JSON list")
    return [CalibrationEntry.model_validate(item) for item in raw]


def _filter_entries(
    entries: list[CalibrationEntry], ids: str | None, limit: int | None
) -> list[CalibrationEntry]:
    selected = entries
    if ids is not None:
        needles = [part.strip() for part in ids.split(",") if part.strip()]
        selected = [
            e for e in selected if any(n == e.record_id or n in e.record_id for n in needles)
        ]
    if limit is not None:
        selected = selected[:limit]
    return selected


def run_calibration(
    entries: list[CalibrationEntry],
    *,
    dry_run: bool = False,
    claude_model: str = DEFAULT_MODELS[Family.claude],
    codex_model: str = DEFAULT_MODELS[Family.codex],
) -> list[CalibrationResult]:
    """Run `referee_check` on `entries` in a temporary store and return structured results."""
    pairs = tuple(dict.fromkeys(canonical_pair(e.pair) for e in entries))
    if not pairs:
        return []
    models = (
        FamilyModel(family=Family.claude, model=claude_model),
        FamilyModel(family=Family.codex, model=codex_model),
    )
    run_id = "cal-referee"
    with tempfile.TemporaryDirectory(prefix="minilab-cal-") as tmp:
        root = Path(tmp)
        store = RecordStore(root)
        manifest = RunManifest(
            run_id=run_id,
            mode="plain",
            pairs=pairs,
            memory_policy=MemoryPolicy.blind,
            memory_before=None,
            literature_before=None,
            budget_tokens_per_pair=5_000_000,
            families=(Family.claude, Family.codex),
            models=models,
            started=datetime.now(UTC),
        )
        start_run(store, manifest, DriverSettings(referee=True))
        ledger = Ledger(store, run_id)
        budget = Budget.from_manifest(manifest)

        backends: dict[Family, Backend]
        if dry_run:
            by_stmt = {e.statement: e.category for e in entries}
            backends = {
                Family.claude: _DryRunBackend(Family.claude, claude_model, by_stmt),
                Family.codex: _DryRunBackend(Family.codex, codex_model, by_stmt),
            }
        else:
            backends = default_backends(manifest)

        results: list[CalibrationResult] = []
        for idx, entry in enumerate(entries, start=1):
            local_id = f"c{idx:02d}"
            rid = f"{run_id}.{local_id}"
            record = Record(
                id=rid,
                run_id=run_id,
                pair=canonical_pair(entry.pair),
                mode=entry.mode,
                statement=entry.statement,
                objects=entry.objects,
                assumptions=entry.assumptions,
                domain_of_validity=entry.domain_of_validity,
                instance_family=entry.instance_family,
                provenance=Provenance(
                    family=entry.provenance_family,
                    model=claude_model if entry.provenance_family is Family.claude else codex_model,
                    prompt_hash="calibration",
                ),
                status=Status.proposed,
            )
            store.create(record)
            try:
                out = referee_check(record, ledger=ledger, budget=budget, backends=backends)
            except Exception as exc:
                out = RefereeOutput(
                    verdict="pass",
                    initial_verdict="pass",
                    rejected=False,
                    referee_family=Family.codex,
                    verifier_family=None,
                    verified=None,
                    novelty_delta=NoveltyDelta(closest_known="", claimed_delta=""),
                    judged=False,
                    notes=f"error: {exc}",
                )
            costs = ledger.costs(rid)
            tokens = sum(tc.tokens_in + tc.tokens_out for tc in costs.tokens.values())
            actual: Literal["pass", "reject"] = "reject" if out.rejected else "pass"
            results.append(
                CalibrationResult(
                    record_id=entry.record_id,
                    expected=entry.expected,
                    category=entry.category,
                    actual=actual,
                    matched=(actual == entry.expected),
                    verdict=out.verdict,
                    initial_verdict=out.initial_verdict,
                    verified=out.verified,
                    overturned=(out.initial_verdict != "pass" and not out.rejected),
                    tokens=tokens,
                    referee_output=out,
                )
            )
        return results


def _print_summary(results: list[CalibrationResult]) -> None:
    typer.echo(
        f"{'Record':48s} {'Category':20s} {'Exp':6s} {'Act':6s} {'Init':16s} {'Ver':5s} {'Tok':7s}"
    )
    typer.echo("-" * 116)
    for r in results:
        ver = "-" if r.verified is None else ("ok" if r.verified else "over")
        mark = "OK" if r.matched else "MISS"
        typer.echo(
            f"{r.record_id:48s} {r.category:20s} {r.expected:6s} {r.actual:6s} "
            f"{r.initial_verdict:16s} {ver:5s} {r.tokens:7,d} {mark}"
        )

    expected_rejects = [r for r in results if r.expected == "reject"]
    nontrivial = [r for r in results if r.category == "nontrivial_open"]
    false_claims = [r for r in results if r.category == "false_for_falsifier"]
    overturned = sum(1 for r in results if r.overturned)
    total_tokens = sum(r.tokens for r in results)

    typer.echo("\nSummary:")
    if expected_rejects:
        caught = sum(1 for r in expected_rejects if r.actual == "reject")
        typer.echo(
            f"  Reject recall:       {caught}/{len(expected_rejects)} "
            f"({100 * caught / len(expected_rejects):.1f}%)"
        )
        by_cat: Counter[str] = Counter()
        tot_cat: Counter[str] = Counter()
        for r in expected_rejects:
            tot_cat[r.category] += 1
            if r.actual == "reject":
                by_cat[r.category] += 1
        for cat in sorted(tot_cat):
            typer.echo(f"    - {cat:18s}: {by_cat[cat]}/{tot_cat[cat]}")
    if nontrivial:
        false_kills = sum(1 for r in nontrivial if r.actual == "reject")
        typer.echo(
            f"  Nontrivial false kills: {false_kills}/{len(nontrivial)} "
            f"(target 0/{len(nontrivial)})"
        )
    if false_claims:
        passed_to_falsifier = sum(1 for r in false_claims if r.actual == "pass")
        typer.echo(
            f"  False claims passed:    {passed_to_falsifier}/{len(false_claims)} "
            "(for falsifier)"
        )
    typer.echo(f"  Call-2 overturns:       {overturned}")
    mean_tok = total_tokens / len(results) if results else 0.0
    typer.echo(f"  Tokens:                 {total_tokens:,d} total ({mean_tok:,.0f} / record)")


@app.command()
def main(
    fixture: Annotated[
        Path, typer.Option("--fixture", help="Calibration fixture JSON.")
    ] = DEFAULT_FIXTURE,
    limit: Annotated[
        int | None, typer.Option("--limit", min=1, help="Run only the first N entries.")
    ] = None,
    ids: Annotated[
        str | None, typer.Option("--ids", help="Comma-separated record IDs or substrings.")
    ] = None,
    dry_run: Annotated[
        bool, typer.Option("--dry-run", help="Run with offline mock backends.")
    ] = False,
    output: Annotated[
        Path | None, typer.Option("--output", help="Optional path to write JSON results.")
    ] = None,
    claude_model: Annotated[str, typer.Option("--claude-model")] = DEFAULT_MODELS[Family.claude],
    codex_model: Annotated[str, typer.Option("--codex-model")] = DEFAULT_MODELS[Family.codex],
) -> None:
    """Evaluate the pre-encoding hostile referee gate on the calibration fixture."""
    entries = _filter_entries(load_fixture(fixture), ids, limit)
    if not entries:
        typer.echo("No matching calibration entries found.", err=True)
        raise typer.Exit(code=1)
    results = run_calibration(
        entries, dry_run=dry_run, claude_model=claude_model, codex_model=codex_model
    )
    _print_summary(results)
    if output is not None:
        payload: list[JsonValue] = [cast(JsonValue, r.model_dump(mode="json")) for r in results]
        output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        typer.echo(f"Wrote {len(results)} result(s) to {output}")


if __name__ == "__main__":
    app()
