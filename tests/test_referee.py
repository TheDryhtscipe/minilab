"""Tests for the pre-encoding hostile referee gate (Stage.referee, doc-rr3)."""

import json
import sys
from collections.abc import Mapping, Sequence
from datetime import UTC, datetime
from pathlib import Path

import pytest
from pydantic import JsonValue
from typer.testing import CliRunner

from minilab.cli import app, format_item
from minilab.ledger import Ledger
from minilab.models.adapter import Budget
from minilab.models.backends import Backend, ModelReply
from minilab.pipeline import (
    DriverSettings,
    StageContext,
    default_runners,
    drive,
    load_settings,
    next_stage,
    record_stages,
    start_run,
)
from minilab.queue import QueueItem, QueueKind, queue_items
from minilab.records import (
    Family,
    Provenance,
    Record,
    RecordStore,
    Stage,
    StageOutput,
    Status,
)
from minilab.referee import (
    NoveltyDelta,
    RefereeOutput,
    SameFamilyReferee,
    export_run_packet,
    export_standalone_packet,
    format_referee_prompt,
    import_run_verdicts,
    import_standalone_verdicts,
    referee_check,
    run_referee_stage,
)
from minilab.run import DEFAULT_MODELS, MemoryPolicy, RunManifest, default_models
from minilab.scheduler import Pair
from minilab.score import score

RUN = "run-ref"
PAIR: Pair = ("information-theory", "optimisation")
NOW = datetime(2026, 12, 8, 12, 0, tzinfo=UTC)
FIXTURE = Path(__file__).resolve().parent / "fixtures" / "referee_calibration.json"


class FakeBackend:
    """Scripted backend recording each call and returning queued replies."""

    def __init__(self, family: Family, model: str, replies: Sequence[str]) -> None:
        self.family = family
        self.model = model
        self._replies = list(replies)
        self.prompts: list[str] = []

    def run(
        self, prompt: str, *, cwd: Path, env: Mapping[str, str], timeout_s: float
    ) -> ModelReply:
        _ = (cwd, env, timeout_s)
        self.prompts.append(prompt)
        if not self._replies:
            raise AssertionError(f"unexpected call to {self.family.value}")
        return ModelReply(
            text=self._replies.pop(0),
            tokens_in=120,
            tokens_out=80,
            estimated=False,
            model=self.model,
        )


def _setup(
    tmp_path: Path,
    families: tuple[Family, ...] = (Family.claude, Family.codex),
    *,
    referee: bool = True,
) -> tuple[RecordStore, Ledger, Budget, Record]:
    store = RecordStore(tmp_path)
    manifest = RunManifest(
        run_id=RUN,
        mode="plain",
        pairs=(PAIR,),
        memory_policy=MemoryPolicy.blind,
        memory_before=None,
        literature_before=None,
        budget_tokens_per_pair=500_000,
        families=families,
        models=default_models(families),
        started=NOW,
    )
    start_run(store, manifest, DriverSettings(conjectures_per_family=1, referee=referee))
    record = Record(
        id=f"{RUN}.r1",
        run_id=RUN,
        pair=PAIR,
        mode="plain",
        statement="For every convex 1-Lipschitz f on {0,1}^n, Var f(X) <= (5 - 2*sqrt(2))/8.",
        objects=["discrete cube", "convex 1-Lipschitz function"],
        assumptions=["f is convex", "f is 1-Lipschitz"],
        domain_of_validity="n >= 1",
        instance_family="n in {1..4}",
        provenance=Provenance(family=Family.claude, model="claude-opus-5-5", prompt_hash="h"),
        stages={Stage.generator: StageOutput(written_at=NOW, data={"family": "claude"})},
    )
    store.create(record)
    ledger = Ledger(store, RUN)
    return store, ledger, Budget.from_manifest(manifest), record


def _draft_json(
    verdict: str = "pass",
    *,
    citation: str = "",
    short_proof: str = "",
) -> str:
    payload: dict[str, JsonValue] = {
        "canonical_terms": ["convex Poincare", "discrete hypercube"],
        "canonical_statement": "Sharp variance bound for convex Euclidean-Lipschitz functions.",
        "verdict": verdict,
        "rationale": f"verdict is {verdict}",
        "citation": citation,
        "short_proof": short_proof,
        "novelty_delta": {
            "closest_known": "Gaussian Poincare with constant 1",
            "claimed_delta": "Sharp constant (5 - 2*sqrt(2))/8 on {0,1}^n",
        },
    }
    return json.dumps(payload)


def _verify_json(decision: str = "uphold", reason: str = "checked") -> str:
    return json.dumps({"decision": decision, "reason": reason})


def test_pass_takes_one_call_and_leaves_proposed(tmp_path: Path) -> None:
    store, ledger, budget, record = _setup(tmp_path)
    claude = FakeBackend(Family.claude, "claude-opus-5-5", [])
    codex = FakeBackend(Family.codex, "gpt-6.2-astra", [_draft_json("pass")])
    backends: dict[Family, Backend] = {Family.claude: claude, Family.codex: codex}

    output = run_referee_stage(record.id, ledger=ledger, budget=budget, backends=backends)

    assert output.verdict == "pass"
    assert output.rejected is False
    assert output.referee_family is Family.codex
    assert output.verifier_family is None
    assert output.verified is None
    assert output.judged is True
    assert len(codex.prompts) == 1
    assert len(claude.prompts) == 0

    saved = store.load(record.id)
    assert saved.status is Status.proposed
    assert Stage.referee in saved.stages
    evidence_file = tmp_path / "runs" / RUN / "referee" / f"{record.id}.json"
    assert evidence_file.is_file()
    assert RefereeOutput.model_validate_json(evidence_file.read_text("utf-8")) == output


@pytest.mark.parametrize(
    ("verdict", "citation", "short_proof", "expected_status"),
    [
        ("known_textbook", "Nesterov Theorem 2.1.5", "", Status.folklore),
        (
            "paper_trivial",
            "Gaussian Poincare",
            "Apply grad bound <= 2||g-theta||.",
            Status.folklore,
        ),
        ("untestable_limit", "", "", Status.untestable),
    ],
)
def test_upheld_reject_sets_final_status_across_families(
    tmp_path: Path,
    verdict: str,
    citation: str,
    short_proof: str,
    expected_status: Status,
) -> None:
    store, ledger, budget, record = _setup(tmp_path)
    codex = FakeBackend(
        Family.codex,
        "gpt-6.2-astra",
        [_draft_json(verdict, citation=citation, short_proof=short_proof)],
    )
    claude = FakeBackend(Family.claude, "claude-opus-5-5", [_verify_json("uphold", "solid")])
    backends: dict[Family, Backend] = {Family.claude: claude, Family.codex: codex}

    output = run_referee_stage(record.id, ledger=ledger, budget=budget, backends=backends)

    assert output.verdict == verdict
    assert output.initial_verdict == verdict
    assert output.rejected is True
    assert output.referee_family is Family.codex
    assert output.verifier_family is Family.claude
    assert output.verified is True
    assert len(codex.prompts) == 1
    assert len(claude.prompts) == 1
    assert store.load(record.id).status is expected_status


def test_overturn_fails_open_to_proposed(tmp_path: Path) -> None:
    store, ledger, budget, record = _setup(tmp_path)
    codex = FakeBackend(
        Family.codex,
        "gpt-6.2-astra",
        [_draft_json("known_textbook", citation="Efron-Stein gives <= 4")],
    )
    claude = FakeBackend(
        Family.claude,
        "claude-opus-5-5",
        [_verify_json("overturn", "Efron-Stein gives 4, not the claimed 1/2.")],
    )
    backends: dict[Family, Backend] = {Family.claude: claude, Family.codex: codex}

    output = run_referee_stage(record.id, ledger=ledger, budget=budget, backends=backends)

    assert output.verdict == "pass"
    assert output.initial_verdict == "known_textbook"
    assert output.rejected is False
    assert output.verified is False
    assert "4, not" in output.verify_reason
    assert store.load(record.id).status is Status.proposed


def test_malformed_json_retries_once_then_fails_open(tmp_path: Path) -> None:
    _, ledger, budget, record = _setup(tmp_path)
    codex_ok = FakeBackend(
        Family.codex, "gpt-6.2-astra", ["not json", _draft_json("pass")]
    )
    claude_unused = FakeBackend(Family.claude, "claude-opus-5-5", [])
    recovered = referee_check(
        record,
        ledger=ledger,
        budget=budget,
        backends={Family.claude: claude_unused, Family.codex: codex_ok},
    )
    assert recovered.judged is True
    assert recovered.verdict == "pass"
    assert len(codex_ok.prompts) == 2

    codex_bad = FakeBackend(Family.codex, "gpt-6.2-astra", ["bad 1", "bad 2"])
    failed = referee_check(
        record,
        ledger=ledger,
        budget=budget,
        backends={Family.claude: claude_unused, Family.codex: codex_bad},
    )
    assert failed.judged is False
    assert failed.verdict == "pass"
    assert failed.rejected is False
    assert len(codex_bad.prompts) == 2


def test_missing_second_checker_fails_open(tmp_path: Path) -> None:
    # A run with only codex and local has no second checker when codex writes Call 1.
    store2 = RecordStore(tmp_path / "one_checker")
    manifest2 = RunManifest(
        run_id="one-chk",
        mode="plain",
        pairs=(PAIR,),
        memory_policy=MemoryPolicy.blind,
        memory_before=None,
        literature_before=None,
        budget_tokens_per_pair=500_000,
        families=(Family.codex, Family.local),
        models=default_models((Family.codex, Family.local)),
        started=NOW,
    )
    start_run(store2, manifest2, DriverSettings(conjectures_per_family=1, referee=True))
    rec2 = Record(
        id="one-chk.r1",
        run_id="one-chk",
        pair=PAIR,
        mode="plain",
        statement="stmt",
        objects=["x"],
        assumptions=["x > 0"],
        domain_of_validity="x > 0",
        instance_family="x in [0,1]",
        provenance=Provenance(family=Family.local, model="qwen3.5:4b", prompt_hash="h"),
    )
    store2.create(rec2)
    codex = FakeBackend(
        Family.codex,
        "gpt-6.2-astra",
        [_draft_json("known_textbook", citation="Folklore")],
    )
    local = FakeBackend(Family.local, "qwen3.5:4b", [])
    out = referee_check(
        rec2,
        ledger=Ledger(store2, "one-chk"),
        budget=Budget.from_manifest(manifest2),
        backends={Family.codex: codex, Family.local: local},
    )
    assert out.verdict == "pass"
    assert out.initial_verdict == "known_textbook"
    assert out.verified is False
    assert out.verifier_family is None
    assert len(local.prompts) == 0


def test_pipeline_folklore_stops_before_encoding_and_never_queues(tmp_path: Path) -> None:
    store, _, _, record = _setup(tmp_path, referee=True)
    calls: list[Stage] = []

    def referee_runner(rid: str, ctx: StageContext) -> None:
        calls.append(Stage.referee)
        ctx.ledger.store.write_stage(
            rid,
            Stage.referee,
            StageOutput(written_at=NOW, data={"verdict": "known_textbook", "rejected": True}),
            status=Status.folklore,
        )

    def encoding_runner(rid: str, ctx: StageContext) -> None:
        _ = (rid, ctx)
        calls.append(Stage.encoding)

    result = drive(
        store,
        RUN,
        runners={Stage.referee: referee_runner, Stage.encoding: encoding_runner},
    )
    assert result.finished
    assert calls == [Stage.referee]
    assert store.load(record.id).status is Status.folklore
    assert Stage.encoding not in store.load(record.id).stages
    assert queue_items(store, RUN) == []


def test_legacy_settings_without_referee_skip_referee_stage(tmp_path: Path) -> None:
    store, _, _, record = _setup(tmp_path, referee=False)
    settings_path = tmp_path / "runs" / RUN / "driver" / "settings.json"
    # Overwrite with exact legacy shape (no "referee" field).
    settings_path.write_text(
        '{\n  "conjectures_per_family": 4,\n  "seed": 0,\n  "benchmark": false\n}\n'
    )
    loaded = load_settings(store, RUN)
    assert loaded.referee is False
    assert next_stage(record, referee=loaded.referee) is Stage.encoding
    assert record_stages(referee=False) == (
        Stage.encoding,
        Stage.falsifier,
        Stage.literature,
        Stage.formaliser,
        Stage.triviality,
        Stage.prover,
    )

    seen: list[Stage] = []

    def ref_runner(rid: str, ctx: StageContext) -> None:
        _ = (rid, ctx)
        seen.append(Stage.referee)

    def enc_runner(rid: str, ctx: StageContext) -> None:
        seen.append(Stage.encoding)
        ctx.ledger.store.write_stage(
            rid,
            Stage.encoding,
            StageOutput(written_at=NOW, data={"agreed": False}),
            status=Status.abandoned,
        )

    drive(store, RUN, runners={Stage.referee: ref_runner, Stage.encoding: enc_runner})
    assert seen == [Stage.encoding]


def test_format_item_renders_novelty_delta_when_referee_present() -> None:
    coverage: dict[str, JsonValue] = {
        "space": "x in [0,1]",
        "dimensions": 1,
        "starts": 8,
        "worst_margin": "0.1",
        "worst_point": {"x": "0.5"},
        "uncovered": [],
    }
    rec = Record(
        id=f"{RUN}.q1",
        run_id=RUN,
        pair=PAIR,
        mode="plain",
        statement="Claim",
        objects=["x"],
        assumptions=["x >= 0"],
        domain_of_validity="x in [0,1]",
        instance_family="x in [0,1]",
        provenance=Provenance(family=Family.claude, model="m", prompt_hash="h"),
        status=Status.survived,
        stages={
            Stage.referee: StageOutput(
                written_at=NOW,
                data={
                    "canonical_terms": ["spectral gap", "spanning tree"],
                    "novelty_delta": {
                        "closest_known": "Generic O(n) bound",
                        "claimed_delta": "Dimension-free constant 1",
                    },
                },
            ),
            Stage.falsifier: StageOutput(written_at=NOW, data={"coverage": coverage}),
        },
    )
    rendered = format_item(1, QueueItem(record=rec, kind=QueueKind.survivor, score=score(rec)))
    assert "Novelty delta:" in rendered
    assert "closest known: Generic O(n) bound" in rendered
    assert "claimed delta: Dimension-free constant 1" in rendered
    assert "canonical terms: spectral gap, spanning tree" in rendered


def test_calibration_fixture_and_dry_run() -> None:
    scripts_dir = str(Path(__file__).resolve().parent.parent / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import calibrate_referee

    entries = calibrate_referee.load_fixture(FIXTURE)
    assert len(entries) == 28
    assert sum(1 for e in entries if e.expected == "reject") == 20
    assert sum(1 for e in entries if e.category == "nontrivial_open") == 6
    assert sum(1 for e in entries if e.category == "false_for_falsifier") == 2

    results = calibrate_referee.run_calibration(entries, dry_run=True)
    assert len(results) == 28
    assert all(r.matched for r in results)
    assert NoveltyDelta.model_fields.keys() == {"closest_known", "claimed_delta"}


def test_default_runners_pause_at_referee_by_default_and_resume_after_import(
    tmp_path: Path,
) -> None:
    store = RecordStore(tmp_path)
    manifest = RunManifest(
        run_id="run-wait",
        mode="plain",
        pairs=(PAIR,),
        memory_policy=MemoryPolicy.blind,
        memory_before=None,
        literature_before=None,
        budget_tokens_per_pair=500_000,
        families=(Family.claude, Family.codex),
        models=default_models((Family.claude, Family.codex)),
        started=NOW,
    )
    settings = DriverSettings(conjectures_per_family=2)
    assert settings.referee is True
    assert settings.auto_referee is False
    start_run(store, manifest, settings)

    r1 = Record(
        id="run-wait.r1",
        run_id="run-wait",
        pair=PAIR,
        mode="plain",
        statement="Open sharp constant bound",
        objects=["x"],
        assumptions=["x > 0"],
        domain_of_validity="x > 0",
        instance_family="x in (0, 1]",
        provenance=Provenance(family=Family.claude, model="claude-opus-5-5", prompt_hash="h"),
        stages={
            Stage.generator: StageOutput(
                written_at=NOW,
                data={
                    "closest_known": "Weak bound with constant 1/2",
                    "obstruction": "Standard Jensen loses factor sqrt(3)",
                },
            )
        },
    )
    r2 = Record(
        id="run-wait.r2",
        run_id="run-wait",
        pair=PAIR,
        mode="plain",
        statement="Folklore textbook bound",
        objects=["y"],
        assumptions=["y > 0"],
        domain_of_validity="y > 0",
        instance_family="y in (0, 1]",
        provenance=Provenance(family=Family.claude, model="claude-opus-5-5", prompt_hash="h"),
    )
    store.create(r1)
    store.create(r2)

    assert Stage.referee not in default_runners()
    assert Stage.referee in default_runners(auto_referee=True)

    paused = drive(
        store,
        "run-wait",
        runners=default_runners(),
        generator=lambda pair, family, n, earlier, ctx: [],
    )
    assert not paused.finished
    assert sorted(paused.waiting) == ["run-wait.r1", "run-wait.r2"]
    assert Stage.encoding not in store.load("run-wait.r1").stages

    packet = export_run_packet(store, "run-wait")
    assert [item.id for item in packet.items] == ["run-wait.r1", "run-wait.r2"]
    assert packet.items[0].closest_known == "Weak bound with constant 1/2"
    assert packet.items[0].obstruction == "Standard Jensen loses factor sqrt(3)"
    assert packet.items[0].author_family == Family.claude

    verdicts_payload: list[dict[str, JsonValue]] = [
        {
            "id": "run-wait.r1",
            "canonical_terms": ["sharp constant", "entropy bound"],
            "canonical_statement": "Exact sharp bound on x",
            "verdict": "pass",
            "rationale": "Exact constant is open",
            "citation": "",
            "short_proof": "",
            "novelty_delta": {
                "closest_known": "Weak 1/2 bound",
                "claimed_delta": "Sharp constant sqrt(3)/2",
            },
            "referee_family": "codex",
            "referee_model": "gpt-6.3-astra",
        },
        {
            "id": "run-wait.r2",
            "canonical_terms": ["elementary inequality"],
            "canonical_statement": "Standard textbook inequality",
            "verdict": "known_textbook",
            "rationale": "Standard result",
            "citation": "Cover & Thomas Theorem 2.6.3",
            "short_proof": "",
            "novelty_delta": {"closest_known": "Theorem 2.6.3", "claimed_delta": "none"},
            "referee_family": "codex",
            "referee_model": "gpt-6.3-astra",
        },
    ]
    imported = import_run_verdicts(store, "run-wait", verdicts_payload)
    assert imported["run-wait.r1"].verdict == "pass"
    assert imported["run-wait.r2"].verdict == "known_textbook"
    assert store.load("run-wait.r1").status is Status.proposed
    assert store.load("run-wait.r2").status is Status.folklore
    assert (tmp_path / "runs" / "run-wait" / "referee" / "run-wait.r1.json").is_file()

    seen: list[tuple[str, Stage]] = []

    def stop_at_encoding(rid: str, ctx: StageContext) -> None:
        seen.append((rid, Stage.encoding))
        ctx.ledger.store.write_stage(
            rid,
            Stage.encoding,
            StageOutput(written_at=NOW, data={"agreed": False}),
            status=Status.abandoned,
        )

    resumed = drive(
        store,
        "run-wait",
        runners={Stage.encoding: stop_at_encoding},
        generator=lambda pair, family, n, earlier, ctx: [],
    )
    assert resumed.finished
    assert seen == [("run-wait.r1", Stage.encoding)]


def test_export_and_import_run_packet_enforces_cross_family_and_evidence(
    tmp_path: Path,
) -> None:
    store, _, _, record = _setup(tmp_path, referee=True)
    # Also add an untestable record that should not be exported.
    untestable = Record(
        id=f"{RUN}.u1",
        run_id=RUN,
        pair=PAIR,
        mode="plain",
        statement="No instance family",
        objects=["x"],
        assumptions=["x > 0"],
        domain_of_validity="x > 0",
        instance_family=None,
        provenance=Provenance(family=Family.claude, model="m", prompt_hash="h"),
    )
    store.create(untestable)

    blind_packet = export_run_packet(store, RUN, blind=True)
    assert [item.id for item in blind_packet.items] == [record.id]
    assert blind_packet.items[0].author_family is None

    same_family_verdict: list[dict[str, JsonValue]] = [
        {
            "id": record.id,
            "canonical_terms": ["t"],
            "canonical_statement": "s",
            "verdict": "pass",
            "rationale": "ok",
            "citation": "",
            "short_proof": "",
            "novelty_delta": {"closest_known": "k", "claimed_delta": "d"},
            "referee_family": "claude",
            "referee_model": "claude-opus-5-5",
        }
    ]
    with pytest.raises(SameFamilyReferee):
        import_run_verdicts(store, RUN, same_family_verdict)

    missing_citation: list[dict[str, JsonValue]] = [
        {
            "id": record.id,
            "canonical_terms": ["t"],
            "canonical_statement": "s",
            "verdict": "known_textbook",
            "rationale": "textbook",
            "citation": "",
            "short_proof": "",
            "novelty_delta": {"closest_known": "k", "claimed_delta": "none"},
            "referee_family": "gemini",
            "referee_model": "gemini-4-hydrogen",
        }
    ]
    with pytest.raises(ValueError, match="citation"):
        import_run_verdicts(store, RUN, missing_citation)


def test_export_and_import_standalone_conjectures_cli(tmp_path: Path) -> None:
    raw = tmp_path / "conjectures.json"
    raw.write_text(
        json.dumps(
            {
                "conjectures": [
                    {
                        "statement": "For all n >= 2, spectral gap >= 1/n^2.",
                        "objects": ["Laplacian", "spectral gap"],
                        "assumptions": ["G is connected"],
                        "domain_of_validity": "n >= 2",
                        "instance_family": "n: integer in 2..8",
                        "closest_known": "Cheeger inequality",
                        "obstruction": "Isoperimetric constant fails to separate cycle from path",
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    packet = export_standalone_packet(
        json.loads(raw.read_text(encoding="utf-8")),
        author_family=Family.gemini,
        author_model="gemini-4-hydrogen",
    )
    assert len(packet.items) == 1
    assert packet.items[0].id == "C01"
    prompt_text = format_referee_prompt(packet)
    assert "C01" in prompt_text
    assert "Cheeger inequality" in prompt_text

    runner = CliRunner()
    packet_path = tmp_path / "packet.json"
    prompt_path = tmp_path / "prompt.txt"
    out_export = runner.invoke(
        app,
        [
            "referee",
            "export",
            "--input",
            str(raw),
            "--author-family",
            "gemini",
            "--out",
            str(packet_path),
            "--prompt-out",
            str(prompt_path),
        ],
    )
    assert out_export.exit_code == 0, out_export.output
    assert packet_path.is_file() and prompt_path.is_file()

    verdicts_path = tmp_path / "verdicts.json"
    verdicts_path.write_text(
        json.dumps(
            {
                "verdicts": [
                    {
                        "id": "C01",
                        "canonical_terms": ["algebraic connectivity", "graph Laplacian"],
                        "canonical_statement": "lambda_2(L(G)) >= 1/n^2 for connected G",
                        "verdict": "paper_trivial",
                        "rationale": "Standard path-graph bound",
                        "citation": "Fiedler 1973",
                        "short_proof": "Compare with path P_n via spanning tree monotonicity.",
                        "novelty_delta": {"closest_known": "Fiedler 1973", "claimed_delta": "none"},
                        "referee_family": "claude",
                        "referee_model": "fable",
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    imported_out = tmp_path / "imported.json"
    out_import = runner.invoke(
        app,
        [
            "referee",
            "import",
            "--packet",
            str(packet_path),
            "--verdicts",
            str(verdicts_path),
            "--out",
            str(imported_out),
        ],
    )
    assert out_import.exit_code == 0, out_import.output
    summary = json.loads(imported_out.read_text(encoding="utf-8"))
    assert summary["counts"] == {"pass": 0, "folklore": 1, "untestable": 0}
    assert summary["passed"] == []
    standalone = import_standalone_verdicts(
        packet, json.loads(verdicts_path.read_text(encoding="utf-8"))
    )
    assert standalone["C01"].verdict == "paper_trivial"


def test_drive_respects_auto_referee_and_packet_validation_edge_cases(tmp_path: Path) -> None:
    store = RecordStore(tmp_path)
    manifest = RunManifest(
        run_id="run-auto",
        mode="plain",
        pairs=(PAIR,),
        memory_policy=MemoryPolicy.blind,
        memory_before=None,
        literature_before=None,
        budget_tokens_per_pair=500_000,
        families=(Family.claude, Family.codex),
        models=default_models((Family.claude, Family.codex)),
        started=NOW,
    )
    start_run(store, manifest, DriverSettings(conjectures_per_family=1, auto_referee=True))
    rec = Record(
        id="run-auto.r1",
        run_id="run-auto",
        pair=PAIR,
        mode="plain",
        statement="Open bound",
        objects=["x"],
        assumptions=["x > 0"],
        domain_of_validity="x > 0",
        instance_family="x in (0, 1]",
        provenance=Provenance(family=Family.claude, model="m", prompt_hash="h"),
    )
    store.create(rec)
    codex = FakeBackend(
        Family.codex,
        DEFAULT_MODELS[Family.codex],
        [_draft_json("known_textbook", citation="Classic Theorem 1")],
    )
    claude = FakeBackend(
        Family.claude, DEFAULT_MODELS[Family.claude], [_verify_json("uphold", "exact match")]
    )
    outcome = drive(
        store,
        "run-auto",
        backends={Family.claude: claude, Family.codex: codex},
        generator=lambda pair, family, n, earlier, ctx: [],
    )
    # Stage.referee ran automatically and set Status.folklore before encoding.
    assert outcome.finished
    assert store.load("run-auto.r1").status is Status.folklore
    assert Stage.referee in store.load("run-auto.r1").stages
    assert not outcome.waiting

    # Missing run fails on export and import; unknown / cross-run IDs raise ValueError.
    with pytest.raises(FileNotFoundError):
        export_run_packet(store, "missing-run")

    runner = CliRunner()
    res_missing = runner.invoke(
        app, ["referee", "export", "--run", "missing-run", "--root", str(tmp_path)]
    )
    assert res_missing.exit_code == 1

    # Add a pending run for error-handling and verify_decision tests.
    store2, _, _, rec2 = _setup(tmp_path / "run2", referee=True)
    with pytest.raises(ValueError, match="does not belong"):
        import_run_verdicts(
            store2,
            RUN,
            [
                {
                    "id": "other-run.r1",
                    "canonical_terms": ["t"],
                    "canonical_statement": "s",
                    "verdict": "pass",
                    "rationale": "ok",
                    "citation": "",
                    "short_proof": "",
                    "novelty_delta": {"closest_known": "k", "claimed_delta": "d"},
                    "referee_family": "codex",
                    "referee_model": "astra",
                }
            ],
        )
    with pytest.raises(ValueError, match="unknown record id"):
        import_run_verdicts(
            store2,
            RUN,
            [
                {
                    "id": f"{RUN}.missing",
                    "canonical_terms": ["t"],
                    "canonical_statement": "s",
                    "verdict": "pass",
                    "rationale": "ok",
                    "citation": "",
                    "short_proof": "",
                    "novelty_delta": {"closest_known": "k", "claimed_delta": "d"},
                    "referee_family": "codex",
                    "referee_model": "astra",
                }
            ],
        )
    with pytest.raises(ValueError, match="verifier_family"):
        import_run_verdicts(
            store2,
            RUN,
            [
                {
                    "id": rec2.id,
                    "canonical_terms": ["t"],
                    "canonical_statement": "s",
                    "verdict": "known_textbook",
                    "rationale": "known",
                    "citation": "Book Thm 1",
                    "short_proof": "",
                    "novelty_delta": {"closest_known": "Book Thm 1", "claimed_delta": "none"},
                    "referee_family": "codex",
                    "referee_model": "astra",
                    "verify_decision": "overturn",
                }
            ],
        )
    with pytest.raises(SameFamilyReferee, match="matches referee family"):
        import_run_verdicts(
            store2,
            RUN,
            [
                {
                    "id": rec2.id,
                    "canonical_terms": ["t"],
                    "canonical_statement": "s",
                    "verdict": "known_textbook",
                    "rationale": "known",
                    "citation": "Book Thm 1",
                    "short_proof": "",
                    "novelty_delta": {"closest_known": "Book Thm 1", "claimed_delta": "none"},
                    "referee_family": "codex",
                    "referee_model": "astra",
                    "verifier_family": "codex",
                    "verify_decision": "uphold",
                }
            ],
        )

    overturned = import_run_verdicts(
        store2,
        RUN,
        [
            {
                "id": rec2.id,
                "canonical_terms": ["t"],
                "canonical_statement": "s",
                "verdict": "known_textbook",
                "rationale": "known",
                "citation": "Book Thm 1",
                "short_proof": "",
                "novelty_delta": {"closest_known": "Book Thm 1", "claimed_delta": "none"},
                "referee_family": "codex",
                "referee_model": "astra",
                "verifier_family": "claude",
                "verify_decision": "overturn",
                "verify_reason": "Book Thm 1 has weaker constant.",
            }
        ],
    )
    assert overturned[rec2.id].verdict == "pass"
    assert overturned[rec2.id].verified is False
    assert store2.load(rec2.id).status is Status.proposed
