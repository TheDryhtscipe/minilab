"""The `minilab` command line.

`run` starts a run and `resume` continues one (both through
`minilab.pipeline.drive`); `report` prints a run's cost report; `queue` and
`review` show the human queue and store verdicts. `grade package`, `grade
propose`, `grade show`, and `grade tally` grade the benchmark
(`minilab.grade`); they write only to a sealed directory outside every
repository. Every command that reads
runs takes `--root`, the directory that holds `runs/` and `state/` (by default
the current directory).
"""

import json
import random
from datetime import UTC, date, datetime
from pathlib import Path
from typing import Annotated, Literal

import typer
from pydantic import JsonValue

from minilab.grade import (
    CONFIRMATIONS,
    DEFAULT_TIMEOUT_S,
    GradeBudgetExceeded,
    GradeBusy,
    GraderNotIsolated,
    GradingIncomplete,
    PackageExists,
    UnsealedOutput,
    apply_rule,
    batches,
    build_package,
    check_isolated,
    check_sealed_dir,
    format_proposals,
    load_complete,
    load_hidden,
    load_key,
    load_package,
    propose,
    record_tally,
    spent_tokens,
    tally,
    write_package,
)
from minilab.ledger import CostReport, Ledger, cost_report
from minilab.memory import McpTransport, MemoryClient
from minilab.models.adapter import FamilyRetired, NoChecker, backends_for
from minilab.models.backends import ModelUnavailable
from minilab.pipeline import (
    BenchmarkRefused,
    DriverSettings,
    RunBusy,
    RunOutcome,
    default_runners,
    drive,
    load_settings,
    start_run,
)
from minilab.queue import NotInQueue, QueueItem, Verdict, mark_shown, queue_items
from minilab.queue import review as review_item
from minilab.records import RETIRED_FAMILIES, Family, RecordStore, Stage, run_of
from minilab.referee import (
    RefereePacket,
    SameFamilyReferee,
    export_run_packet,
    export_standalone_packet,
    format_referee_prompt,
    import_run_verdicts,
    import_standalone_verdicts,
    summarize_standalone_verdicts,
)
from minilab.run import (
    DEFAULT_MODELS,
    ManifestExists,
    MemoryPolicy,
    RunManifest,
    default_models,
    load_manifest,
)
from minilab.scheduler import Pair, Scheduler, all_pairs, canonical_pair

app = typer.Typer(no_args_is_help=True, help="Minilab: a filter-first search loop.")

RootOption = Annotated[
    Path | None,
    typer.Option("--root", help="Directory that holds runs/ (default: the current directory)."),
]


def _root(root: Path | None) -> Path:
    return Path.cwd() if root is None else root


def _json(value: JsonValue) -> str:
    return json.dumps(value, indent=2, ensure_ascii=False)


def _section(title: str, body: str) -> str:
    text = body.strip() or "(none)"
    indented = "\n".join(f"    {line}" for line in text.splitlines())
    return f"  {title}:\n{indented}"


def format_item(position: int, item: QueueItem) -> str:
    """Render one queue item for the terminal."""
    record = item.record
    stages = record.stages

    def data(stage: Stage, key: str) -> JsonValue:
        output = stages.get(stage)
        return None if output is None else output.data.get(key)

    roundtrip = data(Stage.formaliser, "roundtrip")
    audit = data(Stage.formaliser, "audit")
    referee = stages.get(Stage.referee)
    literature = stages.get(Stage.literature)
    evidence: list[str] = []
    for key in ("coverage", "certificate"):
        value = data(Stage.falsifier, key)
        if value is not None:
            evidence.append(f"{key}: {_json(value)}")
    for stage, output in stages.items():
        evidence.extend(f"{stage.value} file: {path}" for path in output.evidence)
    axioms = data(Stage.prover, "axioms")
    if axioms is not None:
        evidence.append(f"axioms: {_json(axioms)}")
    mechanism = data(Stage.falsifier, "mechanism")
    s = item.score
    compression = "n/a" if s.compression is None else f"{s.compression:.3g}"
    lines = [
        f"[{position}] {record.id}  {item.kind.value} ({record.status.value})  "
        f"pair {record.pair[0]} x {record.pair[1]}",
        _section("Statement", record.statement),
        _section("Round-trip text", roundtrip if isinstance(roundtrip, str) else ""),
        _section("Hypothesis audit", "" if audit is None else _json(audit)),
        _section("Literature notes", "" if literature is None else literature.notes),
        _section("Evidence", "\n".join(evidence)),
    ]
    if referee is not None:
        delta = referee.data.get("novelty_delta")
        terms = referee.data.get("canonical_terms")
        delta_lines: list[str] = []
        if isinstance(delta, dict):
            closest = delta.get("closest_known")
            claimed = delta.get("claimed_delta")
            if isinstance(closest, str) and closest.strip():
                delta_lines.append(f"closest known: {closest}")
            if isinstance(claimed, str) and claimed.strip():
                delta_lines.append(f"claimed delta: {claimed}")
        if isinstance(terms, list) and terms:
            shown_terms = ", ".join(str(t) for t in terms)
            delta_lines.append(f"canonical terms: {shown_terms}")
        if delta_lines:
            lines.append(_section("Novelty delta", "\n".join(delta_lines)))
    if mechanism is not None:
        lines.append(_section("Mechanism", _json(mechanism)))
    if data(Stage.triviality, "held") is True:
        proof = data(Stage.triviality, "proof")
        reasons = data(Stage.triviality, "hold_reasons")
        listed = reasons if isinstance(reasons, list) else ["(the reasons could not be read)"]
        corollary = data(Stage.triviality, "corollary_of")
        lines.append(
            _section(
                "Held: the triviality screen proved it, but the formalisation was flagged",
                f"proved by: {data(Stage.triviality, 'proved_by')}"
                + (f" (corollary of {corollary})" if isinstance(corollary, str) else "")
                + "\n"
                f"proof:\n{proof if isinstance(proof, str) else _json(proof)}\n"
                "flags:\n" + "\n".join(f"- {r}" for r in listed),
            )
        )
    if data(Stage.prover, "held") is True:
        proof = data(Stage.prover, "proof")
        reasons = data(Stage.prover, "hold_reasons")
        listed = reasons if isinstance(reasons, list) else ["(the reasons could not be read)"]
        weakened = data(Stage.prover, "weakened_statement")
        lines.append(
            _section(
                "Held: the prover proved it, but the proof is not of the statement as "
                "formalised, the Comparator gate did not accept it, or the formalisation "
                "was flagged",
                (f"statement proved:\n{weakened}\n" if isinstance(weakened, str) else "")
                + f"proof:\n{proof if isinstance(proof, str) else _json(proof)}\n"
                "flags:\n" + "\n".join(f"- {r}" for r in listed),
            )
        )
    lines.append(
        f"  Score: compression {compression}, near misses {s.near_misses or 'none'}, "
        f"library lemmas {len(s.library_lemmas)}"
    )
    queued = stages.get(Stage.queue)
    if queued is not None:
        lines.append(f"  Reviewed: {queued.data.get('verdict')} ({queued.data.get('note')})")
    return "\n".join(lines)


@app.command()
def queue(run_id: str, root: RootOption = None) -> None:
    """Show a run's queue items, best ranked first, and start their review clocks."""
    store = RecordStore(_root(root))
    items = queue_items(store, run_id)
    if not items:
        typer.echo(f"Run {run_id} has no queue items.")
        return
    mark_shown(store.root, run_id, [item.record.id for item in items], datetime.now(UTC))
    typer.echo("\n\n".join(format_item(n, item) for n, item in enumerate(items, start=1)))


@app.command()
def review(
    record_id: str,
    verdict: Annotated[Verdict, typer.Option("--verdict", help="Your verdict on the item.")],
    note: Annotated[str, typer.Option("--note", help="A note to store with it.")] = "",
    root: RootOption = None,
) -> None:
    """Store your verdict on a queue item and log the minutes since it was shown."""
    store = RecordStore(_root(root))
    try:
        ledger = Ledger(store, run_of(record_id))
        minutes = review_item(store, ledger, record_id, verdict, note)
    except (NotInQueue, ValueError, KeyError, FileNotFoundError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc
    typer.echo(f"Stored {verdict.value} for {record_id}; logged {minutes:.1f} minutes.")


DEFAULT_FAMILIES: tuple[Family, ...] = (Family.claude, Family.codex, Family.local)
"""A run's families unless `--families` says otherwise. The local model is needed
by the triviality screen."""


def choose_pairs(spec: str, *, count: int, state_path: Path, seed: int | None) -> list[Pair]:
    """The run's pairs: `auto` picks `count` distinct pairs with the scheduler;
    anything else is a JSON file holding a list of two-domain lists.

    Picking does not record visits; `run` records them once the run is saved.
    Raise ValueError for an unknown domain, a bad file, or too many pairs.
    """
    if spec == "auto":
        pool = all_pairs()
        if not 1 <= count <= len(pool):
            raise ValueError(f"--pair-count must be between 1 and {len(pool)}, not {count}")
        scheduler = Scheduler(state_path, random.Random(seed))
        picked: list[Pair] = []
        for _ in range(count):
            pair = scheduler.pick([p for p in pool if p not in picked])
            picked.append(pair)
        return picked
    raw: JsonValue = json.loads(Path(spec).read_text(encoding="utf-8"))
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{spec}: expected a non-empty JSON list of pairs")
    pairs: list[Pair] = []
    for item in raw:
        if not (
            isinstance(item, list) and len(item) == 2 and all(isinstance(d, str) for d in item)
        ):
            raise ValueError(f"{spec}: not a pair of domain names: {item!r}")
        a, b = item
        pairs.append(canonical_pair((str(a), str(b))))
    return pairs


def _families(text: str) -> tuple[Family, ...]:
    try:
        families = tuple(Family(name.strip()) for name in text.split(",") if name.strip())
    except ValueError as exc:
        raise typer.BadParameter(str(exc)) from exc
    retired = [f.value for f in families if f in RETIRED_FAMILIES]
    if retired:
        raise typer.BadParameter(f"retired, so a run may not use it: {', '.join(retired)}")
    return families


def _print_outcome(outcome: RunOutcome, root: Path) -> None:
    run_id = outcome.run_id
    if outcome.stopped is not None:
        typer.echo(f"Run {run_id} stopped: {outcome.stopped}")
    for skipped in outcome.skipped:
        typer.echo(f"Skipped {skipped.record_id} at {skipped.stage.value}: {skipped.error}")
    for pair in outcome.over_budget:
        typer.echo(f"Pair {pair[0]} x {pair[1]} reached its token budget.")
    if outcome.unsynced:
        typer.echo(f"{outcome.unsynced} finished records are not yet in MuninnDB; resume retries.")
    if outcome.waiting:
        typer.echo(
            f"{len(outcome.waiting)} record(s) waiting for interactive refereeing: "
            f"minilab referee export --run {run_id} --root {root}"
        )
    if outcome.finished:
        typer.echo(f"Run {run_id} finished. See the queue: minilab queue {run_id} --root {root}")
    else:
        typer.echo(
            f"Run {run_id} is not finished. Continue it: minilab resume {run_id} --root {root}"
        )


def _drive(store: RecordStore, run_id: str) -> RunOutcome:
    try:
        manifest = load_manifest(store.root, run_id)
        settings = load_settings(store, run_id)
        memory = MemoryClient(manifest, McpTransport())
        return drive(
            store,
            run_id,
            runners=default_runners(auto_referee=settings.auto_referee),
            memory=memory,
        )
    except (RunBusy, BenchmarkRefused, FileNotFoundError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc


@app.command()
def run(
    mode: Annotated[Literal["plain", "structured"], typer.Option("--mode")],
    budget_tokens_per_pair: Annotated[
        int, typer.Option("--budget-tokens-per-pair", min=1, help="Tokens per pair, all calls.")
    ],
    pairs: Annotated[
        str, typer.Option("--pairs", help="auto, or a JSON file of [domain, domain] lists.")
    ] = "auto",
    pair_count: Annotated[int, typer.Option("--pair-count", help="Pairs to pick with auto.")] = 1,
    memory: Annotated[MemoryPolicy, typer.Option("--memory")] = MemoryPolicy.blind,
    memory_before: Annotated[
        datetime | None,
        typer.Option("--memory-before", help="Read only memories made before this."),
    ] = None,
    literature_before: Annotated[
        datetime | None, typer.Option("--literature-before", formats=["%Y-%m-%d"])
    ] = None,
    families: Annotated[
        str, typer.Option("--families", help="Comma-separated families.")
    ] = ",".join(f.value for f in DEFAULT_FAMILIES),
    conjectures_per_family: Annotated[int, typer.Option("--conjectures-per-family")] = 4,
    run_id: Annotated[str | None, typer.Option("--run-id")] = None,
    seed: Annotated[int, typer.Option("--seed", help="Seeds pair picks and search.")] = 0,
    benchmark: Annotated[
        bool,
        typer.Option(
            "--benchmark", help="Refuse the run unless it meets the benchmark's blinding."
        ),
    ] = False,
    referee: Annotated[
        bool,
        typer.Option(
            "--referee/--no-referee",
            help="Gate records at Stage.referee before encoding.",
        ),
    ] = True,
    auto_referee: Annotated[
        bool,
        typer.Option(
            "--auto-referee/--interactive-referee",
            help="Run automated Codex refereeing instead of pausing for interactive import.",
        ),
    ] = False,
    root: RootOption = None,
) -> None:
    """Start a run: write its manifest, then generate and run every record's stages."""
    base = _root(root)
    store = RecordStore(base)
    state_path = base / "state" / "pairs.json"
    chosen_families = _families(families)
    try:
        chosen = choose_pairs(pairs, count=pair_count, state_path=state_path, seed=seed)
        before = memory_before
        if before is not None and before.tzinfo is None:
            before = before.replace(tzinfo=UTC)
        cap: date | None = None if literature_before is None else literature_before.date()
        manifest = RunManifest(
            run_id=run_id or f"{mode}-{datetime.now(UTC):%Y%m%d-%H%M%S}",
            mode=mode,
            pairs=tuple(chosen),
            memory_policy=memory,
            memory_before=before,
            literature_before=cap,
            budget_tokens_per_pair=budget_tokens_per_pair,
            families=chosen_families,
            models=default_models(chosen_families),
            started=datetime.now(UTC),
        )
        settings = DriverSettings(
            conjectures_per_family=conjectures_per_family,
            seed=seed,
            benchmark=benchmark,
            referee=referee,
            auto_referee=auto_referee,
        )
        start_run(store, manifest, settings)
    except (BenchmarkRefused, ManifestExists, ValueError, OSError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc
    if pairs == "auto":
        scheduler = Scheduler(state_path, random.Random(seed))
        for pair in manifest.pairs:
            scheduler.record_visit(pair)
    typer.echo(f"Started run {manifest.run_id} on {len(manifest.pairs)} pairs.")
    outcome = _drive(store, manifest.run_id)
    _print_outcome(outcome, base)
    if not outcome.finished:
        raise typer.Exit(code=2)


@app.command()
def resume(run_id: str, root: RootOption = None) -> None:
    """Continue a run from each record's last written stage."""
    base = _root(root)
    outcome = _drive(RecordStore(base), run_id)
    _print_outcome(outcome, base)
    if not outcome.finished:
        raise typer.Exit(code=2)


def format_report(report: CostReport) -> str:
    """The cost report as plain lines."""

    def per(value: float | None, unit: str) -> str:
        return "none reviewed" if value is None else f"{value:,.2f} {unit}"

    lines = [
        f"Run {report.run_id}",
        f"  reviewed survivors: {report.reviewed_survivors}",
        f"  total tokens: {report.total_tokens:,} ({report.unattributed_tokens:,} with no record)",
    ]
    if report.failed_tokens:
        lines.append(f"  of which failed calls: {report.failed_tokens:,} tokens")
    lines += [
        f"  machine hours: {report.machine_hours:.2f}; review hours: {report.review_hours:.2f}",
        f"  tokens per reviewed survivor: {per(report.tokens_per_reviewed_survivor, 'tokens')}",
        f"  hours per reviewed survivor: {per(report.hours_per_reviewed_survivor, 'hours')}",
    ]
    if report.family_cost_share:
        shares = ", ".join(
            f"{f.value} {v:.0%}" for f, v in sorted(report.family_cost_share.items())
        )
        lines.append(f"  share of tokens: {shares}")
    if report.family_survivor_share:
        shares = ", ".join(
            f"{f.value} {v:.0%}" for f, v in sorted(report.family_survivor_share.items())
        )
        lines.append(f"  share of reviewed survivors: {shares}")
    if report.has_estimates:
        lines.append("  Some token counts are estimates (a tool reported none).")
    return "\n".join(lines)


@app.command()
def report(run_id: str, root: RootOption = None) -> None:
    """Print a run's cost report: tokens and hours per reviewed survivor."""
    store = RecordStore(_root(root))
    try:
        ledger = Ledger(store, run_id)
        result = cost_report(store, ledger, run_id)
    except (FileNotFoundError, ValueError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc
    typer.echo(format_report(result))


# --- grading the benchmark (build plan Task 20) ---

grade_app = typer.Typer(
    no_args_is_help=True,
    help="Grade the benchmark's two queues against the sealed hidden set.",
)
app.add_typer(grade_app, name="grade")

OutOption = Annotated[
    Path,
    typer.Option("--out", help="The sealed grading directory, outside every repository."),
]


@grade_app.command("package")
def grade_package(
    first_run: str,
    second_run: str,
    hidden: Annotated[Path, typer.Option("--hidden", help="The sealed hidden set (hidden.json).")],
    out: OutOption,
    root: RootOption = None,
) -> None:
    """Write the blind package and its key for two runs' queues. Reads the runs, never writes."""
    store = RecordStore(_root(root))
    try:
        check_sealed_dir(out, store.root)
        package, key = build_package(
            store, (first_run, second_run), load_hidden(hidden), random.SystemRandom()
        )
        write_package(out, package, key)
    except (UnsealedOutput, PackageExists, ValueError, OSError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc
    typer.echo(
        f"Wrote the blind package to {out}: {len(package.items)} queue items, "
        f"{len(package.hidden)} hidden results, {len(batches(package))} batches. "
        "The key is in key.json there."
    )


@grade_app.command("propose")
def grade_propose(
    out: OutOption,
    budget_tokens: Annotated[
        int, typer.Option("--budget-tokens", min=1, help="Token cap over every grading call.")
    ],
    family: Annotated[
        Family, typer.Option("--family", help="The grader's family: never an author's.")
    ] = Family.codex,
    model: Annotated[
        str | None, typer.Option("--model", help="Model id (default: the family's default).")
    ] = None,
    timeout_s: Annotated[
        float, typer.Option("--timeout-s", min=1.0, help="Time limit of one call, in seconds.")
    ] = DEFAULT_TIMEOUT_S,
    root: RootOption = None,
) -> None:
    """Have a model propose matches for each batch not yet stored. Prints counts only."""
    try:
        check_sealed_dir(out, _root(root))
        check_isolated(family)
        backend = backends_for({family: model or DEFAULT_MODELS[family]})[family]
        results = propose(out, backend, token_cap=budget_tokens, timeout_s=timeout_s)
    except (
        UnsealedOutput,
        FamilyRetired,
        NoChecker,
        GraderNotIsolated,
        GradeBusy,
        GradeBudgetExceeded,
        ModelUnavailable,
        ValueError,
        KeyError,
        OSError,
    ) as exc:
        typer.echo(f"Stopped: {exc}", err=True)
        try:
            typer.echo(f"Tokens spent on grading so far: {spent_tokens(out):,}", err=True)
        except (ValueError, OSError):
            pass
        raise typer.Exit(code=2) from exc
    for result in results:
        kinds = [p.kind for p in result.proposals]
        typer.echo(
            f"{result.batch.name}: {kinds.count('strict')} strict and "
            f"{kinds.count('near_miss')} near-miss proposals; "
            f"{len(result.uncovered)} of {len(result.batch.hidden_ids)} hidden results got "
            f"neither a match nor a closest item "
            f"({result.tokens_in + result.tokens_out:,} tokens, {result.model})"
        )
    typer.echo(f"Tokens spent on grading: {spent_tokens(out):,}")


@grade_app.command("show")
def grade_show(out: OutOption) -> None:
    """Print the proposals with their texts, still blind: the key is not read."""
    try:
        text = format_proposals(load_package(out), load_complete(out))
    except (GradingIncomplete, ValueError, OSError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc
    typer.echo(text)


@grade_app.command("tally")
def grade_tally(
    out: OutOption,
    confirmed: Annotated[
        Path,
        typer.Option("--confirmed", help="JSON list of the user's verdicts on the proposals."),
    ],
    root: RootOption = None,
) -> None:
    """Unblind the confirmed matches, count them for each mode, and apply the decision rule.

    The first tally is kept in the sealed directory. A later one with other
    verdicts is refused.
    """
    store = RecordStore(_root(root))
    try:
        proposals = [p for result in load_complete(out) for p in result.proposals]
        verdicts = CONFIRMATIONS.validate_json(confirmed.read_bytes())
        counts = tally(store, load_key(out), proposals, verdicts)
        outcome = apply_rule(counts["structured"], counts["plain"])
        by_pairings = apply_rule(counts["structured"], counts["plain"], by_pairings=True)
        record_tally(out, verdicts, counts, outcome)
    except (GradingIncomplete, UnsealedOutput, ValueError, KeyError, OSError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc
    for mode in ("plain", "structured"):
        count = counts[mode]
        typer.echo(
            f"Queue {count.label} = {count.run_id} ({mode}): {count.queue_size} items; "
            f"strict {count.strict}; near-miss {count.near_miss} "
            f"({count.near_miss_per_item} per item); confirmed pairings: "
            f"{count.strict_pairings} strict, {count.near_miss_pairings} near-miss"
        )
    typer.echo(f"The rule (doc-gmj) gives: {outcome.verdict}, clause {outcome.clause}.")
    typer.echo(f"  {outcome.reason}")
    if (by_pairings.verdict, by_pairings.clause) != (outcome.verdict, outcome.clause):
        typer.echo(
            "Counting confirmed pairings, not hidden results, the rule gives: "
            f"{by_pairings.verdict}, clause {by_pairings.clause}. The design does not say "
            "which count it means."
        )
    typer.echo("The decision is the user's.")


# --- interactive referee packet export and import ---

referee_app = typer.Typer(
    no_args_is_help=True,
    help="Export conjectures for interactive cross-family refereeing and import verdicts.",
)
app.add_typer(referee_app, name="referee")


@referee_app.command("export")
def referee_export(
    run_id: Annotated[
        str | None, typer.Option("--run", help="Run ID whose pending proposed records to export.")
    ] = None,
    input_path: Annotated[
        Path | None, typer.Option("--input", help="Standalone conjectures JSON file to export.")
    ] = None,
    out: Annotated[
        Path | None, typer.Option("--out", help="Write the JSON packet here (default: stdout).")
    ] = None,
    prompt_out: Annotated[
        Path | None,
        typer.Option("--prompt-out", help="Also write the paste-ready referee prompt text here."),
    ] = None,
    author_family: Annotated[
        Family | None,
        typer.Option("--author-family", help="Author family for standalone conjectures."),
    ] = None,
    author_model: Annotated[
        str | None,
        typer.Option("--author-model", help="Author model name for standalone conjectures."),
    ] = None,
    blind: Annotated[
        bool, typer.Option("--blind", help="Omit author family/model from the exported packet.")
    ] = False,
    root: RootOption = None,
) -> None:
    """Export a referee packet from a run or a standalone conjectures JSON file."""
    if (run_id is None) == (input_path is None):
        typer.echo("Error: pass exactly one of --run or --input.", err=True)
        raise typer.Exit(code=1)
    try:
        if run_id is not None:
            packet = export_run_packet(RecordStore(_root(root)), run_id, blind=blind)
        else:
            assert input_path is not None
            raw: object = json.loads(input_path.read_text(encoding="utf-8"))
            packet = export_standalone_packet(
                raw,
                author_family=author_family,
                author_model=author_model,
                blind=blind,
            )
    except (ValueError, OSError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc

    packet_json = packet.model_dump_json(indent=2)
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(packet_json + "\n", encoding="utf-8")
        typer.echo(f"Wrote {len(packet.items)} item(s) to {out}.")
    else:
        typer.echo(packet_json)

    if prompt_out is not None:
        prompt_out.parent.mkdir(parents=True, exist_ok=True)
        prompt_out.write_text(format_referee_prompt(packet) + "\n", encoding="utf-8")
        typer.echo(f"Wrote referee prompt to {prompt_out}.")


@referee_app.command("import")
def referee_import(
    verdicts_path: Annotated[
        Path, typer.Option("--verdicts", help="JSON file with the referee's verdicts.")
    ],
    run_id: Annotated[
        str | None, typer.Option("--run", help="Run ID to record Stage.referee verdicts into.")
    ] = None,
    packet_path: Annotated[
        Path | None, typer.Option("--packet", help="Standalone packet JSON exported earlier.")
    ] = None,
    out: Annotated[
        Path | None,
        typer.Option("--out", help="Write standalone import summary JSON here (default: stdout)."),
    ] = None,
    root: RootOption = None,
) -> None:
    """Import interactive cross-family referee verdicts into a run or standalone summary."""
    if (run_id is None) == (packet_path is None):
        typer.echo("Error: pass exactly one of --run or --packet.", err=True)
        raise typer.Exit(code=1)
    try:
        payload: object = json.loads(verdicts_path.read_text(encoding="utf-8"))
        if run_id is not None:
            results = import_run_verdicts(RecordStore(_root(root)), run_id, payload)
            counts = {"pass": 0, "folklore": 0, "untestable": 0}
            for output in results.values():
                if output.verdict == "pass":
                    counts["pass"] += 1
                elif output.verdict == "untestable_limit":
                    counts["untestable"] += 1
                else:
                    counts["folklore"] += 1
            typer.echo(
                f"Imported {len(results)} verdict(s) into {run_id}: "
                f"{counts['pass']} pass, {counts['folklore']} folklore, "
                f"{counts['untestable']} untestable."
            )
            return

        assert packet_path is not None
        packet = RefereePacket.model_validate_json(packet_path.read_bytes())
        results = import_standalone_verdicts(packet, payload)
        summary = summarize_standalone_verdicts(packet, results)
    except (SameFamilyReferee, ValueError, KeyError, OSError) as exc:
        typer.echo(f"Error: {exc}", err=True)
        raise typer.Exit(code=1) from exc

    text = json.dumps(summary, indent=2, ensure_ascii=False)
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text + "\n", encoding="utf-8")
        typer.echo(f"Wrote standalone referee summary to {out}.")
    else:
        typer.echo(text)
