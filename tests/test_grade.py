"""Tests for benchmark grading (build plan doc-5wh, Task 20; design doc-gmj, "Grading").

The grader must not know which queue came from which mode, so the model sees
a blind package: queue items under opaque ids, with no run id, record id, or
mode. The key stays in the sealed folder. Proposals come from a family that
did not write the conjectures. A reply that cannot be read is never taken as
"no matches". The decision rule is applied to the matches the user confirmed.
"""

import json
import random
import stat
from collections.abc import Mapping
from datetime import UTC, datetime
from fractions import Fraction
from pathlib import Path

import pytest
from pydantic import JsonValue
from typer.testing import CliRunner

from minilab.cli import app
from minilab.grade import (
    Batch,
    BlindKey,
    BlindPackage,
    Confirmation,
    GradeBudgetExceeded,
    GradeBusy,
    GraderNotIsolated,
    GradingIncomplete,
    HiddenSet,
    PackageExists,
    Proposal,
    QueueTally,
    UnreadableReply,
    UnsealedOutput,
    apply_rule,
    batches,
    build_package,
    check_isolated,
    check_sealed_dir,
    format_proposals,
    grading_prompt,
    load_batches,
    load_complete,
    load_hidden,
    propose,
    read_reply,
    record_tally,
    spent_tokens,
    tally,
    write_package,
)
from minilab.models.adapter import NoChecker
from minilab.models.backends import ModelNotStarted, ModelReply, ModelUnavailable
from minilab.records import (
    Family,
    Provenance,
    Record,
    RecordStore,
    Stage,
    StageOutput,
    Status,
)
from minilab.run import DEFAULT_MODELS

RUN_P = "run-p"
RUN_S = "run-s"
IT_OPT = ("information-theory", "optimisation")
KER_PROB = ("kernels", "probability")
T0 = datetime(2026, 12, 14, 9, 0, tzinfo=UTC)

COVERAGE: dict[str, JsonValue] = {
    "space": "x in (0, 1)",
    "dimensions": 1,
    "starts": 8,
    "worst_margin": "0.01",
    "worst_point": {"x": "0.5"},
    "uncovered": [],
}


def _record(run: str, local: str, pair: tuple[str, str], mode: str) -> Record:
    return Record.model_validate(
        {
            "id": f"{run}.{local}",
            "run_id": run,
            "pair": pair,
            "mode": mode,
            "statement": f"Claim {local}: the functional F_{local} is convex.",
            "objects": [f"F_{local}"],
            "assumptions": [f"assumption of {local}"],
            "domain_of_validity": f"domain of {local}",
            "instance_family": "n in 1..4",
            "provenance": Provenance(family=Family.claude, model="m", prompt_hash="h"),
        }
    )


def _survivor(store: RecordStore, run: str, local: str, pair: tuple[str, str], mode: str) -> str:
    record = _record(run, local, pair, mode)
    store.create(record)
    store.write_stage(
        record.id,
        Stage.falsifier,
        StageOutput(written_at=T0, data={"coverage": COVERAGE}),
        status=Status.survived,
    )
    return record.id


def _ambiguous(store: RecordStore, run: str, local: str, pair: tuple[str, str], mode: str) -> str:
    record = _record(run, local, pair, mode)
    store.create(record)
    store.write_stage(
        record.id, Stage.encoding, StageOutput(written_at=T0), status=Status.ambiguous
    )
    return record.id


def _hidden_entry(n: int, pair: tuple[str, str]) -> dict[str, JsonValue]:
    return {
        "arxiv_id": f"2607.0000{n}",
        "first_version": "2026-07-02",
        "title": f"Hidden title {n}",
        "pair": list(pair),
        "theorem_ref": f"Theorem {n}",
        "statement": f"Hidden statement {n}: the bound B_{n} holds.",
        "gist": f"gist {n}",
        "notes": f"curator note {n}",
        "pair_fit": "good",
    }


@pytest.fixture
def hidden_path(tmp_path: Path) -> Path:
    path = tmp_path / "sealed-src" / "hidden.json"
    path.parent.mkdir()
    path.write_text(
        json.dumps(
            {
                "bead": "minilab-7dd19e",
                "curated": "2026-11-28",
                "date_floor": "2026-07-01",
                "version_policy": "statements from arXiv v1",
                "pairs": [list(IT_OPT), list(KER_PROB)],
                "entries": [
                    _hidden_entry(1, IT_OPT),
                    _hidden_entry(2, IT_OPT),
                    _hidden_entry(3, KER_PROB),
                ],
            }
        )
    )
    return path


@pytest.fixture
def hidden(hidden_path: Path) -> HiddenSet:
    return load_hidden(hidden_path)


@pytest.fixture
def store(tmp_path: Path) -> RecordStore:
    root = tmp_path / "repo"
    root.mkdir()
    store = RecordStore(root)
    _survivor(store, RUN_P, "p1", IT_OPT, "plain")
    _survivor(store, RUN_P, "p2", KER_PROB, "plain")
    _ambiguous(store, RUN_P, "p3", IT_OPT, "plain")
    _survivor(store, RUN_S, "s1", IT_OPT, "structured")
    _survivor(store, RUN_S, "s2", IT_OPT, "structured")
    _survivor(store, RUN_S, "s3", KER_PROB, "structured")
    return store


@pytest.fixture
def built(store: RecordStore, hidden: HiddenSet) -> tuple[BlindPackage, BlindKey]:
    return build_package(store, (RUN_P, RUN_S), hidden, random.Random(3))


@pytest.fixture
def sealed(tmp_path: Path) -> Path:
    return tmp_path / "sealed" / "grading"


class FakeGrader:
    """A backend that answers each prompt with the next canned reply, or raises."""

    def __init__(
        self,
        replies: list[str | BaseException],
        *,
        family: Family = Family.codex,
        tokens_in: int = 1000,
        tokens_out: int = 200,
    ) -> None:
        self.family = family
        self.model = DEFAULT_MODELS[family]
        self.replies = replies
        self.tokens_in = tokens_in
        self.tokens_out = tokens_out
        self.prompts: list[str] = []
        self.cwds: list[Path] = []

    def run(
        self, prompt: str, *, cwd: Path, env: Mapping[str, str], timeout_s: float
    ) -> ModelReply:
        self.prompts.append(prompt)
        self.cwds.append(cwd)
        reply = self.replies[len(self.prompts) - 1]
        if isinstance(reply, BaseException):
            raise reply
        return ModelReply(
            text=reply,
            tokens_in=self.tokens_in,
            tokens_out=self.tokens_out,
            estimated=False,
            model=self.model,
        )


NO_MATCH = '{"matches": [], "closest": []}'


def _item_of(key: BlindKey, record_id: str) -> str:
    return next(item for item, record in key.items.items() if record == record_id)


# --- the blind package ---


def test_package_names_no_run_record_or_mode(built: tuple[BlindPackage, BlindKey]) -> None:
    package, key = built
    text = package.model_dump_json()
    for leak in (RUN_P, RUN_S, '"mode"', "plain", "structured", '"A"', '"B"', "record"):
        assert leak not in text
    # The statements themselves are there, so the check above is not vacuous.
    assert "the functional F_" in text
    assert sorted(key.items.values()) == [
        f"{RUN_P}.p1", f"{RUN_P}.p2", f"{RUN_S}.s1", f"{RUN_S}.s2", f"{RUN_S}.s3"
    ]
    assert sorted(key.queues.values()) == [RUN_P, RUN_S]


def test_package_holds_queue_items_only(built: tuple[BlindPackage, BlindKey]) -> None:
    package, key = built
    assert len(package.items) == 5
    assert f"{RUN_P}.p3" not in key.items.values()
    assert "Claim p3" not in package.model_dump_json()


def test_package_leaves_out_arxiv_ids_and_curator_notes(
    built: tuple[BlindPackage, BlindKey],
) -> None:
    package, key = built
    text = package.model_dump_json()
    assert "2607.0000" not in text
    assert "curator note" not in text
    assert "Hidden statement 2" in text
    assert key.hidden == {"H01": "2607.00001", "H02": "2607.00002", "H03": "2607.00003"}


def test_item_ids_and_labels_do_not_follow_the_runs(store: RecordStore, hidden: HiddenSet) -> None:
    orders: set[tuple[str, ...]] = set()
    label_of_plain: set[str] = set()
    for seed in range(20):
        package, key = build_package(store, (RUN_P, RUN_S), hidden, random.Random(seed))
        orders.add(tuple(key.items[item.item_id] for item in package.items))
        label_of_plain.add(next(label for label, run in key.queues.items() if run == RUN_P))
        assert [item.item_id for item in package.items] == ["Q01", "Q02", "Q03", "Q04", "Q05"]
    assert len(orders) > 5
    assert label_of_plain == {"A", "B"}


def test_package_records_the_authors_families(built: tuple[BlindPackage, BlindKey]) -> None:
    assert built[0].author_families == (Family.claude,)


def test_load_hidden_refuses_an_unknown_field(hidden_path: Path) -> None:
    data = json.loads(hidden_path.read_text())
    data["entries"][0]["surprise"] = "x"
    hidden_path.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="surprise"):
        load_hidden(hidden_path)


# --- where grading output may live ---


def test_output_inside_the_root_is_refused(tmp_path: Path) -> None:
    root = tmp_path / "repo"
    (root / "runs").mkdir(parents=True)
    with pytest.raises(UnsealedOutput):
        check_sealed_dir(root / "grading", root)
    with pytest.raises(UnsealedOutput):
        check_sealed_dir(root, root)


def test_output_inside_a_git_work_tree_is_refused(tmp_path: Path) -> None:
    other = tmp_path / "other-repo"
    (other / ".git").mkdir(parents=True)
    (other / ".git" / "HEAD").write_text("ref: refs/heads/main\n")
    with pytest.raises(UnsealedOutput):
        check_sealed_dir(other / "docs" / "grading", tmp_path / "repo")


def test_output_inside_a_linked_work_tree_is_refused(tmp_path: Path) -> None:
    linked = tmp_path / "linked"
    linked.mkdir()
    (linked / ".git").write_text("gitdir: /somewhere/.git/worktrees/linked\n")
    with pytest.raises(UnsealedOutput):
        check_sealed_dir(linked / "grading", tmp_path / "repo")


def test_an_empty_dot_git_folder_is_not_a_work_tree(tmp_path: Path) -> None:
    stray = tmp_path / "stray"
    (stray / ".git").mkdir(parents=True)
    check_sealed_dir(stray / "grading", tmp_path / "repo")


def test_output_outside_any_repo_is_accepted(tmp_path: Path) -> None:
    check_sealed_dir(tmp_path / "sealed" / "grading", tmp_path / "repo")


def test_write_package_is_private_and_never_rewrites_the_key(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    package, key = built
    write_package(sealed, package, key)
    assert stat.S_IMODE((sealed / "key.json").stat().st_mode) == 0o600
    assert stat.S_IMODE((sealed / "package.json").stat().st_mode) == 0o600
    assert stat.S_IMODE(sealed.stat().st_mode) == 0o700
    before = (sealed / "key.json").read_bytes()
    with pytest.raises(PackageExists):
        write_package(sealed, package, key)
    assert (sealed / "key.json").read_bytes() == before


# --- batches and prompts ---


def test_one_batch_per_pair_then_one_over_everything(built: tuple[BlindPackage, BlindKey]) -> None:
    package, _ = built
    made = batches(package)
    assert [b.name for b in made] == [
        "pair-information-theory--optimisation",
        "pair-kernels--probability",
        "all",
    ]
    assert made[0].hidden_ids == ("H01", "H02")
    assert len(made[0].item_ids) == 3
    assert made[2].hidden_ids == ("H01", "H02", "H03")
    assert len(made[2].item_ids) == 5


def test_prompt_holds_its_batch_and_nothing_else(built: tuple[BlindPackage, BlindKey]) -> None:
    package, key = built
    pair_batch = batches(package)[1]
    prompt = grading_prompt(package, pair_batch)
    assert "Hidden statement 3" in prompt
    assert "Hidden statement 1" not in prompt
    assert "Claim s3" in prompt and "Claim p2" in prompt
    assert "Claim s1" not in prompt
    assert _item_of(key, f"{RUN_S}.s3") in prompt
    assert "equivalent to the hidden result, or one that implies it" in prompt
    assert "the right objects and the right direction" in prompt
    assert "status: no counterexample found" in prompt
    for leak in (RUN_P, RUN_S, "2607.0000", "curator note"):
        assert leak not in prompt


# --- reading a reply ---

BATCH = Batch(name="b", hidden_ids=("H01", "H02"), item_ids=("Q01", "Q02"))


def test_read_reply_takes_matches_and_closest() -> None:
    reply = """Here is my answer.
```json
{"matches": [{"hidden": "H01", "item": "Q02", "kind": "near_miss", "reason": "weaker constant"}],
 "closest": [{"hidden": "H02", "item": "Q01", "why_not": "different object"},
             {"hidden": "H01", "item": null, "why_not": "n/a"}]}
```"""
    reading = read_reply(reply, BATCH)
    assert reading.proposals == (
        Proposal(hidden_id="H01", item_id="Q02", kind="near_miss", reason="weaker constant"),
    )
    assert [c.item_id for c in reading.closest] == ["Q01", None]


def test_read_reply_accepts_an_explicit_empty_list() -> None:
    assert read_reply(NO_MATCH, BATCH).proposals == ()


@pytest.mark.parametrize(
    "reply",
    [
        "I found no matches.",
        "{}",
        '{"closest": []}',
        '{"matches": "none"}',
        '{"matches": [{"hidden": "H09", "item": "Q01", "kind": "strict", "reason": "r"}]}',
        '{"matches": [{"hidden": "H01", "item": "Q07", "kind": "strict", "reason": "r"}]}',
        '{"matches": [{"hidden": "H01", "item": "Q01", "kind": "partial", "reason": "r"}]}',
        '{"matches": [{"hidden": "H01", "item": "Q01", "kind": "strict"}]}',
        '{"matches": [{"hidden": "H01", "item": "Q01", "kind": "strict", "reason": "  "}]}',
    ],
)
def test_a_reply_that_cannot_be_read_is_not_no_matches(reply: str) -> None:
    with pytest.raises(UnreadableReply):
        read_reply(reply, BATCH)


# --- proposing ---


def test_propose_runs_every_batch_and_stores_each_reply(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    package, key = built
    write_package(sealed, package, key)
    item = _item_of(key, f"{RUN_S}.s1")
    match = json.dumps(
        {"matches": [{"hidden": "H01", "item": item, "kind": "strict", "reason": "same bound"}]}
    )
    grader = FakeGrader([match, NO_MATCH, NO_MATCH])
    results = propose(sealed, grader, token_cap=100_000)
    assert [r.batch.name for r in results] == [b.name for b in batches(package)]
    assert results[0].proposals == (
        Proposal(hidden_id="H01", item_id=item, kind="strict", reason="same bound"),
    )
    assert results[0].reply == match
    assert len(grader.prompts) == 3
    assert load_batches(sealed) == results
    assert spent_tokens(sealed) == 3 * 1200
    # Each call ran in its own empty directory, which is gone afterwards.
    assert len(set(grader.cwds)) == 3 and not any(cwd.exists() for cwd in grader.cwds)


def test_propose_does_not_repeat_a_stored_batch(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    failing = FakeGrader([NO_MATCH, ModelUnavailable("usage limit")])
    with pytest.raises(ModelUnavailable):
        propose(sealed, failing, token_cap=100_000)
    assert [r.batch.name for r in load_batches(sealed)] == [batches(built[0])[0].name]
    again = FakeGrader([NO_MATCH, NO_MATCH])
    results = propose(sealed, again, token_cap=100_000)
    assert len(again.prompts) == 2
    assert len(results) == 3


def test_a_failed_call_counts_towards_the_cap(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    failing = FakeGrader([ModelUnavailable("boom", tokens_in=50_000, tokens_out=50)])
    with pytest.raises(ModelUnavailable):
        propose(sealed, failing, token_cap=100_000)
    assert spent_tokens(sealed) == 50_050


def test_a_failed_call_that_reports_nothing_is_charged_its_reservation(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    failing = FakeGrader([ModelUnavailable("cut off")])
    with pytest.raises(ModelUnavailable):
        propose(sealed, failing, token_cap=100_000, reserve_output_tokens=4_000)
    assert spent_tokens(sealed) > 4_000


def test_propose_stops_before_a_call_that_could_pass_the_cap(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    grader = FakeGrader([NO_MATCH, NO_MATCH, NO_MATCH], tokens_in=3_000, tokens_out=1_000)
    with pytest.raises(GradeBudgetExceeded):
        propose(sealed, grader, token_cap=8_000, reserve_output_tokens=4_000)
    # The first call fits (prompt estimate + 4,000 <= 8,000); after it 4,000 are spent,
    # and the second call's 4,000 reservation plus its prompt no longer fits.
    assert len(grader.prompts) == 1
    assert spent_tokens(sealed) == 4_000


def test_an_unreadable_reply_is_kept_charged_and_not_stored_as_a_batch(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    grader = FakeGrader(["No matches, I think."])
    with pytest.raises(UnreadableReply):
        propose(sealed, grader, token_cap=100_000)
    assert load_batches(sealed) == []
    assert spent_tokens(sealed) == 1200
    kept = list((sealed / "unreadable").iterdir())
    assert len(kept) == 1 and kept[0].read_text() == "No matches, I think."


def test_the_authors_family_may_not_grade(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    grader = FakeGrader([NO_MATCH] * 3, family=Family.claude)
    with pytest.raises(NoChecker):
        propose(sealed, grader, token_cap=100_000)
    assert grader.prompts == []


# --- the tally and the decision rule ---


def _proposal(hidden_id: str, item_id: str, kind: str = "strict") -> Proposal:
    return Proposal.model_validate(
        {"hidden_id": hidden_id, "item_id": item_id, "kind": kind, "reason": "r"}
    )


def _confirm(hidden_id: str, item_id: str, verdict: str) -> Confirmation:
    return Confirmation.model_validate(
        {"hidden_id": hidden_id, "item_id": item_id, "verdict": verdict}
    )


def test_tally_counts_confirmed_matches_by_mode(
    store: RecordStore, built: tuple[BlindPackage, BlindKey]
) -> None:
    _, key = built
    s1, s2, s3 = (_item_of(key, f"{RUN_S}.{n}") for n in ("s1", "s2", "s3"))
    p1 = _item_of(key, f"{RUN_P}.p1")
    proposals = [
        _proposal("H01", s1),
        _proposal("H01", s2),
        _proposal("H02", s2, "near_miss"),
        _proposal("H03", s3),
        _proposal("H01", p1),
    ]
    confirmations = [
        _confirm("H01", s1, "strict"),
        _confirm("H01", s2, "near_miss"),  # H01 is already a strict match in this queue
        _confirm("H02", s2, "near_miss"),
        _confirm("H03", s3, "rejected"),
        _confirm("H01", p1, "near_miss"),  # the user downgraded it
    ]
    result = tally(store, key, proposals, confirmations)
    structured, plain = result["structured"], result["plain"]
    assert (structured.run_id, structured.queue_size) == (RUN_S, 3)
    assert (structured.strict, structured.near_miss) == (1, 1)
    assert structured.near_miss_per_item == Fraction(1, 3)
    assert (plain.run_id, plain.queue_size) == (RUN_P, 2)
    assert (plain.strict, plain.near_miss) == (0, 1)
    assert plain.near_miss_per_item == Fraction(1, 2)
    assert structured.label != plain.label


def test_tally_needs_a_verdict_on_every_proposal(
    store: RecordStore, built: tuple[BlindPackage, BlindKey]
) -> None:
    _, key = built
    s1 = _item_of(key, f"{RUN_S}.s1")
    with pytest.raises(ValueError, match="H01"):
        tally(store, key, [_proposal("H01", s1)], [])


def _tally(mode: str, strict: int, near: int, size: int) -> QueueTally:
    return QueueTally.model_validate(
        {
            "label": "A" if mode == "plain" else "B",
            "run_id": f"run-{mode}",
            "mode": mode,
            "queue_size": size,
            "strict": strict,
            "near_miss": near,
        }
    )


@pytest.mark.parametrize(
    ("structured", "plain", "clause", "verdict"),
    [
        ((2, 0, 17), (1, 5, 10), "1", "scale_up"),
        ((3, 0, 17), (0, 0, 10), "1", "scale_up"),
        ((1, 9, 17), (0, 0, 10), "1-not-met", "no_scale_up"),  # ahead, but fewer than 2
        ((2, 9, 17), (3, 0, 10), "1-not-met", "no_scale_up"),
        ((0, 2, 17), (0, 1, 10), "2", "scale_up"),  # 2/17 > 1/10
        ((2, 2, 17), (2, 1, 10), "2", "scale_up"),
        ((0, 1, 17), (0, 1, 10), "2-not-met", "no_scale_up"),  # 1/17 < 1/10: no win on volume
        ((0, 0, 17), (0, 0, 10), "3", "inconclusive"),
        ((1, 17, 17), (1, 10, 10), "3", "inconclusive"),
    ],
)
def test_decision_rule(
    structured: tuple[int, int, int], plain: tuple[int, int, int], clause: str, verdict: str
) -> None:
    outcome = apply_rule(_tally("structured", *structured), _tally("plain", *plain))
    assert (outcome.clause, outcome.verdict) == (clause, verdict)


def test_rule_refuses_two_tallies_of_one_mode() -> None:
    with pytest.raises(ValueError):
        apply_rule(_tally("plain", 0, 0, 1), _tally("plain", 0, 0, 1))


# --- the command line ---


def test_cli_package_refuses_output_inside_the_root(store: RecordStore, hidden_path: Path) -> None:
    result = CliRunner().invoke(
        app,
        [
            "grade", "package", RUN_P, RUN_S,
            "--hidden", str(hidden_path),
            "--out", str(store.root / "grading"),
            "--root", str(store.root),
        ],
    )
    assert result.exit_code == 1
    assert not (store.root / "grading").exists()


def test_cli_package_writes_the_package_and_prints_no_key(
    store: RecordStore, hidden_path: Path, sealed: Path
) -> None:
    result = CliRunner().invoke(
        app,
        [
            "grade", "package", RUN_P, RUN_S,
            "--hidden", str(hidden_path),
            "--out", str(sealed),
            "--root", str(store.root),
        ],
    )
    assert result.exit_code == 0, result.output
    assert (sealed / "key.json").exists()
    assert "5 queue items" in result.output and "3 hidden results" in result.output
    assert RUN_P not in result.output and RUN_S not in result.output
    # The run directories are read only: nothing was written under them.
    assert not (store.root / "runs" / RUN_P / "queue").exists()


# --- findings of the code review (bead minilab-d2da52) ---


def test_package_refuses_a_run_with_no_records(store: RecordStore, hidden: HiddenSet) -> None:
    with pytest.raises(ValueError, match="run-typo has no records"):
        build_package(store, (RUN_P, "run-typo"), hidden, random.Random(0))


def test_package_refuses_one_run_twice(store: RecordStore, hidden: HiddenSet) -> None:
    with pytest.raises(ValueError, match="twice"):
        build_package(store, (RUN_P, RUN_P), hidden, random.Random(0))


def test_package_refuses_two_runs_of_one_mode(store: RecordStore, hidden: HiddenSet) -> None:
    _survivor(store, "run-q", "q1", IT_OPT, "plain")
    with pytest.raises(ValueError, match="one plain and one structured"):
        build_package(store, (RUN_P, "run-q"), hidden, random.Random(0))


def test_hidden_set_refuses_a_result_before_the_date_floor(hidden_path: Path) -> None:
    data = json.loads(hidden_path.read_text())
    data["entries"][0]["first_version"] = "2026-06-30"
    hidden_path.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="2026-06-30"):
        load_hidden(hidden_path)


def test_hidden_set_refuses_more_than_eight_pairs(hidden_path: Path) -> None:
    data = json.loads(hidden_path.read_text())
    domains = ["optimisation", "information-theory", "probability", "hd-statistics", "kernels"]
    data["pairs"] = [[a, b] for n, a in enumerate(domains) for b in domains[n + 1 :]][:9]
    hidden_path.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="8"):
        load_hidden(hidden_path)


def test_write_package_refuses_a_git_work_tree(
    built: tuple[BlindPackage, BlindKey], tmp_path: Path
) -> None:
    repo = tmp_path / "some-repo"
    (repo / ".git").mkdir(parents=True)
    (repo / ".git" / "HEAD").write_text("ref: refs/heads/main\n")
    with pytest.raises(UnsealedOutput):
        write_package(repo / "grading", *built)
    assert not (repo / "grading").exists()


def test_propose_refuses_a_directory_that_became_a_work_tree(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    (sealed.parent / ".git").mkdir()
    (sealed.parent / ".git" / "HEAD").write_text("ref: refs/heads/main\n")
    grader = FakeGrader([NO_MATCH] * 3)
    with pytest.raises(UnsealedOutput):
        propose(sealed, grader, token_cap=100_000)
    assert grader.prompts == []


def test_no_batch_without_items(store: RecordStore, hidden: HiddenSet) -> None:
    # A pair with hidden results and no queue item gets no batch of its own.
    only_it_opt = RecordStore(store.root.parent / "other")
    only_it_opt.root.mkdir()
    _survivor(only_it_opt, RUN_P, "p1", IT_OPT, "plain")
    _survivor(only_it_opt, RUN_S, "s1", IT_OPT, "structured")
    package, _ = build_package(only_it_opt, (RUN_P, RUN_S), hidden, random.Random(0))
    assert [b.name for b in batches(package)] == ["pair-information-theory--optimisation", "all"]
    # With no queue item at all there is nothing to grade.
    empty = RecordStore(store.root.parent / "empty")
    empty.root.mkdir()
    _ambiguous(empty, RUN_P, "p1", IT_OPT, "plain")
    _ambiguous(empty, RUN_S, "s1", IT_OPT, "structured")
    package, _ = build_package(empty, (RUN_P, RUN_S), hidden, random.Random(0))
    assert batches(package) == []


def test_only_a_checker_family_may_grade_even_with_no_items(
    store: RecordStore, hidden: HiddenSet, sealed: Path
) -> None:
    empty = RecordStore(store.root.parent / "empty")
    empty.root.mkdir()
    _ambiguous(empty, RUN_P, "p1", IT_OPT, "plain")
    _ambiguous(empty, RUN_S, "s1", IT_OPT, "structured")
    write_package(sealed, *build_package(empty, (RUN_P, RUN_S), hidden, random.Random(0)))
    grader = FakeGrader([], family=Family.local)
    with pytest.raises(NoChecker):
        propose(sealed, grader, token_cap=100_000)


def test_prompt_marks_a_refuted_item() -> None:
    from minilab.grade import BlindHidden, BlindItem
    from minilab.queue import QueueKind

    package = BlindPackage(
        hidden=(
            BlindHidden(hidden_id="H01", pair=IT_OPT, title="t", gist="g", statement="s"),
        ),
        items=(
            BlindItem(
                item_id="Q01", pair=IT_OPT, kind=QueueKind.kill, statement="x",
                objects=(), assumptions=(), domain_of_validity="d",
            ),
        ),
        author_families=(Family.claude,),
    )
    prompt = grading_prompt(package, batches(package)[0])
    assert "status: refuted" in prompt


def test_read_reply_refuses_two_answers_that_differ() -> None:
    reply = """Draft:
```json
{"matches": [], "closest": []}
```
Final:
```json
{"matches": [{"hidden": "H01", "item": "Q02", "kind": "strict", "reason": "same"}]}
```"""
    with pytest.raises(UnreadableReply, match="more than one"):
        read_reply(reply, BATCH)


def test_read_reply_refuses_one_pairing_as_two_kinds() -> None:
    reply = json.dumps(
        {
            "matches": [
                {"hidden": "H01", "item": "Q02", "kind": "strict", "reason": "a"},
                {"hidden": "H01", "item": "Q02", "kind": "near_miss", "reason": "b"},
            ]
        }
    )
    with pytest.raises(UnreadableReply, match="two kinds"):
        read_reply(reply, BATCH)


def test_read_reply_drops_closest_entries_outside_the_batch_and_counts_them() -> None:
    reply = json.dumps(
        {
            "matches": [],
            "closest": [
                {"hidden": "H01", "item": "Q01", "why_not": "x"},
                {"hidden": "H09", "item": "Q01", "why_not": "x"},
                {"hidden": "H02", "item": "Q44", "why_not": "x"},
                "not an object",
            ],
        }
    )
    reading = read_reply(reply, BATCH)
    assert [c.hidden_id for c in reading.closest] == ["H01"]
    assert reading.closest_dropped == 3


def test_a_batch_result_names_the_hidden_results_the_grader_passed_over(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    closest = [{"hidden": "H01", "item": None, "why_not": "x"}]
    first = json.dumps({"matches": [], "closest": closest})
    results = propose(sealed, FakeGrader([first, NO_MATCH, NO_MATCH]), token_cap=100_000)
    assert results[0].uncovered == ("H02",)
    assert results[2].uncovered == ("H01", "H02", "H03")


def test_a_call_that_never_started_is_not_charged(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    with pytest.raises(ModelNotStarted):
        propose(sealed, FakeGrader([ModelNotStarted("no login")]), token_cap=100_000)
    assert spent_tokens(sealed) == 0


@pytest.mark.parametrize("error", [KeyboardInterrupt(), RuntimeError("bug in the backend")])
def test_a_call_cut_off_by_any_error_is_charged(
    built: tuple[BlindPackage, BlindKey], sealed: Path, error: BaseException
) -> None:
    write_package(sealed, *built)
    with pytest.raises(type(error)):
        propose(sealed, FakeGrader([error]), token_cap=100_000, reserve_output_tokens=4_000)
    assert spent_tokens(sealed) > 4_000


def test_two_proposers_cannot_share_a_directory(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    import fcntl

    write_package(sealed, *built)
    grader = FakeGrader([NO_MATCH] * 3)
    with open(sealed / ".lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with pytest.raises(GradeBusy):
            propose(sealed, grader, token_cap=100_000)
    assert grader.prompts == []


def test_tally_needs_every_batch(built: tuple[BlindPackage, BlindKey], sealed: Path) -> None:
    write_package(sealed, *built)
    with pytest.raises(GradingIncomplete, match="pair-information-theory--optimisation"):
        load_complete(sealed)
    with pytest.raises(ModelUnavailable):
        failing = FakeGrader([NO_MATCH, NO_MATCH, ModelUnavailable("limit")])
        propose(sealed, failing, token_cap=10**6)
    with pytest.raises(GradingIncomplete, match="all"):
        load_complete(sealed)
    propose(sealed, FakeGrader([NO_MATCH]), token_cap=10**6)
    assert len(load_complete(sealed)) == 3


def test_tally_counts_the_queue_that_was_graded_and_refuses_a_changed_one(
    store: RecordStore, built: tuple[BlindPackage, BlindKey]
) -> None:
    _, key = built
    assert tally(store, key, [], [])["structured"].queue_size == 3
    _survivor(store, RUN_S, "s9", IT_OPT, "structured")
    with pytest.raises(ValueError, match="changed"):
        tally(store, key, [], [])


def test_tally_refuses_two_verdicts_on_one_pairing(
    store: RecordStore, built: tuple[BlindPackage, BlindKey]
) -> None:
    _, key = built
    s1 = _item_of(key, f"{RUN_S}.s1")
    with pytest.raises(ValueError, match="two verdicts"):
        tally(store, key, [], [_confirm("H01", s1, "strict"), _confirm("H01", s1, "rejected")])


def test_tally_refuses_an_id_the_key_does_not_hold(
    store: RecordStore, built: tuple[BlindPackage, BlindKey]
) -> None:
    _, key = built
    with pytest.raises(ValueError, match="Q99"):
        tally(store, key, [], [_confirm("H01", "Q99", "strict")])


def test_rule_by_pairings_can_differ_and_is_reported_apart() -> None:
    # Two structured items near one hidden result: 1 hidden result, 2 pairings.
    structured = QueueTally.model_validate(
        {"label": "B", "run_id": "run-s", "mode": "structured", "queue_size": 10,
         "strict": 0, "near_miss": 1, "near_miss_pairings": 2}
    )
    plain = QueueTally.model_validate(
        {"label": "A", "run_id": "run-p", "mode": "plain", "queue_size": 8,
         "strict": 0, "near_miss": 1, "near_miss_pairings": 1}
    )
    assert apply_rule(structured, plain).verdict == "no_scale_up"  # 1/10 < 1/8
    assert apply_rule(structured, plain, by_pairings=True).verdict == "scale_up"  # 2/10 > 1/8


def test_the_first_tally_is_recorded_and_other_verdicts_are_refused_later(
    store: RecordStore, built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    _, key = built
    write_package(sealed, *built)
    s1 = _item_of(key, f"{RUN_S}.s1")
    first = [_confirm("H01", s1, "near_miss")]
    counts = tally(store, key, [], first)
    outcome = apply_rule(counts["structured"], counts["plain"])
    record_tally(sealed, first, counts, outcome)
    record_tally(sealed, first, counts, outcome)  # the same verdicts again: nothing to refuse
    changed = [_confirm("H01", s1, "strict")]
    with pytest.raises(ValueError, match="already tallied"):
        record_tally(sealed, changed, counts, outcome)
    stored = json.loads((sealed / "tally.json").read_text())
    assert stored["confirmations"][0]["verdict"] == "near_miss"
    assert stored["outcome"]["verdict"] == "scale_up"


def test_proposals_can_be_shown_blind_without_the_key(
    built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    package, key = built
    write_package(sealed, package, key)
    item = _item_of(key, f"{RUN_S}.s1")
    match = json.dumps(
        {
            "matches": [{"hidden": "H01", "item": item, "kind": "strict", "reason": "same bound"}],
            "closest": [{"hidden": "H02", "item": item, "why_not": "another object"}],
        }
    )
    propose(sealed, FakeGrader([match, NO_MATCH, NO_MATCH]), token_cap=100_000)
    (sealed / "key.json").unlink()
    text = format_proposals(load_package_for_test(sealed), load_batches(sealed))
    assert "Hidden statement 1" in text and "Claim s1" in text and "same bound" in text
    assert "another object" in text
    assert "no match and no closest candidate" in text  # the batches that answered nothing
    for leak in (RUN_P, RUN_S, "2607.0000"):
        assert leak not in text


def load_package_for_test(out: Path) -> BlindPackage:
    from minilab.grade import load_package

    return load_package(out)


def test_cli_propose_refuses_output_inside_the_root(store: RecordStore) -> None:
    result = CliRunner().invoke(
        app,
        [
            "grade", "propose",
            "--out", str(store.root / "grading"),
            "--budget-tokens", "1000",
            "--root", str(store.root),
        ],
    )
    assert result.exit_code == 2
    assert "inside the root" in result.output


def test_cli_tally_unblinds_counts_and_records(
    store: RecordStore, built: tuple[BlindPackage, BlindKey], sealed: Path, tmp_path: Path
) -> None:
    package, key = built
    write_package(sealed, package, key)
    item = _item_of(key, f"{RUN_S}.s1")
    match = json.dumps(
        {"matches": [{"hidden": "H01", "item": item, "kind": "near_miss", "reason": "weaker"}]}
    )
    confirmed = tmp_path / "confirmed.json"
    confirmed.write_text(
        json.dumps([{"hidden_id": "H01", "item_id": item, "verdict": "near_miss"}])
    )
    args = ["grade", "tally", "--out", str(sealed), "--confirmed", str(confirmed),
            "--root", str(store.root)]
    early = CliRunner().invoke(app, args)
    assert early.exit_code == 1 and "not graded yet" in early.output
    propose(sealed, FakeGrader([match, NO_MATCH, NO_MATCH]), token_cap=100_000)
    result = CliRunner().invoke(app, args)
    assert result.exit_code == 0, result.output
    assert f"{RUN_S} (structured): 3 items; strict 0; near-miss 1" in result.output
    assert f"{RUN_P} (plain): 2 items; strict 0; near-miss 0" in result.output
    assert "scale_up, clause 2" in result.output
    assert (sealed / "tally.json").exists()


def test_cli_show_prints_the_proposals_blind(
    store: RecordStore, built: tuple[BlindPackage, BlindKey], sealed: Path
) -> None:
    write_package(sealed, *built)
    propose(sealed, FakeGrader([NO_MATCH, NO_MATCH, NO_MATCH]), token_cap=100_000)
    result = CliRunner().invoke(app, ["grade", "show", "--out", str(sealed)])
    assert result.exit_code == 0, result.output
    assert "No match was proposed" in result.output
    assert RUN_P not in result.output and RUN_S not in result.output


@pytest.mark.parametrize(
    "table",
    [
        {},
        {"codex": {"status": "normal runs only", "benchmark": False}},
        {"codex": {"status": "isolated", "benchmark": False}},
        {"codex": {"status": "leaked", "benchmark": True}},
    ],
)
def test_a_grader_whose_family_did_not_pass_the_isolation_probe_is_refused(
    table: dict[str, dict[str, JsonValue]],
) -> None:
    with pytest.raises(GraderNotIsolated, match="codex"):
        check_isolated(Family.codex, table)


def test_a_grader_whose_family_passed_the_isolation_probe_is_accepted() -> None:
    check_isolated(Family.codex, {"codex": {"status": "isolated", "benchmark": True}})


def test_cli_propose_checks_the_isolation_probe_before_any_call(
    store: RecordStore,
    built: tuple[BlindPackage, BlindKey],
    sealed: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    write_package(sealed, *built)
    def no_probe() -> dict[str, dict[str, JsonValue]]:
        return {}

    monkeypatch.setattr("minilab.grade.load_isolation", no_probe)
    # Family local can never grade, so no model runs even if the probe check were missing.
    result = CliRunner().invoke(
        app,
        [
            "grade", "propose",
            "--out", str(sealed),
            "--budget-tokens", "100000",
            "--family", "local",
            "--root", str(store.root),
        ],
    )
    assert result.exit_code == 2
    assert "did not pass the isolation probe" in result.output
