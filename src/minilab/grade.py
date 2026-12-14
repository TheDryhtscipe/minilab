"""Grading the retrodiction benchmark (design doc-gmj, "Grading"; build plan Task 20).

Each mode's human queue is compared with the sealed hidden set. The grader
must not know which queue came from which mode, so grading works on a **blind
package**:

- every queue item of both runs, pooled and shuffled, under an opaque id
  (`Q01`, ...), with its statement, objects, assumptions, domain of validity,
  pair, and queue kind, and nothing else: no run id, record id, mode,
  provenance, or stage output;
- every hidden result under an opaque id (`H01`, ...), with its pair, title,
  gist, and statement, and without its arXiv id or the curator's notes.

The **key** maps item ids to record ids, hidden ids to arXiv ids, and the
labels `A` and `B` (drawn at random) to the two runs. The package, the key,
and everything else grading writes quote the hidden set, so they live in one
directory outside every repository (`check_sealed_dir`); files there are
private (mode 600).

`propose` has a model propose matches. The model is from a checker family
(Claude or Codex) and never from a family that wrote a conjecture
(`pick_checker`). It runs one batch per domain pair (that pair's hidden
results against that pair's items), then one batch over everything, which
also finds a match across pairs. One process at a time may propose in a
directory (`GradeBusy`). `check_isolated` refuses a grader whose family did
not pass the isolation probe; the `grade propose` command calls it first. Each call runs isolated
(`isolated_run`), is logged in `calls.jsonl`, and counts towards one token
cap for the whole grading; a call is refused if its prompt and output
reservation could pass the cap. Grading has no run manifest and no pair
budget, so it does not go through `adapter.call` or a run's ledger. A batch's
result is stored once and never asked for again, so a stopped grading can be
resumed. A reply that cannot be read raises `UnreadableReply` and is kept in
`unreadable/`: it never counts as "no matches".

A match is one of two kinds (the design's words): **strict**, the queue holds
a statement equivalent to the hidden result, or one that implies it; and
**near-miss**, the right objects and the right direction, with a weaker or
wrong statement. The user confirms or rejects each proposal. `tally` counts,
for each mode, the hidden results with a confirmed strict match, and those
with a confirmed near-miss and no strict match. It needs every batch to be
stored (`load_complete`), and it counts the queue that was graded: if a run's
queue has changed since the package was built, it refuses. `apply_rule`
applies the design's decision rule to the two tallies. The verdict it names is
the rule's reading; the decision is the user's. `record_tally` keeps the first
tally and its verdicts in the sealed directory and refuses a later tally with
other verdicts, so the matches cannot be re-judged once the modes are known.

The design does not say whether two items that match one hidden result count
once or twice. The tally counts hidden results, so a mode cannot win with
several variants of one near-miss; it also reports the pairings, and
`apply_rule(..., by_pairings=True)` gives the rule's reading for those.
"""

import fcntl
import json
import os
import random
import re
import tempfile
import time
from collections.abc import Generator, Iterable, Mapping, Sequence
from contextlib import contextmanager
from datetime import UTC, date, datetime
from fractions import Fraction
from pathlib import Path
from typing import Literal

from pydantic import (
    AwareDatetime,
    BaseModel,
    ConfigDict,
    Field,
    JsonValue,
    TypeAdapter,
    ValidationError,
    field_validator,
    model_validator,
)

from minilab.models.adapter import NoChecker, isolated_run, pick_checker
from minilab.models.backends import (
    Backend,
    ModelNotStarted,
    ModelUnavailable,
    estimate_tokens,
)
from minilab.pipeline import load_isolation
from minilab.queue import QueueKind, queue_items
from minilab.records import Family, Record, RecordId, RecordStore, RunId, run_of
from minilab.scheduler import Pair, canonical_pair

QueueLabel = Literal["A", "B"]
MatchKind = Literal["strict", "near_miss"]
Mode = Literal["plain", "structured"]
CallOutcome = Literal["stored", "failed", "unreadable"]

DEFAULT_RESERVE_OUTPUT_TOKENS = 32_000
"""The output a grading call reserves against the cap before it runs."""

DEFAULT_TIMEOUT_S = 1800.0
"""A grading call's time limit: the batch over everything is long."""

MAX_PAIRS = 8
"""The hidden set covers at most this many domain pairs (doc-gmj, "The hidden set")."""

CHECKER_FAMILIES: frozenset[Family] = frozenset({Family.claude, Family.codex})
"""The families that may grade. The local weak model is not a checker."""


class UnsealedOutput(Exception):
    """The grading directory is inside the root or a git work tree."""


class PackageExists(Exception):
    """The grading directory already holds a package or a key."""


class UnreadableReply(ValueError):
    """A grader's reply is not a readable list of matches. It is not "no matches"."""


class GradeBudgetExceeded(Exception):
    """The next grading call could pass the token cap; no call was made."""


class GradeBusy(Exception):
    """Another process is proposing matches in this directory."""


class GraderNotIsolated(Exception):
    """The grader's family did not pass the isolation probe."""


class GradingIncomplete(Exception):
    """A batch has no stored result yet, so the proposals are not all in."""


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


# --- the hidden set ---


class HiddenEntry(_Model):
    """One hidden result as the curator stored it (build plan Task 18)."""

    arxiv_id: str = Field(min_length=1)
    first_version: date
    title: str
    pair: Pair
    theorem_ref: str
    statement: str = Field(min_length=1)
    gist: str
    notes: str
    pair_fit: str

    @field_validator("pair")
    @classmethod
    def _canonical(cls, value: Pair) -> Pair:
        return canonical_pair(value)


class HiddenSet(_Model):
    bead: str
    curated: date
    date_floor: date
    version_policy: str
    pairs: tuple[Pair, ...]
    entries: tuple[HiddenEntry, ...] = Field(min_length=1)

    @model_validator(mode="after")
    def _within_the_benchmark(self) -> "HiddenSet":
        if len(self.pairs) > MAX_PAIRS:
            raise ValueError(f"{len(self.pairs)} pairs; the hidden set may cover {MAX_PAIRS}")
        listed = {canonical_pair(pair) for pair in self.pairs}
        for entry in self.entries:
            if entry.first_version < self.date_floor:
                raise ValueError(
                    f"{entry.arxiv_id} was first posted on {entry.first_version}, "
                    f"before {self.date_floor}"
                )
            if entry.pair not in listed:
                raise ValueError(f"{entry.arxiv_id} is for pair {entry.pair}, which is not listed")
        return self


def load_hidden(path: Path) -> HiddenSet:
    """Read the sealed hidden set. Raise `ValueError` if a field is missing or unknown."""
    return HiddenSet.model_validate_json(path.read_bytes())


# --- the blind package and its key ---


class BlindHidden(_Model):
    hidden_id: str
    pair: Pair
    title: str
    gist: str
    statement: str


class BlindItem(_Model):
    item_id: str
    pair: Pair
    kind: QueueKind
    statement: str
    objects: tuple[str, ...]
    assumptions: tuple[str, ...]
    domain_of_validity: str


class BlindPackage(_Model):
    """What a grader sees: nothing here tells the two runs apart."""

    hidden: tuple[BlindHidden, ...]
    items: tuple[BlindItem, ...]
    author_families: tuple[Family, ...]
    """The families that wrote the items. None of them may grade."""


class BlindKey(_Model):
    """What the package hides. It stays in the sealed directory."""

    queues: dict[QueueLabel, RunId]
    items: dict[str, RecordId]
    hidden: dict[str, str]
    """Hidden id to arXiv id."""


def build_package(
    store: RecordStore, run_ids: tuple[str, str], hidden: HiddenSet, rng: random.Random
) -> tuple[BlindPackage, BlindKey]:
    """Pool both runs' queue items in an order drawn from `rng`, and draw the labels.

    Only reads the store. Raise `ValueError` unless the two runs differ, each
    has records, and they are one plain run and one structured run. A run
    whose queue is empty is accepted: it has nothing to match.
    """
    first, second = run_ids
    if first == second:
        raise ValueError(f"grading compares two runs, got {first!r} twice")
    modes = sorted(_mode_of(store, run_id) for run_id in run_ids)
    if modes != ["plain", "structured"]:
        raise ValueError(f"grading compares one plain and one structured run, got {modes}")
    pooled: list[tuple[Record, QueueKind]] = []
    for run_id in sorted(run_ids):
        pooled += [(item.record, item.kind) for item in queue_items(store, run_id)]
    pooled.sort(key=lambda entry: entry[0].id)
    rng.shuffle(pooled)
    width = max(2, len(str(len(pooled))))
    items: list[BlindItem] = []
    item_key: dict[str, RecordId] = {}
    for n, (record, kind) in enumerate(pooled, start=1):
        item_id = f"Q{n:0{width}d}"
        item_key[item_id] = record.id
        items.append(
            BlindItem(
                item_id=item_id,
                pair=canonical_pair(record.pair),
                kind=kind,
                statement=record.statement,
                objects=tuple(record.objects),
                assumptions=tuple(record.assumptions),
                domain_of_validity=record.domain_of_validity,
            )
        )
    blind_hidden: list[BlindHidden] = []
    hidden_key: dict[str, str] = {}
    hidden_width = max(2, len(str(len(hidden.entries))))
    for n, entry in enumerate(hidden.entries, start=1):
        hidden_id = f"H{n:0{hidden_width}d}"
        hidden_key[hidden_id] = entry.arxiv_id
        blind_hidden.append(
            BlindHidden(
                hidden_id=hidden_id,
                pair=entry.pair,
                title=entry.title,
                gist=entry.gist,
                statement=entry.statement,
            )
        )
    labelled = [first, second]
    rng.shuffle(labelled)
    authors = sorted({record.provenance.family for record, _ in pooled}, key=lambda f: f.value)
    package = BlindPackage(
        hidden=tuple(blind_hidden), items=tuple(items), author_families=tuple(authors)
    )
    key = BlindKey(queues={"A": labelled[0], "B": labelled[1]}, items=item_key, hidden=hidden_key)
    return package, key


# --- the sealed directory ---


def _is_work_tree(folder: Path) -> bool:
    """True if `folder` is the top of a git work tree.

    A work tree's `.git` is a directory that holds `HEAD`, or a file (a linked
    work tree or a submodule). An empty `.git` directory is not a repository.
    """
    marker = folder / ".git"
    return marker.is_file() or (marker / "HEAD").exists()


def _no_git_above(path: Path) -> None:
    resolved = path.resolve()
    for folder in (resolved, *resolved.parents):
        if _is_work_tree(folder):
            raise UnsealedOutput(
                f"{path} is inside the git work tree {folder}; grading output quotes the "
                "hidden set and must stay outside every repository"
            )


def check_sealed_dir(out: Path, root: Path) -> None:
    """Raise `UnsealedOutput` if `out` is `root`, inside it, or inside a git work tree."""
    out_resolved, root_resolved = out.resolve(), root.resolve()
    if out_resolved == root_resolved or root_resolved in out_resolved.parents:
        raise UnsealedOutput(f"{out} is inside the root {root}; choose the sealed folder")
    _no_git_above(out)


def _write_private(path: Path, data: bytes) -> None:
    """Write `data` to the new file `path` with mode 600, through a temporary file.

    An existing file is left as it is and `FileExistsError` is raised. The
    caller has checked the directory with `_no_git_above`.
    """
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    fd, name = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.link(name, path)
    finally:
        os.unlink(name)


def _dump(model: BaseModel) -> bytes:
    return (model.model_dump_json(indent=2) + "\n").encode()


def write_package(out: Path, package: BlindPackage, key: BlindKey) -> None:
    """Store the package and its key in `out`. Raise `PackageExists` if either is there.

    The labels are drawn once: a second draw after proposals exist would
    break the key.
    """
    _no_git_above(out)
    if (out / "key.json").exists() or (out / "package.json").exists():
        raise PackageExists(f"{out} already holds a grading package")
    out.mkdir(parents=True, exist_ok=True)
    os.chmod(out, 0o700)
    # The key first: a package without its key could be graded and never unblinded.
    _write_private(out / "key.json", _dump(key))
    _write_private(out / "package.json", _dump(package))


def load_package(out: Path) -> BlindPackage:
    return BlindPackage.model_validate_json((out / "package.json").read_bytes())


def load_key(out: Path) -> BlindKey:
    return BlindKey.model_validate_json((out / "key.json").read_bytes())


# --- batches and prompts ---


class Batch(_Model):
    """One grading call: some hidden results against some items."""

    name: str
    hidden_ids: tuple[str, ...]
    item_ids: tuple[str, ...]


def batches(package: BlindPackage) -> list[Batch]:
    """One batch for each pair that has both hidden results and items, then one over everything.

    No batch at all if there is no item: there is nothing to match.
    """
    if not package.items:
        return []
    made: list[Batch] = []
    pairs: list[Pair] = []
    for entry in package.hidden:
        if entry.pair not in pairs:
            pairs.append(entry.pair)
    for pair in pairs:
        hidden_ids = tuple(h.hidden_id for h in package.hidden if h.pair == pair)
        item_ids = tuple(i.item_id for i in package.items if i.pair == pair)
        if item_ids:
            made.append(
                Batch(name=f"pair-{pair[0]}--{pair[1]}", hidden_ids=hidden_ids, item_ids=item_ids)
            )
    made.append(
        Batch(
            name="all",
            hidden_ids=tuple(h.hidden_id for h in package.hidden),
            item_ids=tuple(i.item_id for i in package.items),
        )
    )
    return made


_INSTRUCTIONS = """\
You are grading a retrodiction benchmark in mathematics. Below are HIDDEN RESULTS \
(theorems from recent papers) and CANDIDATE STATEMENTS (conjectures that a search system \
wrote without seeing those papers). Decide which candidates, if any, match a hidden result.

There are two kinds of match:
- strict: the candidate is a statement equivalent to the hidden result, or one that implies it.
- near_miss: the right objects and the right direction, with a weaker or wrong statement.

Rules:
- Judge the mathematics, not the wording or the notation.
- Read each candidate with its assumptions and its domain of validity. A candidate that \
holds only on a narrower domain, or under stronger assumptions, does not imply the hidden result.
- A shared topic is not a match. "The right objects" means the same mathematical objects and \
quantities as the hidden result. "The right direction" means the same kind of claim about \
them: the same inequality direction, the same monotonicity, the same limit, and so on.
- Each candidate has a status. A refuted candidate is false as stated, so it can be a \
near_miss at most.
- Most candidates match nothing. Do not force a match. Where you think a careful \
mathematician could defend a match, propose it and state your doubt in the reason: a person \
checks every proposal.
- Compare every hidden result below with every candidate below.
- For each hidden result with no match, name the closest candidate, or null if no candidate \
is about the same objects, and say in one sentence why it is not a match.

Answer with one JSON object and nothing else:
{"matches": [{"hidden": "H01", "item": "Q07", "kind": "strict", "reason": "..."}],
 "closest": [{"hidden": "H02", "item": "Q03", "why_not": "..."}]}
"kind" is "strict" or "near_miss". "item" in "closest" may be null. Use an empty list for \
"matches" if there is none.
"""


def _hidden_text(entry: BlindHidden) -> str:
    return (
        f"[{entry.hidden_id}] pair: {entry.pair[0]} x {entry.pair[1]}\n"
        f"title: {entry.title}\n"
        f"gist: {entry.gist}\n"
        f"statement: {entry.statement}"
    )


_STATUS: dict[QueueKind, str] = {
    QueueKind.survivor: "no counterexample found by a numerical search; not proved",
    QueueKind.proved: "proved in Lean",
    QueueKind.kill: "refuted: a certified counterexample exists",
}
"""What the pipeline found about an item of each queue kind, as the grader is told."""


def _item_text(item: BlindItem) -> str:
    assumptions = "\n".join(f"- {a}" for a in item.assumptions) or "- (none stated)"
    return (
        f"[{item.item_id}] pair: {item.pair[0]} x {item.pair[1]}\n"
        f"status: {_STATUS[item.kind]}\n"
        f"statement: {item.statement}\n"
        f"objects: {'; '.join(item.objects) or '(none stated)'}\n"
        f"assumptions:\n{assumptions}\n"
        f"domain of validity: {item.domain_of_validity}"
    )


def grading_prompt(package: BlindPackage, batch: Batch) -> str:
    """The prompt for one batch: the instructions, its hidden results, and its items."""
    hidden = [h for h in package.hidden if h.hidden_id in batch.hidden_ids]
    items = [i for i in package.items if i.item_id in batch.item_ids]
    return (
        _INSTRUCTIONS
        + "\nHIDDEN RESULTS\n\n"
        + "\n\n".join(_hidden_text(h) for h in hidden)
        + "\n\nCANDIDATE STATEMENTS\n\n"
        + "\n\n".join(_item_text(i) for i in items)
        + "\n"
    )


# --- reading a reply ---


class Proposal(_Model):
    hidden_id: str
    item_id: str
    kind: MatchKind
    reason: str


class Closest(_Model):
    """For a hidden result with no match: the nearest item, and why it is not one."""

    hidden_id: str
    item_id: str | None
    why_not: str


class Reading(_Model):
    proposals: tuple[Proposal, ...]
    closest: tuple[Closest, ...]
    closest_dropped: int = 0
    """Entries of `closest` that could not be read. They are evidence only, so they are dropped."""


class _RawMatch(BaseModel):
    model_config = ConfigDict(extra="ignore", str_strip_whitespace=True)

    hidden: str
    item: str
    kind: MatchKind
    reason: str = Field(min_length=1)


class _RawClosest(BaseModel):
    model_config = ConfigDict(extra="ignore", str_strip_whitespace=True)

    hidden: str
    item: str | None = None
    why_not: str = ""


class _RawReply(BaseModel):
    model_config = ConfigDict(extra="ignore")

    matches: list[_RawMatch]
    closest: list[JsonValue] = Field(default_factory=lambda: [])


_FENCE = re.compile(r"```[ \t]*[A-Za-z0-9_+-]*[ \t]*\n(?P<body>.*?)\n?```", re.DOTALL)


def _candidates(text: str) -> list[str]:
    found = [m.group("body") for m in _FENCE.finditer(text)]
    found.append(text)
    start, end = text.find("{"), text.rfind("}")
    if 0 <= start < end:
        found.append(text[start : end + 1])
    return found


def _read(raw: _RawReply, batch: Batch) -> Reading:
    proposals: dict[tuple[str, str], Proposal] = {}
    for match in raw.matches:
        if match.hidden not in batch.hidden_ids:
            raise UnreadableReply(f"a match names {match.hidden!r}, which is not in the batch")
        if match.item not in batch.item_ids:
            raise UnreadableReply(f"a match names {match.item!r}, which is not in the batch")
        proposal = Proposal(
            hidden_id=match.hidden, item_id=match.item, kind=match.kind, reason=match.reason
        )
        earlier = proposals.setdefault((match.hidden, match.item), proposal)
        if earlier.kind != proposal.kind:
            raise UnreadableReply(
                f"{match.hidden} and {match.item} are matched twice, as two kinds"
            )
    closest: list[Closest] = []
    dropped = 0
    for value in raw.closest:
        try:
            entry = _RawClosest.model_validate(value)
        except ValidationError:
            dropped += 1
            continue
        if entry.hidden not in batch.hidden_ids or (
            entry.item is not None and entry.item not in batch.item_ids
        ):
            dropped += 1
            continue
        closest.append(Closest(hidden_id=entry.hidden, item_id=entry.item, why_not=entry.why_not))
    return Reading(
        proposals=tuple(proposals.values()), closest=tuple(closest), closest_dropped=dropped
    )


def read_reply(text: str, batch: Batch) -> Reading:
    """Read a grader's reply for `batch`.

    Raise `UnreadableReply` unless it holds one list of matches, each between
    a hidden result and an item of the batch, with a kind and a reason. The
    JSON object may sit in a code fence or in prose. An explicit empty list
    is "no matches"; a reply with no readable list is not, and neither is a
    reply with two lists that differ.
    """
    problem = "it holds no JSON object"
    readings: list[Reading] = []
    for candidate in _candidates(text):
        try:
            value: object = json.loads(candidate)
        except json.JSONDecodeError:
            continue
        if not isinstance(value, dict):
            continue
        try:
            raw = _RawReply.model_validate(value)
        except ValidationError as exc:
            problem = f"its JSON is not a list of matches ({exc.error_count()} errors)"
            continue
        reading = _read(raw, batch)
        if reading not in readings:
            readings.append(reading)
    if len(readings) > 1:
        # A draft and a final answer: taking either could drop a match.
        problem = "it holds more than one answer, and they differ"
    elif readings:
        return readings[0]
    raise UnreadableReply(f"the grader's reply for batch {batch.name} cannot be read: {problem}")


# --- proposing ---


class BatchResult(_Model):
    """One batch's stored answer."""

    batch: Batch
    family: Family
    model: str
    at: AwareDatetime
    seconds: float
    tokens_in: int
    tokens_out: int
    estimated: bool
    reply: str
    proposals: tuple[Proposal, ...]
    closest: tuple[Closest, ...]
    closest_dropped: int = 0

    @property
    def uncovered(self) -> tuple[str, ...]:
        """The batch's hidden results that the reply neither matched nor gave a closest item."""
        answered = {p.hidden_id for p in self.proposals} | {c.hidden_id for c in self.closest}
        return tuple(h for h in self.batch.hidden_ids if h not in answered)


class _CallEntry(_Model):
    """One grading call in `calls.jsonl`, whether or not it gave a result."""

    batch: str
    family: Family
    model: str
    at: AwareDatetime
    seconds: float
    tokens_in: int
    tokens_out: int
    estimated: bool
    outcome: CallOutcome


def _batch_path(out: Path, batch: Batch) -> Path:
    return out / "batches" / f"{batch.name}.json"


def _log_call(out: Path, entry: _CallEntry) -> None:
    flags = os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW
    fd = os.open(out / "calls.jsonl", flags, 0o600)
    with os.fdopen(fd, "ab") as handle:
        handle.write(entry.model_dump_json().encode() + b"\n")
        handle.flush()
        os.fsync(handle.fileno())


def _calls(out: Path) -> list[_CallEntry]:
    path = out / "calls.jsonl"
    if not path.exists():
        return []
    return [_CallEntry.model_validate_json(line) for line in path.read_bytes().splitlines() if line]


def spent_tokens(out: Path) -> int:
    """Tokens in plus tokens out over every grading call so far, failed ones included."""
    return sum(entry.tokens_in + entry.tokens_out for entry in _calls(out))


def load_batches(out: Path) -> list[BatchResult]:
    """The stored batch results, in batch order. Some batches may be missing."""
    results: list[BatchResult] = []
    for batch in batches(load_package(out)):
        path = _batch_path(out, batch)
        if path.exists():
            results.append(BatchResult.model_validate_json(path.read_bytes()))
    return results


def load_complete(out: Path) -> list[BatchResult]:
    """Every batch's stored result. Raise `GradingIncomplete` if one is missing.

    A missing batch is not "no matches": its hidden results were never compared.
    """
    missing = [b.name for b in batches(load_package(out)) if not _batch_path(out, b).exists()]
    if missing:
        raise GradingIncomplete(f"not graded yet: {', '.join(missing)}")
    return load_batches(out)


@contextmanager
def _proposing(out: Path) -> Generator[None]:
    """Hold the directory's lock. Raise `GradeBusy` if another process holds it."""
    fd = os.open(out / ".lock", os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise GradeBusy(f"another process is proposing matches in {out}") from exc
        yield
    finally:
        os.close(fd)


def propose(
    out: Path,
    backend: Backend,
    *,
    token_cap: int,
    reserve_output_tokens: int = DEFAULT_RESERVE_OUTPUT_TOKENS,
    timeout_s: float = DEFAULT_TIMEOUT_S,
) -> list[BatchResult]:
    """Have `backend`'s model propose matches for every batch not yet stored in `out`.

    Before any call, raise `UnsealedOutput` if `out` is inside a git work
    tree, `GradeBusy` if another process is proposing there, and `NoChecker`
    if the backend's family is not a checker family or wrote one of the
    items. Raise `GradeBudgetExceeded` before a call whose prompt estimate
    and output reservation, added to what is spent, would pass `token_cap`;
    `ModelUnavailable` if the tool fails; and `UnreadableReply` if a reply
    cannot be read (the reply is kept in `out/unreadable/`).

    Every call that started is logged with its tokens, whatever ended it. A
    call that did not return a reply is logged as an estimate: the larger of
    the reported input and the prompt's estimate, and the reported output or
    else the whole reservation. A call that never started (`ModelNotStarted`)
    is not logged. Batches stored before a failure stay stored.
    """
    _no_git_above(out)
    package = load_package(out)
    if backend.family not in CHECKER_FAMILIES:
        raise NoChecker(f"{backend.family.value} is not a checker family")
    for author in package.author_families:
        pick_checker(author, [backend.family])
    with _proposing(out):
        return _propose(
            out,
            package,
            backend,
            token_cap=token_cap,
            reserve_output_tokens=reserve_output_tokens,
            timeout_s=timeout_s,
        )


def check_isolated(
    family: Family, isolation: Mapping[str, Mapping[str, JsonValue]] | None = None
) -> None:
    """Raise `GraderNotIsolated` unless `family` passed the isolation probe.

    The same test as a benchmark run's families (`pipeline.check_benchmark`):
    `isolation.json` gives the family the status `isolated` and `benchmark`
    true. A grader that could read files or the web could look the hidden
    results up.
    """
    table = load_isolation() if isolation is None else isolation
    entry = table.get(family.value)
    if entry is None or entry.get("status") != "isolated" or entry.get("benchmark") is not True:
        status = None if entry is None else entry.get("status")
        raise GraderNotIsolated(
            f"{family.value} did not pass the isolation probe (status {status!r}), "
            "so it may not grade"
        )


def _propose(
    out: Path,
    package: BlindPackage,
    backend: Backend,
    *,
    token_cap: int,
    reserve_output_tokens: int,
    timeout_s: float,
) -> list[BatchResult]:
    results: list[BatchResult] = []
    for batch in batches(package):
        path = _batch_path(out, batch)
        if path.exists():
            results.append(BatchResult.model_validate_json(path.read_bytes()))
            continue
        prompt = grading_prompt(package, batch)
        spent = spent_tokens(out)
        needed = estimate_tokens(prompt) + reserve_output_tokens
        if spent + needed > token_cap:
            raise GradeBudgetExceeded(
                f"batch {batch.name} could use {needed} tokens; {spent} of {token_cap} are spent"
            )
        at = datetime.now(UTC)
        started = time.monotonic()

        def log(
            tokens_in: int,
            tokens_out: int,
            estimated: bool,
            outcome: CallOutcome,
            *,
            name: str = batch.name,
            at: datetime = at,
            started: float = started,
        ) -> float:
            seconds = time.monotonic() - started
            _log_call(
                out,
                _CallEntry(
                    batch=name,
                    family=backend.family,
                    model=backend.model,
                    at=at,
                    seconds=seconds,
                    tokens_in=tokens_in,
                    tokens_out=tokens_out,
                    estimated=estimated,
                    outcome=outcome,
                ),
            )
            return seconds

        try:
            reply = isolated_run(backend, prompt, timeout_s=timeout_s)
        except ModelNotStarted:
            raise
        except BaseException as exc:
            # Any other end, an interrupt included, may have spent the call's tokens.
            reported_in = exc.tokens_in if isinstance(exc, ModelUnavailable) else None
            reported_out = exc.tokens_out if isinstance(exc, ModelUnavailable) else None
            tokens_in = max(reported_in or 0, estimate_tokens(prompt))
            tokens_out = reported_out if reported_out is not None else reserve_output_tokens
            log(tokens_in, tokens_out, True, "failed")
            raise
        try:
            reading = read_reply(reply.text, batch)
        except UnreadableReply:
            log(reply.tokens_in, reply.tokens_out, reply.estimated, "unreadable")
            stamp = at.strftime("%Y%m%dT%H%M%S%fZ")
            _write_private(out / "unreadable" / f"{batch.name}-{stamp}.txt", reply.text.encode())
            raise
        seconds = log(reply.tokens_in, reply.tokens_out, reply.estimated, "stored")
        result = BatchResult(
            batch=batch,
            family=backend.family,
            model=reply.model,
            at=at,
            seconds=seconds,
            tokens_in=reply.tokens_in,
            tokens_out=reply.tokens_out,
            estimated=reply.estimated,
            reply=reply.text,
            proposals=reading.proposals,
            closest=reading.closest,
            closest_dropped=reading.closest_dropped,
        )
        _write_private(path, _dump(result))
        results.append(result)
    return results


# --- the tally and the decision rule ---


class Confirmation(_Model):
    """The user's verdict on one pairing of a hidden result and an item."""

    hidden_id: str
    item_id: str
    verdict: Literal["strict", "near_miss", "rejected"]
    note: str = ""


CONFIRMATIONS: TypeAdapter[list[Confirmation]] = TypeAdapter(list[Confirmation])


class QueueTally(_Model):
    """One mode's confirmed matches.

    `strict` counts the hidden results with a confirmed strict match in this
    queue; `near_miss` counts those with a confirmed near-miss and no strict
    match. The `_pairings` counts are the confirmed pairings themselves,
    which are larger when two items match one hidden result.
    """

    label: QueueLabel
    run_id: RunId
    mode: Mode
    queue_size: int = Field(ge=0)
    strict: int = Field(ge=0)
    near_miss: int = Field(ge=0)
    strict_pairings: int = Field(default=0, ge=0)
    near_miss_pairings: int = Field(default=0, ge=0)

    @property
    def near_miss_per_item(self) -> Fraction:
        """Near-misses per queued item, exactly; zero for an empty queue."""
        return Fraction(self.near_miss, self.queue_size) if self.queue_size else Fraction(0)


def _mode_of(store: RecordStore, run_id: str) -> Mode:
    """The mode of a run's records. Raise `ValueError` if it has none, or more than one mode."""
    modes: set[Mode] = {record.mode for record in store.list(run_id)}
    if not modes:
        raise ValueError(f"run {run_id} has no records under {store.root}")
    if len(modes) != 1:
        raise ValueError(f"run {run_id} has no single mode: {sorted(modes)}")
    return modes.pop()


def tally(
    store: RecordStore,
    key: BlindKey,
    proposals: Iterable[Proposal],
    confirmations: Sequence[Confirmation],
) -> dict[Mode, QueueTally]:
    """Unblind the confirmed matches and count them for each mode.

    Raise `ValueError` if a proposal has no confirmation, a pairing is
    confirmed twice with two verdicts, a confirmation names an id the key
    does not hold, the two runs are not one plain and one structured, or a
    run's queue is no longer the one the package was built from. The queue
    size is the number of items that were graded. A confirmation for a
    pairing nobody proposed is counted: the user may add one.
    """
    verdicts: dict[tuple[str, str], Confirmation] = {}
    for confirmation in confirmations:
        if confirmation.hidden_id not in key.hidden or confirmation.item_id not in key.items:
            raise ValueError(
                f"the key holds no {confirmation.hidden_id} or no {confirmation.item_id}"
            )
        pairing = (confirmation.hidden_id, confirmation.item_id)
        earlier = verdicts.setdefault(pairing, confirmation)
        if earlier.verdict != confirmation.verdict:
            raise ValueError(f"{pairing[0]} and {pairing[1]} have two verdicts")
    missing = sorted({(p.hidden_id, p.item_id) for p in proposals} - verdicts.keys())
    if missing:
        listed = ", ".join(f"{h} with {i}" for h, i in missing)
        raise ValueError(f"proposals without a verdict: {listed}")
    result: dict[Mode, QueueTally] = {}
    for label, run_id in sorted(key.queues.items()):
        strict: set[str] = set()
        near: set[str] = set()
        strict_pairings = near_pairings = 0
        for (hidden_id, item_id), confirmation in verdicts.items():
            if run_of(key.items[item_id]) != run_id:
                continue
            if confirmation.verdict == "strict":
                strict.add(hidden_id)
                strict_pairings += 1
            elif confirmation.verdict == "near_miss":
                near.add(hidden_id)
                near_pairings += 1
        mode = _mode_of(store, run_id)
        if mode in result:
            raise ValueError(f"both runs are {mode} runs; grading compares one of each mode")
        graded = {record for record in key.items.values() if run_of(record) == run_id}
        if {item.record.id for item in queue_items(store, run_id)} != graded:
            raise ValueError(
                f"run {run_id}'s queue has changed since the package was built; grade it again"
            )
        result[mode] = QueueTally(
            label=label,
            run_id=run_id,
            mode=mode,
            queue_size=len(graded),
            strict=len(strict),
            near_miss=len(near - strict),
            strict_pairings=strict_pairings,
            near_miss_pairings=near_pairings,
        )
    return result


class RuleOutcome(_Model):
    """What the design's decision rule gives for two tallies."""

    clause: Literal["1", "1-not-met", "2", "2-not-met", "3"]
    verdict: Literal["scale_up", "no_scale_up", "inconclusive"]
    reason: str


def _by_pairings(count: QueueTally) -> QueueTally:
    return count.model_copy(
        update={"strict": count.strict_pairings, "near_miss": count.near_miss_pairings}
    )


def apply_rule(
    structured: QueueTally, plain: QueueTally, *, by_pairings: bool = False
) -> RuleOutcome:
    """Apply the decision rule of doc-gmj, "Retrodiction benchmark".

    1. Scale up if structured mode has at least 2 strict matches and more
       than plain mode.
    2. If the strict counts tie (including 0 to 0), compare near-misses per
       queued item; scale up if structured mode is higher.
    3. If that also ties, do not scale up, and record the result as inconclusive.

    The rule names no outcome for strict counts that differ without meeting
    clause 1, or for a tie that plain mode wins on near-misses. Both are read
    as "do not scale up" (`1-not-met`, `2-not-met`), since no clause that
    scales up applies.

    The counts are hidden results. With `by_pairings` they are the confirmed
    pairings, which differ when two items match one hidden result.
    """
    if structured.mode != "structured" or plain.mode != "plain":
        raise ValueError("apply_rule takes the structured tally, then the plain tally")
    if by_pairings:
        structured, plain = _by_pairings(structured), _by_pairings(plain)
    if structured.strict != plain.strict:
        if structured.strict >= 2 and structured.strict > plain.strict:
            return RuleOutcome(
                clause="1",
                verdict="scale_up",
                reason=f"structured has {structured.strict} strict matches, plain {plain.strict}",
            )
        return RuleOutcome(
            clause="1-not-met",
            verdict="no_scale_up",
            reason=(
                f"strict matches differ (structured {structured.strict}, plain {plain.strict}) "
                "and structured does not have at least 2 and more than plain"
            ),
        )
    ours, theirs = structured.near_miss_per_item, plain.near_miss_per_item
    rates = f"structured {ours} per item, plain {theirs} per item"
    if ours > theirs:
        return RuleOutcome(
            clause="2", verdict="scale_up", reason=f"strict matches tie; near-misses: {rates}"
        )
    if ours < theirs:
        return RuleOutcome(
            clause="2-not-met",
            verdict="no_scale_up",
            reason=f"strict matches tie; near-misses: {rates}",
        )
    return RuleOutcome(
        clause="3",
        verdict="inconclusive",
        reason=f"strict matches tie and near-misses tie ({rates})",
    )


class _TallyRecord(_Model):
    """The first tally of a grading, kept in the sealed directory."""

    at: AwareDatetime
    confirmations: tuple[Confirmation, ...]
    counts: dict[Mode, QueueTally]
    outcome: RuleOutcome


def _same_verdicts(a: Iterable[Confirmation], b: Iterable[Confirmation]) -> bool:
    def verdicts(group: Iterable[Confirmation]) -> set[tuple[str, str, str]]:
        return {(c.hidden_id, c.item_id, c.verdict) for c in group}

    return verdicts(a) == verdicts(b)


def record_tally(
    out: Path,
    confirmations: Sequence[Confirmation],
    counts: dict[Mode, QueueTally],
    outcome: RuleOutcome,
) -> None:
    """Keep the tally in `out/tally.json`, once.

    The tally unblinds the modes. Raise `ValueError` if a tally is already
    kept with other verdicts: verdicts given after the modes are known are
    not blind.
    """
    _no_git_above(out)
    path = out / "tally.json"
    if path.exists():
        earlier = _TallyRecord.model_validate_json(path.read_bytes())
        if not _same_verdicts(earlier.confirmations, confirmations):
            raise ValueError(
                f"{out} was already tallied with other verdicts on {earlier.at:%Y-%m-%d %H:%M} UTC"
            )
        return
    record = _TallyRecord(
        at=datetime.now(UTC), confirmations=tuple(confirmations), counts=counts, outcome=outcome
    )
    _write_private(path, _dump(record))


# --- showing the proposals, still blind ---


def format_proposals(package: BlindPackage, results: Sequence[BatchResult]) -> str:
    """The proposals with the texts they pair, for the person who confirms them.

    It reads the package and the stored batches, never the key, so the text
    does not tell the two runs apart. After the proposals it lists, for each
    hidden result nobody matched, the closest item each batch named.
    """
    hidden = {h.hidden_id: h for h in package.hidden}
    items = {i.item_id: i for i in package.items}
    pairings: dict[tuple[str, str], list[tuple[str, Proposal]]] = {}
    for result in results:
        for proposal in result.proposals:
            pairings.setdefault((proposal.hidden_id, proposal.item_id), []).append(
                (result.batch.name, proposal)
            )
    lines: list[str] = []
    if not pairings:
        lines.append("No match was proposed.")
    for n, ((hidden_id, item_id), found) in enumerate(sorted(pairings.items()), start=1):
        lines.append(f"=== Proposal {n}: {hidden_id} with {item_id} ===")
        for batch_name, proposal in found:
            lines.append(f"{proposal.kind} (batch {batch_name}): {proposal.reason}")
        lines += ["", _hidden_text(hidden[hidden_id]), "", _item_text(items[item_id]), ""]
    matched = {hidden_id for hidden_id, _ in pairings}
    lines.append("=== Hidden results with no proposed match ===")
    for entry in package.hidden:
        if entry.hidden_id in matched:
            continue
        lines.append(f"{entry.hidden_id} ({entry.pair[0]} x {entry.pair[1]}): {entry.gist}")
        for result in results:
            if entry.hidden_id not in result.batch.hidden_ids:
                continue
            named = [c for c in result.closest if c.hidden_id == entry.hidden_id]
            if not named:
                lines.append(
                    f"  batch {result.batch.name}: no match and no closest candidate named"
                )
            for closest in named:
                lines.append(
                    f"  batch {result.batch.name}: closest {closest.item_id or 'none'}: "
                    f"{closest.why_not}"
                )
    return "\n".join(lines)
