"""Tests for the falsifier (build plan doc-5wh, Task 8; bead minilab-f132d7).

Search may suggest a kill; only a certificate makes one. A survival needs a
coverage report. A reformulation is used only after its maps agree with the
original margin, and a kill found through it is certified in the original
variables. A mechanism passes only if its predicted failure holds, certified,
on at least 9 of 10 fresh instances.

Every model here is a fake backend except in the live-marked test. Model-written
code (reformulations, mechanisms, and the stage's encodings) really runs in the
sandbox.
"""

import inspect
import json
import random
from collections.abc import Callable, Mapping, Sequence
from datetime import UTC, datetime
from fractions import Fraction
from functools import partial
from pathlib import Path

import mpmath
import numpy as np
import numpy.typing as npt
import pytest
from fixtures.pilot import s7 as s7_module
from fixtures.pilot.s7 import S7Encoding
from scipy.optimize import minimize  # pyright: ignore[reportMissingTypeStubs, reportUnknownVariableType]

from minilab.certify import ExactCertificate, check_certificate
from minilab.encoding import sandbox
from minilab.encoding.api import ExactMargin, Instance, to_fraction
from minilab.encoding.sandbox import EncodingOutput, Sandboxed, SandboxFailure
from minilab.falsify import search as search_module
from minilab.falsify.coverage import CoverageReport
from minilab.falsify.mechanism import check_mechanism
from minilab.falsify.reformulate import check_reformulation, reformulate_and_attack
from minilab.falsify.search import (
    Deadline,
    Evaluation,
    LocalEvaluator,
    SandboxEvaluator,
    SearchBudget,
    attack,
    coverage_of,
    search,
)
from minilab.falsify.stage import FALSIFIER_TIME_CAP_S, CertificationFailed, run_falsifier_stage
from minilab.ledger import Ledger
from minilab.models.adapter import Budget, ModelReply, ModelUnavailable, default_backends
from minilab.models.backends import Backend
from minilab.records import (
    ACTIVE_FAMILIES,
    Family,
    Provenance,
    Record,
    RecordStore,
    Stage,
    StageOutput,
    Status,
)
from minilab.run import DEFAULT_MODELS, MemoryPolicy, RunManifest, default_models, save_manifest

RUN = "run-1"
PAIR = ("information-theory", "optimisation")
BUDGET = Budget(tokens_per_pair=1_000_000)


# --- toy encodings, in process ---


def scalar(x: Instance, key: str) -> Fraction:
    value = x.values[key]
    assert not isinstance(value, list)
    return to_fraction(value)


class Planted:
    """Over (a, b) in [0, 1]^2: a violation only in a disc of radius 1/100 around (7/10, 1/5).

    The sampler draws thousandths, so a sample almost never lands in the disc;
    the local optimiser has to find it.
    """

    def exact_margin(self, x: Instance) -> Fraction:
        a, b = scalar(x, "a"), scalar(x, "b")
        return (a - Fraction(7, 10)) ** 2 + (b - Fraction(1, 5)) ** 2 - Fraction(1, 10_000)

    def margin(self, x: Instance) -> mpmath.mpf:
        value = self.exact_margin(x)
        return mpmath.mpf(value.numerator) / value.denominator

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        return all(0 <= scalar(x, k) <= 1 for k in ("a", "b"))

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        return Instance(
            values={k: str(Fraction(rng.randint(0, 1000), 1000)) for k in ("a", "b")},
            precision_digits=30,
        )


class FloatLiar(Planted):
    """Its float margin is negative everywhere; its exact margin never is."""

    def margin(self, x: Instance) -> mpmath.mpf:
        return mpmath.mpf(-1)

    def exact_margin(self, x: Instance) -> Fraction:
        return Fraction(1)


class Integers:
    """Over t in [0, 10]: margin (t - 11/2)^2 - 1/100, violated only near t = 11/2.

    The sampler draws integers, so sampling alone never sees the violation.
    """

    def exact_margin(self, x: Instance) -> Fraction:
        return (scalar(x, "t") - Fraction(11, 2)) ** 2 - Fraction(1, 100)

    def margin(self, x: Instance) -> mpmath.mpf:
        value = self.exact_margin(x)
        return mpmath.mpf(value.numerator) / value.denominator

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        return 0 <= scalar(x, "t") <= 10

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        return Instance(values={"t": str(rng.randint(0, 10))}, precision_digits=30)


class Line:
    """Over real t: margin t, so every t < 0 is a violation."""

    def exact_margin(self, x: Instance) -> Fraction:
        return scalar(x, "t")

    def margin(self, x: Instance) -> mpmath.mpf:
        value = self.exact_margin(x)
        return mpmath.mpf(value.numerator) / value.denominator

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        return True

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        return Instance(values={"t": str(rng.randint(1, 100))}, precision_digits=30)


class Touching:
    """Over t in [0, 5], sampled at integers up to 4: margin (t - 2)^2, zero at t = 2.

    With `only_two`, the sampler gives only the equality case t = 2.
    """

    def __init__(self, digits: int = 30, only_two: bool = False) -> None:
        self.digits = digits
        self.only_two = only_two

    def exact_margin(self, x: Instance) -> Fraction:
        return (scalar(x, "t") - 2) ** 2

    def margin(self, x: Instance) -> mpmath.mpf:
        value = self.exact_margin(x)
        return mpmath.mpf(value.numerator) / value.denominator

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        return 0 <= scalar(x, "t") <= 5

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        t = 2 if self.only_two else rng.randint(0, 4)
        return Instance(values={"t": str(t)}, precision_digits=self.digits)


def no_search(starts: int = 8) -> SearchBudget:
    return SearchBudget(starts=starts, local_evaluations=0, boundary_rays=0)


# --- model-written code, as source text for the sandbox ---


def reformulation(there: str, back: str, sample: str) -> str:
    """A reformulation over one parameter `u`; `there` and `back` are Fraction expressions."""
    return f"""
import random
from fractions import Fraction

from minilab.encoding.api import Instance, to_fraction


class Reform:
    def sample(self, rng: random.Random) -> Instance:
        return Instance(values={{"u": str({sample})}}, precision_digits=30)

    def there(self, x: Instance) -> Instance:
        t = to_fraction(x.values["t"])
        return Instance(values={{"u": str({there})}}, precision_digits=x.precision_digits)

    def back(self, y: Instance) -> Instance:
        u = to_fraction(y.values["u"])
        return Instance(values={{"t": str({back})}}, precision_digits=y.precision_digits)


ENCODING = Reform
"""


HALVES = reformulation("2 * t", "u / 2", "rng.randint(0, 20)")
SHIFTED = reformulation("t", "u + 1", "rng.randint(0, 10)")


def mechanism(threshold: str) -> str:
    """A mechanism over `t` whose generator gives a violation when rng.random() < threshold."""
    return f"""
import random
from fractions import Fraction

from minilab.encoding.api import Instance


class Mechanism:
    def sample(self, rng: random.Random) -> Instance:
        r = Fraction(rng.random())
        t = -1 - r if r < Fraction({threshold}) else 1 + r
        return Instance(values={{"t": str(t)}}, precision_digits=30)

    def predicate(self, x: Instance) -> bool:
        return True


ENCODING = Mechanism
"""


def toy_source(margin: str, sample: str = "rng.randint(0, 9)") -> str:
    """An encoding over integer t in 0..9 with an exact margin in the Fraction `t`."""
    return f"""
import random
from fractions import Fraction

import mpmath

from minilab.encoding.api import Instance, to_fraction


class Toy:
    def exact_margin(self, x: Instance) -> Fraction:
        t = to_fraction(x.values["t"])
        return {margin}

    def margin(self, x: Instance) -> mpmath.mpf:
        value = self.exact_margin(x)
        return mpmath.mpf(value.numerator) / value.denominator

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        t = to_fraction(x.values["t"])
        return 0 <= t <= 9

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        return Instance(values={{"t": str({sample})}}, precision_digits=30)


ENCODING = Toy
"""


TRUE_TOY = toy_source("2 - t / 10")
FALSE_TOY = toy_source("t - 4")


# --- fakes and fixtures ---


Reply = Callable[[str], str]


class FakeBackend:
    """A backend whose reply text comes from `reply(prompt)`. It records each prompt."""

    def __init__(self, family: Family, reply: Reply) -> None:
        self.family = family
        self.model = DEFAULT_MODELS[family]
        self.reply = reply
        self.prompts: list[str] = []

    def run(
        self, prompt: str, *, cwd: Path, env: Mapping[str, str], timeout_s: float
    ) -> ModelReply:
        self.prompts.append(prompt)
        return ModelReply(
            text=self.reply(prompt), tokens_in=10, tokens_out=10, estimated=False, model="fake-1"
        )


class DownBackend(FakeBackend):
    """A backend whose tool has hit its usage limit."""

    def run(
        self, prompt: str, *, cwd: Path, env: Mapping[str, str], timeout_s: float
    ) -> ModelReply:
        self.prompts.append(prompt)
        raise ModelUnavailable("usage limit reached")


def fenced(source: str) -> str:
    return f"Here it is.\n\n```python\n{source}\n```\n"


def all_say(text: str) -> dict[Family, FakeBackend]:
    return {f: FakeBackend(f, lambda prompt: text) for f in ACTIVE_FAMILIES}


def make_record(local: str = "a", assumptions: int = 1) -> Record:
    return Record(
        id=f"{RUN}.{local}",
        run_id=RUN,
        pair=PAIR,
        mode="plain",
        statement="For every t in the family, the margin is non-negative.",
        objects=["t"],
        assumptions=[f"assumption {i}" for i in range(assumptions)],
        domain_of_validity="the family's domain",
        instance_family="t: a number",
        provenance=Provenance(family=Family.claude, model="m", prompt_hash="h"),
    )


@pytest.fixture
def store(tmp_path: Path) -> RecordStore:
    return RecordStore(tmp_path)


@pytest.fixture
def ledger(store: RecordStore) -> Ledger:
    save_manifest(
        store.root,
        RunManifest(
            run_id=RUN,
            mode="plain",
            pairs=(PAIR,),
            memory_policy=MemoryPolicy.blind,
            memory_before=None,
            literature_before=None,
            budget_tokens_per_pair=1_000_000,
            families=ACTIVE_FAMILIES,
            models=default_models(ACTIVE_FAMILIES),
            started=datetime(2026, 11, 25, 12, 0, tzinfo=UTC),
        ),
    )
    return Ledger(store, RUN)


def encoded(store: RecordStore, source: str, local: str = "a") -> str:
    """Store a proposed record whose two agreed encodings are both `source`."""
    record = make_record(local)
    store.create(record)
    directory = store.root / "runs" / RUN / "encodings"
    directory.mkdir(parents=True, exist_ok=True)
    evidence: list[str] = []
    for family in ("claude", "codex"):
        name = f"{record.id}.{family}.py"
        (directory / name).write_text(source, encoding="utf-8")
        evidence.append(f"encodings/{name}")
    store.write_stage(
        record.id,
        Stage.encoding,
        StageOutput(
            written_at=datetime.now(UTC),
            data={"families": ["claude", "codex"], "agreed": True},
            evidence=evidence,
        ),
    )
    return record.id


# --- search and certificates ---


def test_planted_violation_found_and_certified() -> None:
    result = attack(
        Planted,
        SearchBudget(starts=8, local_evaluations=300, boundary_rays=4),
        random.Random(1),
        assumptions=1,
    )
    assert result.killed
    cert = result.certificate
    assert isinstance(cert, ExactCertificate)
    a, b = scalar(cert.point, "a"), scalar(cert.point, "b")
    assert (a - Fraction(7, 10)) ** 2 + (b - Fraction(1, 5)) ** 2 < Fraction(1, 10_000)
    # The library checker, run again on its own, accepts the certificate.
    assert check_certificate(Planted, cert, assumptions=1).accepted
    assert result.coverage.starts == 8 and result.coverage.dimensions == 2


def test_sampling_alone_misses_the_planted_violation() -> None:
    # The same seeds without the local optimiser: the kill above is the optimiser's.
    result = attack(Planted, no_search(), random.Random(1), assumptions=1)
    assert not result.killed
    assert result.coverage.worst_margin is not None
    assert Fraction(result.coverage.worst_margin) > 0


class CountingEvaluator(LocalEvaluator):
    """A LocalEvaluator that records the size of every batch it is asked to evaluate."""

    def __init__(self, enc: Planted) -> None:
        super().__init__(enc)
        self.batches: list[int] = []

    def evaluate(self, points: Sequence[Instance]) -> list[Evaluation]:
        self.batches.append(len(points))
        return super().evaluate(points)


def test_local_searches_run_in_step_one_batch_per_round() -> None:
    # A sandboxed encoding costs one child process per batch, so the local searches
    # must share batches: one round of every live search per call, not one point.
    evaluator = CountingEvaluator(Planted())
    outcome = search(
        evaluator,
        SearchBudget(starts=8, local_evaluations=60, boundary_rays=0),
        random.Random(1),
    )
    assert 8 * 30 < outcome.local_evaluations <= 8 * 60
    # One batch for the starts, then at most one per round of local steps.
    assert len(evaluator.batches) <= 1 + 60
    assert max(evaluator.batches[1:]) == 8


def test_local_search_is_repeatable() -> None:
    budget = SearchBudget(starts=8, local_evaluations=60, boundary_rays=0)
    first = search(LocalEvaluator(Planted()), budget, random.Random(3))
    second = search(LocalEvaluator(Planted()), budget, random.Random(3))
    assert [e.point for e in first.evaluations] == [e.point for e in second.evaluations]


def test_float_violation_without_certificate_is_not_a_kill() -> None:
    result = attack(FloatLiar, no_search(), random.Random(1), assumptions=1)
    assert not result.killed
    assert result.certificate is None
    assert result.candidates > 0
    assert result.rejected and "not negative" in result.rejected[0]


def test_survived_always_has_coverage(store: RecordStore, ledger: Ledger) -> None:
    record_id = encoded(store, TRUE_TOY)
    fakes = all_say(fenced(HALVES))
    result = run_falsifier_stage(
        record_id,
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=SearchBudget(starts=6, local_evaluations=0, boundary_rays=2),
        max_reformulations=1,
        checks=40,
    )
    assert result.status is Status.survived
    record = store.load(record_id)
    assert record.status is Status.survived
    output = record.stages[Stage.falsifier]
    assert output.evidence == [f"falsifier/{record_id}.coverage.json"]
    report = CoverageReport.model_validate_json(
        (store.root / "runs" / RUN / output.evidence[0]).read_text()
    )
    assert report.starts == 6
    assert report.dimensions == 1
    assert report.evaluations > 0
    assert report.worst_margin is not None and Fraction(report.worst_margin) > 0
    assert report.worst_point is not None
    assert report.uncovered
    assert report.space


def test_stage_kill_is_certified_by_both_encodings(store: RecordStore, ledger: Ledger) -> None:
    record_id = encoded(store, FALSE_TOY)
    fakes = all_say(fenced("import os\nENCODING = object\n"))
    result = run_falsifier_stage(
        record_id,
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=SearchBudget(starts=6, local_evaluations=0, boundary_rays=0),
    )
    assert result.status is Status.killed
    record = store.load(record_id)
    assert record.status is Status.killed
    output = record.stages[Stage.falsifier]
    assert f"falsifier/{record_id}.certificate.json" in output.evidence
    check = output.data["check"]
    assert isinstance(check, str) and check.startswith("both encodings accept")
    # The mechanism was asked of a checker family, Codex, never the author
    # (Claude), and failed its sandbox check.
    mechanism_data = output.data["mechanism"]
    assert isinstance(mechanism_data, dict) and mechanism_data["passed"] is False
    assert mechanism_data["family"] == "codex"
    assert fakes[Family.claude].prompts == []
    assert len(fakes[Family.codex].prompts) == 1


def test_model_unavailable_leaves_record_unchanged(store: RecordStore, ledger: Ledger) -> None:
    record_id = encoded(store, TRUE_TOY)
    path = store.root / "runs" / RUN / "records" / f"{record_id}.json"
    before = path.read_bytes()
    down: dict[Family, Backend] = {f: DownBackend(f, lambda prompt: "") for f in ACTIVE_FAMILIES}
    with pytest.raises(ModelUnavailable):
        run_falsifier_stage(
            record_id,
            ledger=ledger,
            budget=BUDGET,
            backends=down,
            search=SearchBudget(starts=4, local_evaluations=0, boundary_rays=0),
        )
    assert path.read_bytes() == before
    assert store.load(record_id).status is Status.proposed


def test_stage_refuses_a_record_without_agreed_encodings(
    store: RecordStore, ledger: Ledger
) -> None:
    store.create(make_record())
    with pytest.raises(ValueError, match="encoding"):
        run_falsifier_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=all_say(""))


# --- reformulation ---


def test_bad_reformulation_rejected() -> None:
    check = check_reformulation(SHIFTED, LocalEvaluator(Integers()), random.Random(0), n=40)
    assert not check.accepted
    assert check.reason is not None and "margin" in check.reason


def test_good_reformulation_accepted() -> None:
    check = check_reformulation(HALVES, LocalEvaluator(Integers()), random.Random(0), n=40)
    assert check.accepted, check.reason


def nudged(shift: str, sample: str = "rng.randint(0, 4)") -> str:
    """A reformulation whose map back moves t by `shift`, a Fraction expression in `y`."""
    return reformulation("t", f"u + {shift}", sample)


def window_check(source: str, digits: int = 30) -> str | None:
    """Check `source` against the original sampler at t = 2 only; the reason if refused."""
    check = check_reformulation(
        source, LocalEvaluator(Touching(digits, only_two=True)), random.Random(0), n=40
    )
    return check.reason


def test_reformulation_accepted_at_an_equality_case() -> None:
    # At t = 2 the margin is 0, and after a round trip it is 10^-60 (or
    # 4 * 10^-60 from the reformulation's own samples): rounding noise at 30
    # digits, so the maps agree with the margin.
    source = nudged("Fraction(1, 10**30)")
    check = check_reformulation(source, LocalEvaluator(Touching()), random.Random(0), n=40)
    assert check.accepted, check.reason


def test_equality_case_floor_needs_twenty_digits() -> None:
    # The same noise at 15 digits: below ZERO_MIN_DIGITS the floor does not apply.
    reason = window_check(nudged("Fraction(1, 10**30)", "2"), digits=15)
    assert reason is not None and "changes the margin at {'t': '2'}" in reason


def test_equality_case_window_edges() -> None:
    # The window at 30 digits is 10^-20. Shifts of 3 * 10^-11 give margins of
    # 9e-22 and, from the reformulation's own samples, 3.6e-21: inside.
    assert window_check(nudged("Fraction(3, 10**11)", "2")) is None
    # A shift of 1.5 * 10^-10 gives 0 against 2.25e-20: one margin outside.
    reason = window_check(nudged("Fraction(15, 10**11)", "2"))
    assert reason is not None and "changes the margin at {'t': '2'}" in reason


def test_equality_case_window_ignores_a_declared_precision() -> None:
    # The maps declare 50 digits but move t by 10^-15, so the margin comes
    # back as 1e-30. The window takes the original sample's 30 digits
    # (10^-20), not the 50 the reformulation declares (10^-40).
    source = (
        nudged("Fraction(1, 10**15)", "2")
        .replace("precision_digits=x.precision_digits", "precision_digits=50")
        .replace("precision_digits=y.precision_digits", "precision_digits=50")
    )
    assert window_check(source) is None


def test_equality_case_window_is_not_widened_by_the_new_sampler() -> None:
    # The reformulation samples at 20 digits, where the window would be
    # 10^-10, and only there does its map back move t by 10^-6. Margins of
    # 1e-12 and 4e-12 are judged at the original sampler's 30 digits.
    source = nudged("(Fraction(1, 10**6) if y.precision_digits == 20 else 0)", "2").replace(
        "str(2)}, precision_digits=30)", "str(2)}, precision_digits=20)"
    )
    assert "precision_digits=20" in source
    reason = window_check(source)
    assert reason is not None and "changes the margin" in reason


def test_bad_reformulation_is_not_attacked(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    certify = partial(check_certificate, Integers, assumptions=1)
    result = reformulate_and_attack(
        store.load(f"{RUN}.a"),
        Integers,
        certify=certify,
        ledger=ledger,
        budget=BUDGET,
        backends=all_say(fenced(SHIFTED)),
        search=no_search(),
        rng=random.Random(0),
        max_reformulations=2,
        checks=40,
    )
    assert not result.killed
    assert [r.accepted for r in result.reformulations] == [False, False]
    assert all(r.coverage is None for r in result.reformulations)


def test_reformulation_kill_is_certified_in_original_variables(
    store: RecordStore, ledger: Ledger
) -> None:
    store.create(make_record())
    certify = partial(check_certificate, Integers, assumptions=1)
    direct = attack(Integers, no_search(), random.Random(0), assumptions=1, certify=certify)
    assert not direct.killed
    fakes = all_say(fenced(HALVES))
    result = reformulate_and_attack(
        store.load(f"{RUN}.a"),
        Integers,
        certify=certify,
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=no_search(starts=64),
        rng=random.Random(0),
        checks=40,
    )
    assert result.killed
    cert = result.certificate
    assert isinstance(cert, ExactCertificate)
    assert set(cert.point.values) == {"t"}
    assert scalar(cert.point, "t") == Fraction(11, 2)
    assert result.reformulations[0].accepted
    # The reformulation was asked of a checker family, Codex, never the author (Claude).
    assert result.reformulations[0].family is Family.codex
    assert fakes[Family.claude].prompts == []
    assert len(fakes[Family.codex].prompts) == 1


@pytest.mark.live
def test_s7_joint_law_reformulation_kills(store: RecordStore, ledger: Ledger) -> None:
    """A live model, given S7 and the pilot's hint, finds a kill through a reformulation.

    The pilot found S7's counterexample only by searching over joint laws in
    place of (source, distortion, slope). Run with `-m live`.
    """
    record = Record(
        id=f"{RUN}.s7",
        run_id=RUN,
        pair=PAIR,
        mode="plain",
        statement=(
            "For any finite source p and any distortion d: X x Y -> [0, 1], "
            "R(D) - 2 D^2 is convex on [D_min, D_max]."
        ),
        objects=["p", "d", "R(D)"],
        assumptions=["p is a probability vector", "every d(x, y) lies in [0, 1]"],
        domain_of_validity="D_min <= D1 < D2 < D3 <= D_max",
        instance_family=(
            "p: n_x decimals; d: n_x * n_y decimals; s: 3 slopes; q: 3 output laws of n_y "
            "decimals; n_x, n_y in 2..3"
        ),
        provenance=Provenance(family=Family.claude, model="m", prompt_hash="h"),
    )
    store.create(record)
    certify = partial(check_certificate, S7Encoding, assumptions=2)
    result = reformulate_and_attack(
        record,
        S7Encoding,
        certify=certify,
        ledger=ledger,
        budget=BUDGET,
        backends=default_backends(ledger.manifest),
        search=SearchBudget(starts=32, local_evaluations=200, boundary_rays=8, digits=40),
        rng=random.Random(0),
        original_source=inspect.getsource(s7_module),
        hint="Search over joint laws of (X, Y) in place of (source, distortion, slope).",
    )
    assert result.killed, [r.reason for r in result.reformulations]


# --- mechanisms ---


class FixedSeeds(random.Random):
    """An rng whose getrandbits gives the listed seeds in turn."""

    def __init__(self, seeds: list[int]) -> None:
        super().__init__(0)
        self.seeds = list(seeds)

    def getrandbits(self, k: int, /) -> int:
        return self.seeds.pop(0)


def seeds_with(failing: int, total: int = 10) -> list[int]:
    """Seeds where exactly `failing` give random.Random(seed).random() < 1/2."""
    low = [s for s in range(1000) if random.Random(s).random() < 0.5][:failing]
    high = [s for s in range(1000) if random.Random(s).random() >= 0.5][: total - failing]
    return low + high


KILL = ExactCertificate(
    point=Instance(values={"t": "-1"}, precision_digits=30), margin=Fraction(-1)
)


@pytest.mark.parametrize(("failing", "passed"), [(10, True), (9, True), (8, False)])
def test_mechanism_needs_nine_of_ten(
    store: RecordStore, ledger: Ledger, failing: int, passed: bool
) -> None:
    store.create(make_record())
    fakes = all_say(fenced(mechanism("1/2")))
    result = check_mechanism(
        store.load(f"{RUN}.a"),
        KILL,
        make=Line,
        certify=partial(check_certificate, Line, assumptions=1),
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        rng=FixedSeeds(seeds_with(failing)),
    )
    assert result.tried == 10
    assert result.held == failing
    assert result.passed is passed
    # The author is Claude, so the checker is Codex.
    assert result.family is Family.codex
    assert fakes[Family.claude].prompts == []
    assert len(fakes[Family.codex].prompts) == 1


def test_mechanism_with_a_false_predicate_does_not_hold(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    source = mechanism("1").replace("return True", "return False")
    result = check_mechanism(
        store.load(f"{RUN}.a"),
        KILL,
        make=Line,
        certify=partial(check_certificate, Line, assumptions=1),
        ledger=ledger,
        budget=BUDGET,
        backends=all_say(fenced(source)),
        rng=random.Random(0),
    )
    assert result.tried == 10
    assert result.held == 0 and not result.passed
    assert all("predicate" in reason for reason in result.reasons)


def test_coverage_report_round_trips() -> None:
    result = attack(Integers, no_search(), random.Random(0), assumptions=1)
    report = result.coverage
    assert report.starts == 8 and report.worst_point is not None
    assert CoverageReport.model_validate(json.loads(report.model_dump_json())) == report


# --- tool failures while certifying ---


HANGS = (
    toy_source("t - 4")
    .replace(
        '        t = to_fraction(x.values["t"])\n        return t - 4\n',
        "        while True:\n            pass\n",
        1,
    )
    .replace(
        "        value = self.exact_margin(x)\n"
        "        return mpmath.mpf(value.numerator) / value.denominator\n",
        '        return mpmath.mpf(str(x.values["t"])) - 4\n',
        1,
    )
)
"""The false toy, but `exact_margin` never returns: every certificate times out."""


def test_certificate_timeout_never_becomes_a_survival(store: RecordStore, ledger: Ledger) -> None:
    assert "while True" in HANGS and "mpmath.mpf(str(" in HANGS
    record_id = encoded(store, HANGS)
    path = store.root / "runs" / RUN / "records" / f"{record_id}.json"
    before = path.read_bytes()
    fakes = all_say("no reformulation")
    with pytest.raises(CertificationFailed, match="timed out"):
        run_falsifier_stage(
            record_id,
            ledger=ledger,
            budget=BUDGET,
            backends=fakes,
            search=SearchBudget(starts=4, local_evaluations=0, boundary_rays=0, max_certify=1),
            timeout_s=3,
        )
    assert path.read_bytes() == before
    assert store.load(record_id).status is Status.proposed
    # It stopped before spending model budget on reformulations.
    assert all(fake.prompts == [] for fake in fakes.values())


def test_failed_probe_is_not_cached(monkeypatch: pytest.MonkeyPatch) -> None:
    real = sandbox.run_encoding
    runs: list[int] = []

    def flaky(source: str, calls: sandbox.EncodingCalls, timeout_s: float) -> EncodingOutput:
        runs.append(len(calls))
        if len(runs) == 1:
            return EncodingOutput(failure="the encoding timed out after 1s")
        return real(source, calls, timeout_s)

    monkeypatch.setattr(sandbox, "run_encoding", flaky)
    make = Sandboxed(FALSE_TOY, Family.claude)
    with pytest.raises(SandboxFailure, match="timed out"):
        make()
    assert make.failures == ("the encoding timed out after 1s",)
    assert isinstance(make(), ExactMargin)


# --- one bad point in a sandbox batch ---

HANGS_AT_7 = toy_source("t - 4 if t != 7 else Fraction(sum(range(10**13)))")


def toy_point(t: int) -> Instance:
    return Instance(values={"t": str(t)}, precision_digits=30)


def test_a_point_that_hangs_the_sandbox_fails_only_itself() -> None:
    # The local runs share one child per round; a hang at one run's point must not
    # spoil the others' points (and the tracker would cache the spoilt results).
    evaluator = SandboxEvaluator(HANGS_AT_7, timeout_s=3)
    first, second, bad = evaluator.evaluate([toy_point(1), toy_point(2), toy_point(7)])
    assert first.valid and first.margin == -3
    assert second.valid and second.margin == -2
    assert not bad.valid and bad.error is not None and "timed out" in bad.error


def test_an_encoding_that_cannot_load_is_not_retried_point_by_point(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    runs: list[int] = []
    real = search_module.run_encoding

    def counting(source: str, calls: sandbox.EncodingCalls, timeout_s: float) -> EncodingOutput:
        runs.append(len(calls))
        return real(source, calls, timeout_s)

    monkeypatch.setattr(search_module, "run_encoding", counting)
    broken = FALSE_TOY + "\nraise RuntimeError('broken')\n"
    results = SandboxEvaluator(broken).evaluate([toy_point(t) for t in range(5)])
    assert all(not e.valid and e.error and "broken" in e.error for e in results)
    # The batch, the empty-encoding probe, and this encoding with no calls: no more.
    assert len(runs) <= 3


def test_stepwise_nelder_mead_matches_scipy_without_ties() -> None:
    def rosen(v: npt.NDArray[np.float64]) -> float:
        return float(sum(100 * (v[1:] - v[:-1] ** 2) ** 2 + (1 - v[:-1]) ** 2))

    x0 = np.array([-1.2, 1.0, 0.5])
    simplex = np.vstack([x0] + [x0 + np.eye(3)[i] * 0.1 for i in range(3)])
    theirs: list[list[float]] = []

    def f(v: npt.NDArray[np.float64]) -> float:
        theirs.append(v.tolist())
        return rosen(v)

    minimize(
        f,
        x0,
        method="Nelder-Mead",
        options={"maxfev": 150, "initial_simplex": simplex, "xatol": 1e-12, "fatol": 1e-15},
    )
    ours: list[list[float]] = []
    gen = search_module._nelder_mead(simplex, 150)  # pyright: ignore[reportPrivateUsage]
    try:
        v = next(gen)
        while True:
            ours.append(v.tolist())
            v = gen.send(rosen(v))
    except StopIteration:
        pass
    assert ours == theirs


# --- the time cap (bead minilab-6dac78) ---


class Ticks:
    """A clock that only moves when a test moves it."""

    def __init__(self) -> None:
        self.now = 0.0

    def __call__(self) -> float:
        return self.now


class TickingEvaluator(CountingEvaluator):
    """A CountingEvaluator whose every batch takes one second on `clock`."""

    def __init__(self, enc: Planted, clock: Ticks) -> None:
        super().__init__(enc)
        self.clock = clock

    def evaluate(self, points: Sequence[Instance]) -> list[Evaluation]:
        self.clock.now += 1
        return super().evaluate(points)


def test_search_stops_at_the_time_cap() -> None:
    budget = SearchBudget(starts=8, local_evaluations=60, boundary_rays=4)
    full = search(LocalEvaluator(Planted()), budget, random.Random(1))
    clock = Ticks()
    evaluator = TickingEvaluator(Planted(), clock)
    capped = search(evaluator, budget, random.Random(1), deadline=Deadline(5, clock=clock))
    # The starts batch ends at second 1, four local rounds at seconds 2 to 5,
    # and then the cap stops every further batch, boundary rays included.
    assert len(evaluator.batches) == 5
    assert capped.capped and not full.capped
    assert capped.local_evaluations == 4 * 8 < full.local_evaluations
    assert capped.boundary_points == 0 < full.boundary_points
    report = coverage_of(capped)
    assert report.capped and not coverage_of(full).capped
    assert any("time cap" in line for line in report.uncovered)
    assert not any("time cap" in line for line in coverage_of(full).uncovered)


def test_a_search_that_finishes_inside_the_cap_is_not_capped() -> None:
    budget = SearchBudget(starts=8, local_evaluations=60, boundary_rays=4)
    clock = Ticks()
    outcome = search(
        TickingEvaluator(Planted(), clock),
        budget,
        random.Random(1),
        deadline=Deadline(10_000, clock=clock),
    )
    assert not outcome.capped
    assert (
        outcome.local_evaluations
        == search(LocalEvaluator(Planted()), budget, random.Random(1)).local_evaluations
    )


def test_no_reformulation_is_asked_for_after_the_time_cap(
    store: RecordStore, ledger: Ledger
) -> None:
    store.create(make_record())
    fakes = all_say(fenced(SHIFTED))
    result = reformulate_and_attack(
        store.load(f"{RUN}.a"),
        Integers,
        certify=partial(check_certificate, Integers, assumptions=1),
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=no_search(),
        rng=random.Random(0),
        max_reformulations=2,
        checks=40,
        deadline=Deadline(0, clock=Ticks()),
    )
    assert not result.killed
    assert result.reformulations == []
    assert result.reformulations_not_tried == 2
    assert all(fake.prompts == [] for fake in fakes.values())


def test_stage_writes_a_capped_survival_with_its_coverage(
    store: RecordStore, ledger: Ledger
) -> None:
    record_id = encoded(store, TRUE_TOY)
    fakes = all_say(fenced(HALVES))
    result = run_falsifier_stage(
        record_id,
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=SearchBudget(starts=6, local_evaluations=50, boundary_rays=2),
        max_reformulations=2,
        checks=40,
        time_cap_s=0,
    )
    assert result.status is Status.survived
    output = store.load(record_id).stages[Stage.falsifier]
    assert output.data["time_cap"] == {
        "seconds": 0.0,
        "hit": True,
        "reformulations_not_tried": 2,
    }
    assert "time cap" in output.notes
    report = CoverageReport.model_validate_json(
        (store.root / "runs" / RUN / output.evidence[0]).read_text()
    )
    assert report.capped
    assert report.evaluations > 0
    assert report.local_evaluations == 0
    assert all(fake.prompts == [] for fake in fakes.values())


def test_stage_reports_an_uncapped_run(store: RecordStore, ledger: Ledger) -> None:
    record_id = encoded(store, TRUE_TOY)
    run_falsifier_stage(
        record_id,
        ledger=ledger,
        budget=BUDGET,
        backends=all_say(fenced(HALVES)),
        search=SearchBudget(starts=6, local_evaluations=0, boundary_rays=2),
        max_reformulations=1,
        checks=40,
    )
    output = store.load(record_id).stages[Stage.falsifier]
    assert output.data["time_cap"] == {
        "seconds": FALSIFIER_TIME_CAP_S,
        "hit": False,
        "reformulations_not_tried": 0,
    }
    assert FALSIFIER_TIME_CAP_S == 1200


def test_a_kill_found_before_the_cap_is_still_certified(store: RecordStore, ledger: Ledger) -> None:
    record_id = encoded(store, FALSE_TOY)
    result = run_falsifier_stage(
        record_id,
        ledger=ledger,
        budget=BUDGET,
        backends=all_say(fenced("import os\nENCODING = object\n")),
        search=SearchBudget(starts=6, local_evaluations=50, boundary_rays=0),
        time_cap_s=0,
    )
    assert result.status is Status.killed
    output = store.load(record_id).stages[Stage.falsifier]
    assert f"falsifier/{record_id}.certificate.json" in output.evidence
    assert output.data["time_cap"] == {"seconds": 0.0, "hit": True, "reformulations_not_tried": 0}


class ArmedTicks(Ticks):
    """A clock that stands still until armed, then moves one second per reading."""

    def __init__(self) -> None:
        super().__init__()
        self.armed = False

    def __call__(self) -> float:
        if self.armed:
            self.now += 1
        return self.now


def arming(clock: ArmedTicks, text: str) -> Reply:
    """A reply that arms `clock`, so time starts once a reformulation is asked for."""

    def reply(prompt: str) -> str:
        clock.armed = True
        return text

    return reply


@pytest.mark.parametrize("max_reformulations", [1, 2])
def test_a_reformulation_search_stopped_by_the_cap_is_reported(
    store: RecordStore, ledger: Ledger, max_reformulations: int
) -> None:
    # The direct search runs on a stopped clock. Once the first reformulation is
    # asked for, each reading moves the clock: the checks after the reply and
    # after the maps pass read 1 and 2, and the search's first local round reads
    # 3, the cap. A second reformulation is then not tried.
    record_id = encoded(store, TRUE_TOY)
    clock = ArmedTicks()
    fakes = {f: FakeBackend(f, arming(clock, fenced(HALVES))) for f in ACTIVE_FAMILIES}
    run_falsifier_stage(
        record_id,
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=SearchBudget(starts=6, local_evaluations=20, boundary_rays=2),
        max_reformulations=max_reformulations,
        checks=40,
        time_cap_s=3,
        clock=clock,
    )
    output = store.load(record_id).stages[Stage.falsifier]
    attempts = output.data["reformulations"]
    assert isinstance(attempts, list) and len(attempts) == 1
    attempt = attempts[0]
    assert isinstance(attempt, dict) and attempt["accepted"] is True
    attempt_coverage = attempt["coverage"]
    assert isinstance(attempt_coverage, dict) and attempt_coverage["capped"] is True
    assert attempt_coverage["local_evaluations"] == 0
    assert output.data["time_cap"] == {
        "seconds": 3.0,
        "hit": True,
        "reformulations_not_tried": max_reformulations - 1,
    }
    # The direct search was not capped, but the record's coverage report says
    # the cap stopped the falsifier.
    report = CoverageReport.model_validate_json(
        (store.root / "runs" / RUN / output.evidence[0]).read_text()
    )
    assert report.capped
    assert report.local_evaluations > 0
    assert any("reformulation's search stopped" in line for line in report.uncovered)
    assert any("not searched" in line for line in report.uncovered) is (max_reformulations == 2)


def test_a_reformulation_whose_reply_comes_after_the_cap_is_not_searched(
    store: RecordStore, ledger: Ledger
) -> None:
    store.create(make_record())
    clock = Ticks()

    def late(prompt: str) -> str:
        clock.now = 100
        return fenced(SHIFTED)

    fakes = {f: FakeBackend(f, late) for f in ACTIVE_FAMILIES}
    result = reformulate_and_attack(
        store.load(f"{RUN}.a"),
        Integers,
        certify=partial(check_certificate, Integers, assumptions=1),
        ledger=ledger,
        budget=BUDGET,
        backends=fakes,
        search=no_search(),
        rng=random.Random(0),
        max_reformulations=2,
        checks=40,
        deadline=Deadline(50, clock=clock),
    )
    assert result.reformulations == []
    assert result.reformulations_not_tried == 2
    assert sum(len(fake.prompts) for fake in fakes.values()) == 1


def test_the_cap_does_not_drop_edge_points_the_search_already_found() -> None:
    # The cap lands exactly as the last bisection batch ends: the search spent
    # its whole budget, so it is not capped and keeps its edge points.
    budget = SearchBudget(starts=8, local_evaluations=0, boundary_rays=4)
    full = search(LocalEvaluator(Planted()), budget, random.Random(1))
    counter = CountingEvaluator(Planted())
    search(counter, budget, random.Random(1))
    clock = Ticks()
    capped = search(
        TickingEvaluator(Planted(), clock),
        budget,
        random.Random(1),
        deadline=Deadline(len(counter.batches), clock=clock),
    )
    assert capped.boundary_points == full.boundary_points > 0
    assert not capped.capped
