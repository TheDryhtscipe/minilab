"""Tests for dual encodings and their agreement (build plan doc-5wh, Task 7, second half).

Two families each write an encoding from the record alone. Both run in the
sandbox on the same samples; margins and predicates must agree. A broken
encoding is asked for once more. Disagreement makes the record `ambiguous` and
asks the generator family for a sharper statement, which becomes a child
record. A record that is still ambiguous after two sharpenings is `abandoned`
(minilab-e47de8).

Every model here is a fake backend. The encodings really run in the sandbox.
"""

import json
from collections.abc import Callable, Mapping
from datetime import UTC, datetime
from pathlib import Path

import pytest

import minilab.encoding.sandbox as sandbox_module
from minilab.encoding.agree import (
    Agreement,
    SandboxUnavailable,
    agree,
    child_id,
    encode_twice,
    make_child,
    run_encoding_stage,
)
from minilab.encoding.prompts import encoding_prompt, extract_source, parse_statement
from minilab.ledger import Ledger
from minilab.models.adapter import Budget, ModelReply
from minilab.records import (
    ACTIVE_FAMILIES,
    Family,
    Provenance,
    Record,
    RecordExists,
    RecordStore,
    Stage,
    Status,
)
from minilab.run import DEFAULT_MODELS, MemoryPolicy, RunManifest, default_models, save_manifest

RUN = "run-1"
PAIR = ("information-theory", "optimisation")


def toy(
    margin: str,
    *,
    key: str = "t",
    name: str = "Toy",
    capability: bool = True,
    exact: str | None = None,
    sample: str = "rng.randint(0, 9)",
) -> str:
    """An encoding over one integer parameter `key` in 0..9 whose margin is `margin`.

    `margin` and `exact` (the exact_margin, by default the same) are expressions
    in the Fraction `t`. `sample` draws the parameter.
    """
    exact_method = (
        f"""
    def exact_margin(self, x: Instance) -> Fraction:
        t = to_fraction(x.values["{key}"])
        return {exact or margin}
"""
        if capability
        else ""
    )
    return f"""
import random
from fractions import Fraction

import mpmath

from minilab.encoding.api import Instance, to_fraction


class {name}:
    def margin(self, x: Instance) -> mpmath.mpf:
        t = to_fraction(x.values["{key}"])
        value = {margin}
        return mpmath.mpf(value.numerator) / value.denominator

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        t = to_fraction(x.values["{key}"])
        return 0 <= t <= 9

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        return Instance(values={{"{key}": str({sample})}}, precision_digits=30)
{exact_method}

ENCODING = {name}
"""


GOOD = toy("1 - t / 10")
OFF = toy("2 - t / 10", name="Off")
RENAMED = toy("1 - t / 10", key="s", name="Renamed")
BROKEN = "import os\n" + GOOD


def fenced(source: str) -> str:
    return f"Here is the encoding.\n\n```python\n{source}\n```\n"


SHARPER = {
    "statement": "For t in 0..9, 1 - t/10 >= 0.",
    "objects": ["t"],
    "assumptions": ["t is an integer"],
    "domain_of_validity": "0 <= t <= 9",
    "instance_family": "t: an integer in 0..9",
}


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


def is_encoding_prompt(prompt: str) -> bool:
    return "ENCODING" in prompt


def in_turn(*sources: str) -> Callable[[], str]:
    """Each call gives the next source; the last one repeats."""
    queue = list(sources)

    def next_source() -> str:
        return queue.pop(0) if len(queue) > 1 else queue[0]

    return next_source


def backends(
    claude: str | Callable[[], str],
    codex: str | Callable[[], str],
    sharper: str = json.dumps(SHARPER),
) -> dict[Family, FakeBackend]:
    """Claude and Codex encode with the given sources; any family answers a sharpen call."""

    def answer(source: str | Callable[[], str]) -> Reply:
        def reply(prompt: str) -> str:
            if not is_encoding_prompt(prompt):
                return sharper
            return fenced(source if isinstance(source, str) else source())

        return reply

    return {
        Family.claude: FakeBackend(Family.claude, answer(claude)),
        Family.codex: FakeBackend(Family.codex, answer(codex)),
        Family.local: FakeBackend(Family.local, answer(GOOD)),
    }


def sharpen_calls(fakes: Mapping[Family, FakeBackend]) -> list[str]:
    """The prompts that asked the generator (Claude) for a sharper statement."""
    return [p for p in fakes[Family.claude].prompts if not is_encoding_prompt(p)]


def make_record(local: str = "a", author: Family = Family.claude) -> Record:
    return Record(
        id=f"{RUN}.{local}",
        run_id=RUN,
        pair=PAIR,
        mode="plain",
        statement="For every integer t in 0..9, 1 - t/10 >= 0.",
        objects=["t"],
        assumptions=["t is an integer"],
        domain_of_validity="0 <= t <= 9",
        instance_family="t: an integer in 0..9",
        provenance=Provenance(family=author, model="m", prompt_hash="h"),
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


BUDGET = Budget(tokens_per_pair=1_000_000)


# --- agree ---


def test_agreeing_encodings_pass() -> None:
    result = agree(GOOD, toy("(10 - t) / 10", name="Other"), n=20, assumptions=1)
    assert result == Agreement(agreed=True, compared=20, reason=None)


def test_disagreeing_margins_do_not_agree() -> None:
    result = agree(GOOD, OFF, n=20, assumptions=1)
    assert not result.agreed and result.broken is None
    assert result.reason is not None and "margin differs" in result.reason


def test_tiny_margins_of_opposite_sign_do_not_agree() -> None:
    small = toy("Fraction(1, 10**40) * (1 - t / 10)", name="Small")
    flipped = toy("-Fraction(1, 10**40) * (1 - t / 10)", name="Flipped")
    result = agree(small, flipped, n=20, assumptions=1)
    assert not result.agreed
    assert result.reason is not None and "margin differs" in result.reason


def test_margins_are_compared_beyond_double_precision() -> None:
    # A gap of 1e-17 relative is below a double's resolution; at 30 digits it shows.
    nudged = toy("1 - t / 10 + Fraction(1, 10**17)", name="Nudged")
    assert agree(GOOD, nudged, n=20, rtol=1e-9, assumptions=1).agreed
    result = agree(GOOD, nudged, n=20, rtol=1e-20, assumptions=1)
    assert not result.agreed
    assert result.reason is not None and "margin differs" in result.reason


SQUARE = toy("(t - 5) ** 2 / 10", name="Square")


def noisy(
    radius: str,
    *,
    exact_at_5: str | None = None,
    pair_at_5: str | None = None,
    digits: int = 30,
) -> str:
    """Like SQUARE, but at t = 5 the margin is -1e-40, as rounding noise gives.

    Its margin_ball there is a ball of `radius` (a Python expression) around
    -1e-40. With `exact_at_5`, it also has an exact_margin, which gives that
    value at t = 5; with `pair_at_5`, a primal_dual giving that pair of arbs.
    Its samples ask for `digits` digits.
    """
    exact = (
        f"""
    def exact_margin(self, x: Instance) -> Fraction:
        t = to_fraction(x.values["t"])
        return {exact_at_5} if t == 5 else (t - 5) ** 2 / 10
"""
        if exact_at_5 is not None
        else ""
    )
    pair = (
        f"""
    def primal_dual(self, x: Instance) -> tuple[flint.arb, flint.arb]:
        t = to_fraction(x.values["t"])
        if t == 5:
            return {pair_at_5}
        value = (t - 5) ** 2 / 10
        ball = flint.arb(flint.fmpq(value.numerator, value.denominator))
        return ball, ball
"""
        if pair_at_5 is not None
        else ""
    )
    return f"""
import random
from fractions import Fraction

import flint
import mpmath

from minilab.encoding.api import Instance, to_fraction


class Noisy:
    def margin(self, x: Instance) -> mpmath.mpf:
        t = to_fraction(x.values["t"])
        if t == 5:
            return mpmath.mpf(-1) / mpmath.mpf(10) ** 40
        value = (t - 5) ** 2 / 10
        return mpmath.mpf(value.numerator) / value.denominator

    def margin_ball(self, x: Instance) -> flint.arb:
        t = to_fraction(x.values["t"])
        if t == 5:
            return flint.arb(flint.fmpq(-1, 10**40)) + flint.arb(0, {radius})
        value = (t - 5) ** 2 / 10
        return flint.arb(flint.fmpq(value.numerator, value.denominator))

    def assumptions(self, x: Instance) -> list[bool]:
        return [True]

    def in_domain(self, x: Instance) -> bool:
        t = to_fraction(x.values["t"])
        return 0 <= t <= 9

    def near_degenerate(self, x: Instance) -> bool:
        return False

    def sample(self, rng: random.Random) -> Instance:
        return Instance(values={{"t": str(rng.randint(0, 9))}}, precision_digits={digits})
{exact}{pair}

ENCODING = Noisy
"""


def square(digits: int) -> str:
    """SQUARE, sampling at `digits` digits."""
    return SQUARE.replace("precision_digits=30", f"precision_digits={digits}")


@pytest.mark.parametrize(
    ("digits", "radius"),
    [
        (30, "1e-28"),  # the size of the noise in the smoke run
        (30, "1e-21"),  # just inside 10^-(30 - 10)
        (41, "1e-32"),  # just inside 10^-(41 - 10)
        (20, "1e-28"),  # the fewest digits that may call a margin zero
    ],
)
def test_equality_case_with_tight_enclosures_agrees(digits: int, radius: str) -> None:
    # At t = 5 one margin is exactly 0 and the other is -1e-40, but both
    # enclosures contain zero and are tighter than 10^-(p - 10).
    noise = noisy(radius, digits=digits)
    assert agree(square(digits), noise, n=20, assumptions=1).agreed
    assert agree(noise, square(digits), n=20, assumptions=1).agreed


@pytest.mark.parametrize("noisy_first", [False, True])
@pytest.mark.parametrize(
    ("radius", "digits", "exact_at_5", "pair_at_5"),
    [
        ("1e-10", 30, None, None),  # contains zero, but too loose to call it zero
        ("1e-19", 30, None, None),  # just outside 10^-(30 - 10)
        ("1e-30", 41, None, None),  # just outside 10^-(41 - 10)
        ("1e-28", 19, None, None),  # tight, but the sample asks for too few digits
        ("1e-50", 30, None, None),  # tight, and certainly below zero
        # The ball holds zero; the exact margin, tighter still, does not.
        ("1e-28", 30, "Fraction(-1, 10**40)", None),
        # The ball holds zero; the duality bounds, looser, do not. (An arb
        # radius has about 30 bits, so the union must stay well clear of zero.)
        (
            "1e-35",
            30,
            None,
            "(flint.arb(flint.fmpq(-1, 10**33)), flint.arb(flint.fmpq(-1, 10**41)))",
        ),
    ],
)
def test_equality_case_needs_every_enclosure_tight_around_zero(
    radius: str, digits: int, exact_at_5: str | None, pair_at_5: str | None, noisy_first: bool
) -> None:
    noise = noisy(radius, exact_at_5=exact_at_5, pair_at_5=pair_at_5, digits=digits)
    pair = (noise, square(digits)) if noisy_first else (square(digits), noise)
    result = agree(*pair, n=20, assumptions=1)
    assert not result.agreed and result.broken is None
    assert result.reason is not None and "margin differs" in result.reason
    assert "'t': Fraction(5, 1)" in result.reason


def test_parameter_names_must_match() -> None:
    result = agree(GOOD, RENAMED, n=20, assumptions=1)
    assert not result.agreed and result.broken is None
    assert result.reason is not None and "parameter names" in result.reason


def test_disagreeing_predicates_do_not_agree() -> None:
    narrow = toy("1 - t / 10", name="Narrow").replace("0 <= t <= 9", "0 <= t <= 5")
    result = agree(GOOD, narrow, n=40, assumptions=1)
    assert not result.agreed
    assert result.reason is not None and "in_domain" in result.reason


def test_assumption_count_must_match_the_record() -> None:
    result = agree(GOOD, GOOD, n=10, assumptions=2)
    assert not result.agreed and result.broken == "a"
    assert result.reason is not None and "assumptions" in result.reason


def test_encoding_needs_a_certificate_capability() -> None:
    result = agree(GOOD, toy("1 - t / 10", name="Bare", capability=False), n=10, assumptions=1)
    assert not result.agreed and result.broken == "b"
    assert result.reason is not None and "exact_margin" in result.reason


def test_certificate_method_must_match_its_margin() -> None:
    liar = toy("1 - t / 10", name="Liar", exact="Fraction(-1000)")
    result = agree(GOOD, liar, n=10, assumptions=1)
    assert not result.agreed and result.broken == "b"
    assert result.reason is not None and "contradicts its margin" in result.reason


def test_constant_sampler_is_broken() -> None:
    stuck = toy("1 - t / 5", name="Stuck", sample="0")
    result = agree(stuck, toy("1 - t / 10", name="Also", sample="0"), n=20, assumptions=1)
    assert not result.agreed and result.broken == "a"
    assert result.reason is not None and "same point" in result.reason


def test_failing_encoding_is_broken() -> None:
    result = agree(GOOD, BROKEN, n=10, assumptions=1)
    assert not result.agreed and result.broken == "b"
    assert result.reason is not None and "forbidden import" in result.reason


def test_out_of_domain_samples_do_not_count_as_agreement() -> None:
    outside = GOOD.replace("rng.randint(0, 9)", "rng.randint(20, 29)")
    result = agree(outside, outside, n=10, assumptions=1)
    assert not result.agreed
    assert result.reason is not None and "in the domain" in result.reason


def test_broken_sandbox_raises(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sandbox_module, "_command", lambda: ["false"])
    with pytest.raises(SandboxUnavailable):
        agree(GOOD, GOOD, n=10, assumptions=1)


# --- prompts ---


def test_encoding_prompt_asks_for_names_and_a_capability() -> None:
    prompt = encoding_prompt(make_record())
    assert "t: an integer in 0..9" in prompt
    for capability in ("exact_margin", "margin_ball", "primal_dual"):
        assert capability in prompt
    assert "ENCODING" in prompt


def test_extract_source_takes_the_fenced_block() -> None:
    assert extract_source(fenced(GOOD)).strip() == GOOD.strip()
    assert extract_source(GOOD) == GOOD


@pytest.mark.parametrize(
    "text",
    ["not json", json.dumps({**SHARPER, "statement": " "}), json.dumps(["a"]), "{}"],
)
def test_parse_statement_refuses_bad_replies(text: str) -> None:
    with pytest.raises(ValueError):
        parse_statement(text)


def test_parse_statement_reads_a_fenced_reply() -> None:
    parsed = parse_statement(f"Sure.\n```json\n{json.dumps(SHARPER)}\n```")
    assert parsed.statement == SHARPER["statement"]


# --- encode_twice ---


@pytest.mark.parametrize("author", [Family.gemini, Family.claude, Family.codex])
def test_encoders_are_claude_and_codex(
    store: RecordStore, ledger: Ledger, author: Family
) -> None:
    record = make_record(author=author)
    store.create(record)
    fakes = backends(GOOD, OFF)
    a, b = encode_twice(record, ledger=ledger, budget=BUDGET, backends=fakes)
    assert {a.family, b.family} == {Family.claude, Family.codex}
    by_family = {a.family: a, b.family: b}
    assert by_family[Family.claude].source.strip() == GOOD.strip()
    assert by_family[Family.codex].source.strip() == OFF.strip()
    # Neither encoder sees the other's output: both get the same prompt, from the record.
    assert fakes[Family.claude].prompts == fakes[Family.codex].prompts == [encoding_prompt(record)]


# --- the encoding stage and the ambiguous rounds ---


def test_agreed_record_keeps_its_status_and_stores_both_encodings(
    store: RecordStore, ledger: Ledger
) -> None:
    store.create(make_record())
    result = run_encoding_stage(
        f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=backends(GOOD, GOOD), n=10
    )
    assert result.agreement.agreed
    assert result.child is None
    record = store.load(f"{RUN}.a")
    assert record.status is Status.proposed
    output = record.stages[Stage.encoding]
    assert sorted(output.evidence) == [
        f"encodings/{RUN}.a.claude.py",
        f"encodings/{RUN}.a.codex.py",
    ]
    for path in output.evidence:
        assert (store.root / "runs" / RUN / path).read_text().strip() == GOOD.strip()
    assert set(result.sources) == {Family.claude, Family.codex}


def test_broken_encoding_is_asked_for_once_more(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    fakes = backends(GOOD, in_turn(BROKEN, GOOD))
    result = run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=fakes, n=10)
    assert result.agreement.agreed
    assert store.load(f"{RUN}.a").stages[Stage.encoding].data["reasked"] == ["codex"]
    retry = fakes[Family.codex].prompts[1]
    assert "failed a check" in retry and "forbidden import" in retry
    assert len(fakes[Family.claude].prompts) == 1
    assert sharpen_calls(fakes) == []


def test_encoding_broken_twice_gives_ambiguous(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    fakes = backends(GOOD, BROKEN)
    result = run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=fakes, n=10)
    assert result.status is Status.ambiguous
    assert len(fakes[Family.codex].prompts) == 2
    assert result.child is not None


def test_disagreeing_encodings_give_ambiguous(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    fakes = backends(GOOD, OFF)
    result = run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=fakes, n=10)
    assert not result.agreement.agreed
    assert store.load(f"{RUN}.a").status is Status.ambiguous
    # A disagreement is not a broken encoding: no family is asked again.
    assert len(fakes[Family.codex].prompts) == 1
    # The generator family (Claude) was asked for a sharper statement.
    assert len(sharpen_calls(fakes)) == 1
    assert result.child is not None and result.child == child_id(make_record())
    child = store.load(result.child)
    assert child.provenance.parents == [f"{RUN}.a"]
    assert child.provenance.family is Family.claude
    assert child.statement == SHARPER["statement"]
    assert child.status is Status.proposed
    assert Stage.encoding not in child.stages


def test_ambiguous_rounds_end_in_abandoned(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    fakes = backends(GOOD, OFF)
    record_id = f"{RUN}.a"
    statuses: list[Status] = []
    for _ in range(4):
        result = run_encoding_stage(record_id, ledger=ledger, budget=BUDGET, backends=fakes, n=10)
        statuses.append(store.load(record_id).status)
        if result.child is None:
            break
        record_id = result.child
    assert statuses == [Status.ambiguous, Status.ambiguous, Status.abandoned]
    # Two sharpen calls, none after the last round.
    assert len(sharpen_calls(fakes)) == 2


def test_unreadable_sharpening_is_abandoned_after_two_attempts(
    store: RecordStore, ledger: Ledger
) -> None:
    store.create(make_record())
    fakes = backends(GOOD, OFF, sharper="no json here")
    result = run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=fakes, n=10)
    assert result.child is None
    assert result.status is Status.abandoned
    assert store.load(f"{RUN}.a").status is Status.abandoned
    assert len(sharpen_calls(fakes)) == 2


def test_make_child_is_safe_to_repeat(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    result = run_encoding_stage(
        f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=backends(GOOD, OFF), n=10
    )
    assert result.child is not None
    assert make_child(store, f"{RUN}.a") == result.child
    assert {r.id for r in store.list(RUN)} == {f"{RUN}.a", result.child}


def test_child_id_held_by_another_record_is_refused(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    squatter = make_record(local=child_id(make_record()).split(".", 1)[1])
    store.create(squatter)
    with pytest.raises(RecordExists):
        run_encoding_stage(
            f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=backends(GOOD, OFF), n=10
        )


def test_broken_sandbox_leaves_the_record_unchanged(
    store: RecordStore, ledger: Ledger, monkeypatch: pytest.MonkeyPatch
) -> None:
    store.create(make_record())
    monkeypatch.setattr(sandbox_module, "_command", lambda: ["false"])
    fakes = backends(GOOD, GOOD)
    with pytest.raises(SandboxUnavailable):
        run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=fakes, n=10)
    record = store.load(f"{RUN}.a")
    assert record.status is Status.proposed and Stage.encoding not in record.stages
    assert sharpen_calls(fakes) == []


def test_stage_refuses_a_record_that_is_not_proposed(store: RecordStore, ledger: Ledger) -> None:
    record = make_record().model_copy(update={"instance_family": None, "status": Status.untestable})
    store.create(record)
    fakes = backends(GOOD, GOOD)
    with pytest.raises(ValueError, match="untestable"):
        run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=fakes, n=10)
    assert all(f.prompts == [] for f in fakes.values())


def test_encode_charges_the_encoding_stage(store: RecordStore, ledger: Ledger) -> None:
    store.create(make_record())
    run_encoding_stage(f"{RUN}.a", ledger=ledger, budget=BUDGET, backends=backends(GOOD, GOOD), n=5)
    stages = {(c.family, c.stage) for c in ledger.charges()}
    assert stages == {(Family.claude, Stage.encoding), (Family.codex, Stage.encoding)}
