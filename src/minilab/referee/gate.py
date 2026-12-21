"""Pre-encoding hostile referee gate (decision doc-rr3).

`referee_check` runs right after generation and before encoding to keep
textbook folklore, short on-paper exercises, and untestable pure limits out of
the expensive encoding and falsification stages.

1. **Hostile referee (`Role.referee`):** a checker family (chosen with
   `pick_checker(author, families, short=True)`) strips custom notation into
   standard terms, writes a novelty delta (`closest_known` and
   `claimed_delta`), and chooses `pass`, `known_textbook`, `paper_trivial`,
   or `untestable_limit`.
2. **Cross-family reject check (`Role.referee_verify`):** runs only when
   Call 1 proposes a reject. A second checker family (never the referee's
   family) checks whether the citation or short proof actually establishes the
   exact claimed constant, sharpness, and domain. An unreadable reply, a
   missing second checker (`NoChecker`), or an `"overturn"` decision fails
   open to `pass`.

Upheld `known_textbook` and `paper_trivial` verdicts set `Status.folklore`.
Upheld `untestable_limit` verdicts set `Status.untestable`. Passing records stay
`Status.proposed` and carry their `NoveltyDelta` forward to the human queue.
"""

import json
import re
from collections.abc import Mapping
from datetime import UTC, datetime
from typing import Literal, cast

from pydantic import BaseModel, ConfigDict, Field, JsonValue, ValidationError

from minilab.ledger import Ledger
from minilab.models.adapter import Budget, NoChecker, Role, call, pick_checker
from minilab.models.backends import Backend
from minilab.records import Family, Record, RecordStore, Stage, StageOutput, Status

RefereeVerdict = Literal["pass", "known_textbook", "paper_trivial", "untestable_limit"]
VerifyDecision = Literal["uphold", "overturn"]

_FOLKLORE_VERDICTS: frozenset[str] = frozenset({"known_textbook", "paper_trivial"})
_FENCE = re.compile(r"```[ \t]*[A-Za-z0-9_+-]*[ \t]*\n(?P<body>.*?)\n?```", re.DOTALL)


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class NoveltyDelta(_Model):
    """What is closest in prior work and what delta this conjecture claims."""

    closest_known: str
    claimed_delta: str


class RefereeDraft(_Model):
    """Parsed reply from Call 1 (`Role.referee`)."""

    model_config = ConfigDict(extra="ignore", frozen=True)

    canonical_terms: list[str] = Field(default_factory=lambda: [])
    canonical_statement: str = ""
    verdict: RefereeVerdict
    rationale: str = ""
    citation: str = ""
    short_proof: str = ""
    novelty_delta: NoveltyDelta


class VerifyResult(_Model):
    """Parsed reply from Call 2 (`Role.referee_verify`)."""

    model_config = ConfigDict(extra="ignore", frozen=True)

    decision: VerifyDecision
    reason: str = ""


class RefereeOutput(_Model):
    """Final output written to `Stage.referee` and `runs/<run_id>/referee/<id>.json`."""

    verdict: RefereeVerdict
    initial_verdict: RefereeVerdict
    rejected: bool
    referee_family: Family
    verifier_family: Family | None
    verified: bool | None
    verify_reason: str = ""
    canonical_terms: list[str] = Field(default_factory=lambda: [])
    canonical_statement: str = ""
    citation: str = ""
    short_proof: str = ""
    rationale: str = ""
    novelty_delta: NoveltyDelta
    judged: bool
    notes: str


def _json_object(text: str) -> dict[str, JsonValue] | None:
    """The first JSON object in a reply: in a code fence, the whole reply, or a brace span."""
    found = [m.group("body") for m in _FENCE.finditer(text)]
    found.append(text)
    start, end = text.find("{"), text.rfind("}")
    if 0 <= start < end:
        found.append(text[start : end + 1])
    for candidate in found:
        try:
            value: object = json.loads(candidate)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            return cast(dict[str, JsonValue], value)
    return None


def _record_text(record: Record) -> str:
    assumptions = "\n".join(f"  - {a}" for a in record.assumptions) or "  (none)"
    objects = ", ".join(record.objects) or "(none)"
    extra: list[str] = []
    gen = record.stages.get(Stage.generator)
    if gen is not None:
        hints = (
            ("closest_known", "Generator closest known"),
            ("obstruction", "Generator obstruction"),
        )
        for key, label in hints:
            val = gen.data.get(key)
            if isinstance(val, str) and val.strip():
                extra.append(f"{label}: {val}")
    extra_block = ("\n" + "\n".join(extra)) if extra else ""
    return (
        f"Statement: {record.statement}\n"
        f"Objects: {objects}\n"
        f"Assumptions:\n{assumptions}\n"
        f"Domain of validity: {record.domain_of_validity}\n"
        f"Instance family: {record.instance_family or '(none)'}\n"
        f"{extra_block}"
    )


def referee_prompt(record: Record) -> str:
    """Build the hostile referee prompt for Call 1 (`Role.referee`)."""
    return f"""Act as a strict mathematical referee (Annals / COLT / JMLR) screening a conjecture
before expensive Python encoding, falsification, and Lean formalisation.

{_record_text(record)}
First strip any custom notation and restate the claim in standard terminology.
Then choose ONE verdict:

- "known_textbook": The EXACT claim (including its claimed constant, sharpness,
  extremal case, and regime, not merely a strictly weaker cousin) is already a
  known classical or textbook theorem, even if phrased in different notation.
  You MUST give "citation" (author, theorem name, or book).
- "paper_trivial": The EXACT claim follows in at most 5 lines on paper from named
  classical theorems, standard identities, or elementary 1D calculus, including
  when the statement already gives its own short proof sketch. You MUST give
  step-by-step reasoning in "short_proof" and name any theorems used in "citation".
- "untestable_limit": A pure asymptotic or limit claim with no finite-instance
  inequality or identity that a numerical falsifier can test (for example,
  when every finite instance has margin identically zero).
- "pass": None of the above. Do NOT reject when a known theorem gives only a
  strictly looser constant (for instance a generic constant 4 bound when 1/2
  is claimed, or an unspecified constant when an exact sharp constant is
  claimed), and do NOT reject a conjecture simply because it might be false;
  false conjectures belong to the certified falsifier.

Also give a "novelty_delta" object stating the closest known result and the
exact claimed delta over it.

Answer with ONE JSON object and nothing else:
{{
  "canonical_terms": ["3 to 6 standard textbook terms or phrases"],
  "canonical_statement": "1 to 2 sentences in standard mathematical terminology",
  "verdict": "pass" | "known_textbook" | "paper_trivial" | "untestable_limit",
  "rationale": "brief explanation of your verdict",
  "citation": "named theorem(s), book, or paper if rejecting, else empty string",
  "short_proof": "<= 5 line proof sketch if paper_trivial, else empty string",
  "novelty_delta": {{
    "closest_known": "closest classical or published result",
    "claimed_delta": "what this conjecture claims beyond it (or none)"
  }}
}}"""


def verify_reject_prompt(record: Record, draft: RefereeDraft) -> str:
    """Build the cross-family gap-audit prompt for Call 2 (`Role.referee_verify`)."""
    return f"""Another referee proposed REJECTING this conjecture before numerical testing.
Audit the proposed rejection for gaps. Do not reject a genuine sharp-constant,
landscape, or frontier conjecture based on a hand-wave or weaker theorem.

{_record_text(record)}
Proposed rejection:
- verdict: {draft.verdict}
- canonical_statement: {draft.canonical_statement}
- citation: {draft.citation or "(none)"}
- short_proof: {draft.short_proof or "(none)"}
- rationale: {draft.rationale}

Audit rules:
- If verdict is "known_textbook": check whether the cited theorem actually implies
  the EXACT claimed constant, sharpness, dimension independence, and domain. If
  it gives only a strictly weaker bound or leaves the claimed sharpness open,
  answer "overturn".
- If verdict is "paper_trivial": check every step of "short_proof". If any cited
  inequality is misapplied, has the wrong constant or direction, leaves a real
  gap, or tries to prove a claim that could be false, answer "overturn".
- If verdict is "untestable_limit": if finite instances can concretely violate
  the claim, answer "overturn".

Answer with ONE JSON object and nothing else:
{{"decision": "uphold" | "overturn", "reason": "one or two sentences"}}"""


def parse_referee_draft(text: str) -> RefereeDraft | None:
    """Parse a referee reply into `RefereeDraft`, or None if invalid."""
    value = _json_object(text)
    if value is None:
        return None
    try:
        return RefereeDraft.model_validate(value)
    except ValidationError:
        return None


def parse_verify_result(text: str) -> VerifyResult | None:
    """Parse a verifier reply into `VerifyResult`, or None if invalid."""
    value = _json_object(text)
    if value is None:
        return None
    try:
        return VerifyResult.model_validate(value)
    except ValidationError:
        return None


def evidence_missing(verdict: RefereeVerdict, citation: str, short_proof: str) -> str | None:
    """Return why a reject lacks required backing evidence, or None if complete."""
    if verdict == "known_textbook" and not citation.strip():
        return "known_textbook reject gave no citation"
    if verdict == "paper_trivial" and not short_proof.strip():
        return "paper_trivial reject gave no short_proof"
    return None


def _evidence_missing(draft: RefereeDraft) -> str | None:
    return evidence_missing(draft.verdict, draft.citation, draft.short_proof)


def _retry_json_prompt(base_prompt: str, issue: str) -> str:
    return (
        f"{base_prompt}\n\n"
        f"Your previous reply could not be accepted ({issue}). "
        "Reply with one valid JSON object matching the schema and nothing else."
    )


def _ask_referee(
    family: Family,
    record: Record,
    *,
    ledger: Ledger,
    budget: Budget,
    backends: Mapping[Family, Backend] | None,
) -> tuple[RefereeDraft | None, str]:
    prompt = referee_prompt(record)
    reply = call(
        family,
        Role.referee,
        prompt,
        record_id=record.id,
        pair=record.pair,
        ledger=ledger,
        budget=budget,
        backends=backends,
    )
    draft = parse_referee_draft(reply.text)
    if draft is None:
        issue = "it was not valid JSON of the required schema"
    else:
        missing = _evidence_missing(draft)
        if missing is None:
            return draft, ""
        issue = missing
    retry = call(
        family,
        Role.referee,
        _retry_json_prompt(prompt, issue),
        record_id=record.id,
        pair=record.pair,
        ledger=ledger,
        budget=budget,
        backends=backends,
    )
    draft2 = parse_referee_draft(retry.text)
    if draft2 is None:
        return None, "The referee reply could not be read; passed to encoding."
    issue2 = _evidence_missing(draft2)
    if issue2 is not None:
        return None, f"The referee reject lacked required evidence ({issue2}); passed to encoding."
    return draft2, ""


def _ask_verifier(
    family: Family,
    record: Record,
    draft: RefereeDraft,
    *,
    ledger: Ledger,
    budget: Budget,
    backends: Mapping[Family, Backend] | None,
) -> VerifyResult | None:
    prompt = verify_reject_prompt(record, draft)
    reply = call(
        family,
        Role.referee_verify,
        prompt,
        record_id=record.id,
        pair=record.pair,
        ledger=ledger,
        budget=budget,
        backends=backends,
    )
    result = parse_verify_result(reply.text)
    if result is not None:
        return result
    retry = call(
        family,
        Role.referee_verify,
        _retry_json_prompt(prompt, "it was not valid JSON of the required schema"),
        record_id=record.id,
        pair=record.pair,
        ledger=ledger,
        budget=budget,
        backends=backends,
    )
    return parse_verify_result(retry.text)


def referee_check(
    record: Record,
    *,
    ledger: Ledger,
    budget: Budget,
    backends: Mapping[Family, Backend] | None = None,
) -> RefereeOutput:
    """Run the two-step cross-family hostile referee check on `record` without writing."""
    families = ledger.manifest.families
    referee_family = pick_checker(record.provenance.family, families, short=True)
    draft, fail_note = _ask_referee(
        referee_family, record, ledger=ledger, budget=budget, backends=backends
    )
    if draft is None:
        return RefereeOutput(
            verdict="pass",
            initial_verdict="pass",
            rejected=False,
            referee_family=referee_family,
            verifier_family=None,
            verified=None,
            canonical_terms=[],
            canonical_statement="",
            citation="",
            short_proof="",
            rationale="",
            novelty_delta=NoveltyDelta(closest_known="", claimed_delta=""),
            judged=False,
            notes=fail_note,
        )

    if draft.verdict == "pass":
        return RefereeOutput(
            verdict="pass",
            initial_verdict="pass",
            rejected=False,
            referee_family=referee_family,
            verifier_family=None,
            verified=None,
            canonical_terms=draft.canonical_terms,
            canonical_statement=draft.canonical_statement,
            citation=draft.citation,
            short_proof=draft.short_proof,
            rationale=draft.rationale,
            novelty_delta=draft.novelty_delta,
            judged=True,
            notes="Referee passed conjecture to encoding.",
        )

    try:
        verifier_family = pick_checker(referee_family, families)
    except NoChecker as exc:
        return RefereeOutput(
            verdict="pass",
            initial_verdict=draft.verdict,
            rejected=False,
            referee_family=referee_family,
            verifier_family=None,
            verified=False,
            verify_reason=f"no second checker family available: {exc}",
            canonical_terms=draft.canonical_terms,
            canonical_statement=draft.canonical_statement,
            citation=draft.citation,
            short_proof=draft.short_proof,
            rationale=draft.rationale,
            novelty_delta=draft.novelty_delta,
            judged=True,
            notes=(
                f"Referee proposed {draft.verdict}, but no second family could verify it; "
                "passed to encoding."
            ),
        )

    verification = _ask_verifier(
        verifier_family, record, draft, ledger=ledger, budget=budget, backends=backends
    )
    if verification is None:
        return RefereeOutput(
            verdict="pass",
            initial_verdict=draft.verdict,
            rejected=False,
            referee_family=referee_family,
            verifier_family=verifier_family,
            verified=False,
            verify_reason="the verifier reply could not be read",
            canonical_terms=draft.canonical_terms,
            canonical_statement=draft.canonical_statement,
            citation=draft.citation,
            short_proof=draft.short_proof,
            rationale=draft.rationale,
            novelty_delta=draft.novelty_delta,
            judged=True,
            notes=(
                f"Referee proposed {draft.verdict}, but {verifier_family.value}'s verification "
                "could not be read; passed to encoding."
            ),
        )

    if verification.decision == "overturn":
        return RefereeOutput(
            verdict="pass",
            initial_verdict=draft.verdict,
            rejected=False,
            referee_family=referee_family,
            verifier_family=verifier_family,
            verified=False,
            verify_reason=verification.reason,
            canonical_terms=draft.canonical_terms,
            canonical_statement=draft.canonical_statement,
            citation=draft.citation,
            short_proof=draft.short_proof,
            rationale=draft.rationale,
            novelty_delta=draft.novelty_delta,
            judged=True,
            notes=(
                f"Referee ({referee_family.value}) proposed {draft.verdict}, overturned by "
                f"{verifier_family.value}: {verification.reason}"
            ),
        )

    return RefereeOutput(
        verdict=draft.verdict,
        initial_verdict=draft.verdict,
        rejected=True,
        referee_family=referee_family,
        verifier_family=verifier_family,
        verified=True,
        verify_reason=verification.reason,
        canonical_terms=draft.canonical_terms,
        canonical_statement=draft.canonical_statement,
        citation=draft.citation,
        short_proof=draft.short_proof,
        rationale=draft.rationale,
        novelty_delta=draft.novelty_delta,
        judged=True,
        notes=(
            f"Rejected ({draft.verdict}) by {referee_family.value}, upheld by "
            f"{verifier_family.value}: {verification.reason}"
        ),
    )


def status_for(verdict: RefereeVerdict) -> Status | None:
    """Map a referee verdict to the new record status, or None to keep `proposed`."""
    if verdict in _FOLKLORE_VERDICTS:
        return Status.folklore
    if verdict == "untestable_limit":
        return Status.untestable
    return None


def write_referee_stage(store: RecordStore, record: Record, output: RefereeOutput) -> None:
    """Write `runs/<run_id>/referee/<id>.json` and record `Stage.referee`."""
    directory = store.root / "runs" / record.run_id / "referee"
    directory.mkdir(parents=True, exist_ok=True)
    name = f"{record.id}.json"
    (directory / name).write_text(output.model_dump_json(indent=2), encoding="utf-8")

    data = cast(dict[str, JsonValue], output.model_dump(mode="json"))
    store.write_stage(
        record.id,
        Stage.referee,
        StageOutput(
            written_at=datetime.now(UTC),
            data=data,
            evidence=[f"referee/{name}"],
            notes=output.notes,
        ),
        status=status_for(output.verdict),
    )


def run_referee_stage(
    record_id: str,
    *,
    ledger: Ledger,
    budget: Budget,
    backends: Mapping[Family, Backend] | None = None,
) -> RefereeOutput:
    """Run `referee_check` on a `proposed` record and write `Stage.referee`."""
    store = ledger.store
    record = store.load(record_id)
    if record.status is not Status.proposed:
        raise ValueError(f"{record_id} is {record.status}; only a proposed record is refereed")
    if Stage.referee in record.stages:
        raise ValueError(f"{record_id} already has a referee stage")

    output = referee_check(record, ledger=ledger, budget=budget, backends=backends)
    write_referee_stage(store, record, output)
    return output
