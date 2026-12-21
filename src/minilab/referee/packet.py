"""Interactive cross-family referee packet export and verdict import.

Allows generating conjectures (inside a `minilab` run or from a standalone
conjectures JSON file), exporting a self-contained packet + paste-ready prompt
for an interactive cross-family referee session (Fable/Claude, Astra/Codex, or
Gemini in Antigravity), and importing the JSON verdicts back into `Stage.referee`
or a standalone summary without invoking headless Codex/Antigravity CLI calls.
"""

from collections.abc import Mapping
from typing import Literal, cast

from pydantic import BaseModel, ConfigDict, Field, JsonValue, TypeAdapter, ValidationError

from minilab.records import Family, Record, RecordStore, Stage, Status, run_of
from minilab.referee.gate import (
    NoveltyDelta,
    RefereeOutput,
    RefereeVerdict,
    VerifyDecision,
    evidence_missing,
    status_for,
    write_referee_stage,
)
from minilab.run import load_manifest
from minilab.scheduler import canonical_pair


class SameFamilyReferee(ValueError):
    """A referee or verifier belongs to the same family as the author or referee."""


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class PacketItem(_Model):
    """One conjecture formatted for interactive cross-family refereeing."""

    id: str = Field(min_length=1)
    pair: tuple[str, str] | None = None
    statement: str = Field(min_length=1)
    objects: list[str]
    assumptions: list[str]
    domain_of_validity: str = Field(min_length=1)
    instance_family: str | None = None
    closest_known: str | None = None
    obstruction: str | None = None
    author_family: Family | None = None
    author_model: str | None = None


class RefereePacket(_Model):
    """Self-contained batch exported for interactive cross-family refereeing."""

    schema_version: Literal[1] = 1
    source: Literal["run", "standalone"]
    run_id: str | None = None
    blind: bool = False
    items: list[PacketItem]


class ImportedVerdict(_Model):
    """One verdict returned by an interactive cross-family referee session."""

    model_config = ConfigDict(extra="ignore", frozen=True)

    id: str = Field(min_length=1)
    canonical_terms: list[str] = Field(default_factory=lambda: [])
    canonical_statement: str = ""
    verdict: RefereeVerdict
    rationale: str = ""
    citation: str = ""
    short_proof: str = ""
    novelty_delta: NoveltyDelta
    referee_family: Family
    referee_model: str = ""
    verifier_family: Family | None = None
    verify_decision: VerifyDecision | None = None
    verify_reason: str = ""


def _generator_hint(record: Record, key: str) -> str | None:
    gen = record.stages.get(Stage.generator)
    if gen is None:
        return None
    val = gen.data.get(key)
    if isinstance(val, str) and val.strip():
        return val.strip()
    return None


def _pending_referee_records(store: RecordStore, run_id: str) -> list[Record]:
    return [
        r
        for r in sorted(store.list(run_id), key=lambda rec: rec.id)
        if r.status is Status.proposed
        and Stage.referee not in r.stages
        and Stage.encoding not in r.stages
    ]


class _StandaloneConjecture(BaseModel):
    """Minimal schema for standalone conjecture export (allows uncleaned items to be triaged)."""

    model_config = ConfigDict(extra="ignore", frozen=True, str_strip_whitespace=True)

    statement: str = Field(min_length=1)
    objects: list[str]
    assumptions: list[str]
    domain_of_validity: str = Field(min_length=1)
    instance_family: str | None = None
    closest_known: str | None = None
    obstruction: str | None = None


def export_run_packet(
    store: RecordStore, run_id: str, *, blind: bool = False
) -> RefereePacket:
    """Export all `proposed` records in `run_id` awaiting `Stage.referee`."""
    load_manifest(store.root, run_id)
    items: list[PacketItem] = []
    for record in _pending_referee_records(store, run_id):
        items.append(
            PacketItem(
                id=record.id,
                pair=record.pair,
                statement=record.statement,
                objects=list(record.objects),
                assumptions=list(record.assumptions),
                domain_of_validity=record.domain_of_validity,
                instance_family=record.instance_family,
                closest_known=_generator_hint(record, "closest_known"),
                obstruction=_generator_hint(record, "obstruction"),
                author_family=None if blind else record.provenance.family,
                author_model=None if blind else record.provenance.model,
            )
        )
    return RefereePacket(source="run", run_id=run_id, blind=blind, items=items)


_JSON_LIST: TypeAdapter[list[JsonValue]] = TypeAdapter(list[JsonValue])
_JSON_DICT: TypeAdapter[dict[str, JsonValue]] = TypeAdapter(dict[str, JsonValue])
_PAIR_ADAPTER: TypeAdapter[tuple[str, str]] = TypeAdapter(tuple[str, str])


def _as_dict_list(value: object, *, missing_msg: str) -> list[dict[str, JsonValue]]:
    try:
        raw_list = _JSON_LIST.validate_python(value)
    except ValidationError as exc:
        raise ValueError(missing_msg) from exc
    if not raw_list:
        raise ValueError(missing_msg)
    out: list[dict[str, JsonValue]] = []
    for idx, entry in enumerate(raw_list):
        try:
            out.append(_JSON_DICT.validate_python(entry))
        except ValidationError as exc:
            raise ValueError(f"item {idx} is not a JSON object") from exc
    return out


def _raw_items(raw: object) -> list[dict[str, JsonValue]]:
    try:
        obj = _JSON_DICT.validate_python(raw)
    except ValidationError:
        return _as_dict_list(raw, missing_msg="no conjectures found to export")
    if "conjectures" in obj:
        return _as_dict_list(obj["conjectures"], missing_msg="no conjectures found to export")
    if "items" in obj:
        return _as_dict_list(obj["items"], missing_msg="no conjectures found to export")
    if "statement" in obj:
        return [obj]
    raise ValueError("expected a list or object with 'conjectures' / 'items'")


def _optional_pair(value: object) -> tuple[str, str] | None:
    if value is None:
        return None
    try:
        pair = _PAIR_ADAPTER.validate_python(value)
    except ValidationError as exc:
        raise ValueError(f"invalid pair {value!r}") from exc
    return canonical_pair(pair)


def export_standalone_packet(
    raw: object,
    *,
    author_family: Family | None = None,
    author_model: str | None = None,
    blind: bool = False,
) -> RefereePacket:
    """Export standalone conjectures JSON into a `RefereePacket`."""
    entries = _raw_items(raw)
    items: list[PacketItem] = []
    seen_ids: set[str] = set()
    for idx, entry in enumerate(entries, start=1):
        conjecture = _StandaloneConjecture.model_validate(entry)
        raw_id = entry.get("id")
        item_id = raw_id.strip() if isinstance(raw_id, str) and raw_id.strip() else f"C{idx:02d}"
        if item_id in seen_ids:
            raise ValueError(f"duplicate item id in standalone input: {item_id}")
        seen_ids.add(item_id)
        item_author_family = author_family
        if "author_family" in entry and entry["author_family"] is not None:
            item_author_family = Family(str(entry["author_family"]))
        item_author_model = author_model
        if isinstance(entry.get("author_model"), str):
            item_author_model = str(entry["author_model"])
        items.append(
            PacketItem(
                id=item_id,
                pair=_optional_pair(entry.get("pair")),
                statement=conjecture.statement,
                objects=list(conjecture.objects),
                assumptions=list(conjecture.assumptions),
                domain_of_validity=conjecture.domain_of_validity,
                instance_family=conjecture.instance_family,
                closest_known=conjecture.closest_known,
                obstruction=conjecture.obstruction,
                author_family=None if blind else item_author_family,
                author_model=None if blind else item_author_model,
            )
        )
    return RefereePacket(source="standalone", run_id=None, blind=blind, items=items)


def format_referee_prompt(packet: RefereePacket) -> str:
    """Render a paste-ready prompt for an interactive cross-family referee session."""
    blocks: list[str] = []
    for item in packet.items:
        assumptions = "\n".join(f"  - {a}" for a in item.assumptions) or "  (none)"
        objects = ", ".join(item.objects) or "(none)"
        lines = [f"### Item {item.id}"]
        if item.pair is not None:
            lines.append(f"Domain pair: {item.pair[0]} x {item.pair[1]}")
        if item.author_family is not None:
            model_note = f" ({item.author_model})" if item.author_model else ""
            lines.append(
                f"Author family: {item.author_family.value}{model_note} "
                "(do NOT referee if you are in this family)"
            )
        lines.extend(
            [
                f"Statement: {item.statement}",
                f"Objects: {objects}",
                f"Assumptions:\n{assumptions}",
                f"Domain of validity: {item.domain_of_validity}",
                f"Instance family: {item.instance_family or '(none)'}",
            ]
        )
        if item.closest_known:
            lines.append(f"Claimed closest known: {item.closest_known}")
        if item.obstruction:
            lines.append(f"Claimed obstruction: {item.obstruction}")
        blocks.append("\n".join(lines))

    joined_items = "\n\n".join(blocks) if blocks else "(no items)"
    return f"""Act as a strict mathematical referee (Annals / COLT / JMLR) screening these
conjectures before encoding, numerical falsification, and Lean formalisation.

For each item, first strip any custom or coined notation into standard canonical
textbook terminology. Then choose ONE verdict:

- "known_textbook": The EXACT claim (including its claimed constant, sharpness,
  extremal case, and regime, not merely a strictly weaker cousin) is already a
  known classical or textbook theorem. You MUST give "citation".
- "paper_trivial": The EXACT claim follows in at most 5 lines on paper from named
  classical theorems, standard identities, or elementary calculus (including when
  the statement already gives its own short proof sketch). You MUST give step-by-step
  reasoning in "short_proof" and name any theorems used in "citation".
- "untestable_limit": A pure asymptotic or limit claim with no finite-instance
  inequality or identity that a numerical falsifier can test (or non-self-contained
  reference to another conjecture).
- "pass": None of the above. Do NOT reject when a known theorem gives only a
  strictly looser constant, and do NOT reject simply because a claim might be false;
  false conjectures belong to the certified falsifier.

Items to referee:

{joined_items}

Reply with ONE JSON object matching this exact schema and nothing else:
{{
  "verdicts": [
    {{
      "id": "<item id exactly as above>",
      "canonical_terms": ["3 to 6 standard textbook terms or phrases"],
      "canonical_statement": "1 to 2 sentences in standard mathematical terminology",
      "verdict": "pass" | "known_textbook" | "paper_trivial" | "untestable_limit",
      "rationale": "brief explanation of your verdict",
      "citation": "named theorem(s), book, or paper if rejecting, else empty string",
      "short_proof": "<= 5 line proof sketch if paper_trivial, else empty string",
      "novelty_delta": {{
        "closest_known": "closest classical or published result",
        "claimed_delta": "what this conjecture claims beyond it (or none)"
      }},
      "referee_family": "claude" | "codex" | "gemini",
      "referee_model": "model name used for refereeing"
    }}
  ]
}}"""


def _parse_verdicts(payload: object) -> list[ImportedVerdict]:
    try:
        obj = _JSON_DICT.validate_python(payload)
    except ValidationError:
        raw_dicts = _as_dict_list(payload, missing_msg="no verdicts supplied")
    else:
        if "verdicts" in obj:
            raw_dicts = _as_dict_list(obj["verdicts"], missing_msg="no verdicts supplied")
        elif "id" in obj and "verdict" in obj:
            raw_dicts = [obj]
        else:
            raise ValueError("expected a list or object with 'verdicts'")

    verdicts: list[ImportedVerdict] = []
    seen: set[str] = set()
    for raw in raw_dicts:
        parsed = ImportedVerdict.model_validate(raw)
        if parsed.id in seen:
            raise ValueError(f"duplicate verdict for id {parsed.id}")
        seen.add(parsed.id)
        verdicts.append(parsed)
    return verdicts


def _build_output(
    verdict_in: ImportedVerdict, *, author_family: Family | None
) -> RefereeOutput:
    if author_family is not None and verdict_in.referee_family is author_family:
        raise SameFamilyReferee(
            f"{verdict_in.id}: referee family {verdict_in.referee_family.value} "
            f"matches author family {author_family.value}"
        )
    if verdict_in.verify_decision is not None:
        if verdict_in.verifier_family is None:
            raise ValueError(f"{verdict_in.id}: verify_decision requires verifier_family")
        if verdict_in.verdict == "pass":
            raise ValueError(f"{verdict_in.id}: only a rejection can have verify_decision")
    elif verdict_in.verifier_family is not None:
        raise ValueError(f"{verdict_in.id}: verifier_family requires verify_decision")

    if (
        verdict_in.verifier_family is not None
        and verdict_in.verifier_family is verdict_in.referee_family
    ):
        raise SameFamilyReferee(
            f"{verdict_in.id}: verifier family {verdict_in.verifier_family.value} "
            "matches referee family"
        )

    missing = evidence_missing(verdict_in.verdict, verdict_in.citation, verdict_in.short_proof)
    if missing is not None:
        raise ValueError(f"{verdict_in.id}: {missing}")

    initial = verdict_in.verdict
    final_verdict = initial
    verified: bool | None = None
    rejected = initial != "pass"

    if verdict_in.verify_decision == "overturn":
        final_verdict = "pass"
        rejected = False
        verified = False
    elif verdict_in.verify_decision == "uphold":
        verified = True

    ref_label = verdict_in.referee_family.value
    if verdict_in.referee_model:
        ref_label = f"{ref_label} ({verdict_in.referee_model})"

    if final_verdict == "pass" and initial == "pass":
        notes = f"Interactive referee ({ref_label}) passed conjecture to encoding."
    elif verdict_in.verify_decision == "overturn":
        notes = (
            f"Interactive referee ({ref_label}) proposed {initial}, "
            f"overturned: {verdict_in.verify_reason}"
        )
    elif verdict_in.verify_decision == "uphold":
        notes = (
            f"Interactive referee ({ref_label}) rejected ({final_verdict}), "
            f"upheld: {verdict_in.verify_reason}"
        )
    else:
        notes = f"Interactive referee ({ref_label}) rejected ({final_verdict})."

    return RefereeOutput(
        verdict=final_verdict,
        initial_verdict=initial,
        rejected=rejected,
        referee_family=verdict_in.referee_family,
        verifier_family=verdict_in.verifier_family,
        verified=verified,
        verify_reason=verdict_in.verify_reason,
        canonical_terms=list(verdict_in.canonical_terms),
        canonical_statement=verdict_in.canonical_statement,
        citation=verdict_in.citation,
        short_proof=verdict_in.short_proof,
        rationale=verdict_in.rationale,
        novelty_delta=verdict_in.novelty_delta,
        judged=True,
        notes=notes,
    )


def import_run_verdicts(
    store: RecordStore, run_id: str, payload: object
) -> dict[str, RefereeOutput]:
    """Validate and apply interactive referee verdicts to pending records in `run_id`."""
    load_manifest(store.root, run_id)
    verdicts = _parse_verdicts(payload)
    pending = {r.id: r for r in _pending_referee_records(store, run_id)}
    prepared: list[tuple[Record, RefereeOutput]] = []
    for verdict_in in verdicts:
        if "." not in verdict_in.id or run_of(verdict_in.id) != run_id:
            raise ValueError(f"{verdict_in.id} does not belong to run {run_id}")
        record = pending.get(verdict_in.id)
        if record is None:
            try:
                loaded = store.load(verdict_in.id)
            except KeyError as exc:
                raise ValueError(f"unknown record id {verdict_in.id!r} in run {run_id}") from exc
            raise ValueError(
                f"{loaded.id} cannot accept Stage.referee "
                f"(status={loaded.status.value}, stages={sorted(s.value for s in loaded.stages)})"
            )
        output = _build_output(verdict_in, author_family=record.provenance.family)
        prepared.append((record, output))

    written: dict[str, RefereeOutput] = {}
    for record, output in prepared:
        write_referee_stage(store, record, output)
        written[record.id] = output
    return written


def import_standalone_verdicts(
    packet: RefereePacket, payload: object
) -> dict[str, RefereeOutput]:
    """Validate and map interactive referee verdicts against a standalone `RefereePacket`."""
    verdicts = _parse_verdicts(payload)
    by_id = {item.id: item for item in packet.items}
    results: dict[str, RefereeOutput] = {}
    for verdict_in in verdicts:
        item = by_id.get(verdict_in.id)
        if item is None:
            raise ValueError(f"verdict id {verdict_in.id!r} not found in packet")
        results[item.id] = _build_output(verdict_in, author_family=item.author_family)
    return results


def summarize_standalone_verdicts(
    packet: RefereePacket, results: Mapping[str, RefereeOutput]
) -> dict[str, JsonValue]:
    """Build a JSON-serialisable summary of standalone referee outcomes."""
    counts = {"pass": 0, "folklore": 0, "untestable": 0}
    passed: list[JsonValue] = []
    outcomes: dict[str, JsonValue] = {}
    for item in packet.items:
        out = results.get(item.id)
        if out is None:
            continue
        mapped = status_for(out.verdict)
        if mapped is Status.folklore:
            counts["folklore"] += 1
        elif mapped is Status.untestable:
            counts["untestable"] += 1
        else:
            counts["pass"] += 1
            passed.append(
                {
                    "id": item.id,
                    "statement": item.statement,
                    "canonical_statement": out.canonical_statement,
                    "canonical_terms": cast(JsonValue, list(out.canonical_terms)),
                    "novelty_delta": cast(JsonValue, out.novelty_delta.model_dump(mode="json")),
                    "objects": cast(JsonValue, list(item.objects)),
                    "assumptions": cast(JsonValue, list(item.assumptions)),
                    "domain_of_validity": item.domain_of_validity,
                    "instance_family": item.instance_family,
                }
            )
        outcomes[item.id] = cast(JsonValue, out.model_dump(mode="json"))
    return {
        "counts": cast(JsonValue, counts),
        "passed": cast(JsonValue, passed),
        "results": cast(JsonValue, outcomes),
    }
