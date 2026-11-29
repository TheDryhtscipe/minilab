"""Gemini is retired (bead minilab-fb5ed0): no code path may start agy.

Running agy headless from another harness gets accounts banned, so the
adapter refuses every Gemini call before a backend is built or run, new runs
may not list Gemini, and Claude is the only generator. `Family.gemini` stays
so that saved manifests and records still load.
"""

from __future__ import annotations

from collections.abc import Mapping
from datetime import UTC, datetime
from pathlib import Path

import pytest
import typer

import minilab.models.backends as backends_module
from minilab.cli import DEFAULT_FAMILIES, _families  # pyright: ignore[reportPrivateUsage]
from minilab.generate.core import GENERATOR_FAMILIES
from minilab.ledger import Ledger
from minilab.models.adapter import (
    Budget,
    FamilyRetired,
    ModelReply,
    Role,
    backends_for,
    call,
)
from minilab.pipeline import DriverSettings, start_run
from minilab.prove.loop import prover_family
from minilab.records import RETIRED_FAMILIES, Family, RecordStore
from minilab.run import DEFAULT_MODELS, FamilyModel, MemoryPolicy, RunManifest, save_manifest
from minilab.screen.triviality import frontier_prover

PAIR = ("information-theory", "optimisation")
RUN = "run-retired"


class CountingBackend:
    """A backend that counts its calls; a retired family's must stay at zero."""

    def __init__(self, family: Family, model: str) -> None:
        self.family = family
        self.model = model
        self.calls = 0

    def run(
        self, prompt: str, *, cwd: Path, env: Mapping[str, str], timeout_s: float
    ) -> ModelReply:
        self.calls += 1
        return ModelReply(text="x", tokens_in=1, tokens_out=1, estimated=False, model=self.model)


def _old_manifest(families: tuple[Family, ...]) -> RunManifest:
    """A manifest as a run from before the retirement saved it, Gemini included."""
    return RunManifest(
        run_id=RUN,
        mode="structured",
        pairs=(PAIR,),
        memory_policy=MemoryPolicy.blind,
        memory_before=None,
        literature_before=None,
        budget_tokens_per_pair=1_000,
        families=families,
        models=tuple(
            FamilyModel(family=f, model="gemini-old" if f is Family.gemini else DEFAULT_MODELS[f])
            for f in families
        ),
        started=datetime(2026, 11, 25, 12, 0, tzinfo=UTC),
    )


def test_gemini_is_the_retired_family() -> None:
    assert RETIRED_FAMILIES == frozenset({Family.gemini})


@pytest.mark.parametrize("role", list(Role))
def test_every_gemini_call_is_refused_before_its_backend_runs(
    tmp_path: Path, role: Role
) -> None:
    store = RecordStore(tmp_path)
    save_manifest(store.root, _old_manifest((Family.claude, Family.gemini)))
    ledger = Ledger(store, RUN)
    backend = CountingBackend(Family.gemini, "gemini-old")
    with pytest.raises(FamilyRetired, match="retired"):
        call(Family.gemini, role, "prompt", record_id=None, pair=PAIR, ledger=ledger,
             budget=Budget(tokens_per_pair=1_000), backends={Family.gemini: backend})
    assert backend.calls == 0
    assert ledger.entries() == []


def test_no_gemini_backend_can_be_built() -> None:
    assert not hasattr(backends_module, "GeminiBackend")
    assert not hasattr(backends_module, "parse_agy")
    with pytest.raises(FamilyRetired):
        backends_for({Family.gemini: "gemini-old"})


def test_defaults_leave_gemini_out() -> None:
    assert Family.gemini not in DEFAULT_FAMILIES
    assert Family.gemini not in DEFAULT_MODELS
    with pytest.raises(typer.BadParameter, match="retired"):
        _families("claude,gemini")


def test_a_new_run_with_gemini_is_refused(tmp_path: Path) -> None:
    store = RecordStore(tmp_path)
    with pytest.raises(ValueError, match="retired"):
        start_run(store, _old_manifest((Family.claude, Family.gemini)),
                  DriverSettings(conjectures_per_family=1))
    assert list(tmp_path.rglob("*.json")) == []


def test_claude_is_the_only_generator() -> None:
    assert GENERATOR_FAMILIES == frozenset({Family.claude})


def test_proofs_are_tried_by_claude_then_codex() -> None:
    assert frontier_prover((Family.codex, Family.gemini, Family.claude)) is Family.claude
    assert frontier_prover((Family.gemini, Family.codex)) is Family.codex
    assert frontier_prover((Family.gemini, Family.local)) is None
    assert prover_family((Family.gemini, Family.codex)) is Family.codex
