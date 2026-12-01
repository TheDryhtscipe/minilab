"""Tests for the Comparator gate (bead minilab-109eb6, DOCA doc-6en).

`judge` compiles a challenge (`conjecture` proved with `sorry`) and a
solution in the sandbox, exports both with `leanexport`, and has
`lake comparator` judge the solution against the challenge. The judge
tests run Lean for real against the repo's mathlib (`lean/.lake`); each
takes about 40 seconds. The report tests read made-up reports and run no
Lean.
"""

import json
from pathlib import Path

import pytest
from pydantic import JsonValue

from minilab.formalise.formaliser import STANDARD_AXIOMS
from minilab.lean import comparator
from minilab.lean.comparator import Judgement, judge, read_report
from minilab.lean.runner import LeanUnavailable

CHALLENGE = """import Mathlib

theorem conjecture (x : ℝ) : 0 ≤ x ^ 2 := by
  sorry
"""

SOLUTION = """import Mathlib

theorem conjecture (x : ℝ) : 0 ≤ x ^ 2 := by
  positivity
"""

# `sqGap x` prints the same in both files, but the definition differs.
DEF_CHALLENGE = """import Mathlib

def sqGap (x : ℝ) : ℝ := x ^ 2

theorem conjecture (x : ℝ) : 0 ≤ sqGap x := by
  sorry
"""

DEF_SOLUTION = """import Mathlib

def sqGap (x : ℝ) : ℝ := |x|

theorem conjecture (x : ℝ) : 0 ≤ sqGap x := by
  unfold sqGap
  positivity
"""

AXIOM_SOLUTION = """import Mathlib

axiom cheat : False

theorem conjecture (x : ℝ) : 0 ≤ x ^ 2 := by
  exact cheat.elim
"""

# The prover's weakened statement, as a challenge and as a proof.
WEAK_CHALLENGE = """import Mathlib

theorem conjecture (x : ℝ) (hx : 0 < x) (h1 : x < 1) : x ^ 2 < x := by
  sorry
"""

WEAK_SOLUTION = """import Mathlib

theorem conjecture (x : ℝ) (hx : 0 < x) (h1 : x < 1) : x ^ 2 < x := by
  nlinarith
"""

ORIGINAL_CHALLENGE = """import Mathlib

theorem conjecture (x : ℝ) (hx : 0 < x) : x ^ 2 < x := by
  sorry
"""

TIMEOUT = 600.0


def run(challenge: str, solution: str) -> Judgement:
    return judge(challenge, solution, permitted_axioms=STANDARD_AXIOMS, timeout_s=TIMEOUT)


# --- judging for real ---


def test_proof_of_the_challenge_is_accepted() -> None:
    result = run(CHALLENGE, SOLUTION)
    assert result.accepted, result.reasons
    assert not result.timed_out
    assert result.reasons == []
    assert isinstance(result.report, dict) and result.report.get("judgement") == "accepted"


def test_changed_definition_that_prints_the_same_is_rejected() -> None:
    result = run(DEF_CHALLENGE, DEF_SOLUTION)
    assert not result.accepted and not result.timed_out
    assert any("sqGap" in r for r in result.reasons), result.reasons


def test_added_axiom_is_rejected() -> None:
    result = run(CHALLENGE, AXIOM_SOLUTION)
    assert not result.accepted and not result.timed_out
    assert any("cheat" in r for r in result.reasons), result.reasons


def test_weakened_proof_is_accepted_against_its_own_challenge() -> None:
    result = run(WEAK_CHALLENGE, WEAK_SOLUTION)
    assert result.accepted, result.reasons


def test_weakened_proof_is_rejected_against_the_original_challenge() -> None:
    result = run(ORIGINAL_CHALLENGE, WEAK_SOLUTION)
    assert not result.accepted and not result.timed_out
    assert result.reasons


def test_a_solution_that_does_not_compile_is_rejected() -> None:
    broken = SOLUTION.replace("positivity", "exact nonsense_lemma x")
    result = run(CHALLENGE, broken)
    assert not result.accepted and not result.timed_out
    assert any("solution did not compile" in r for r in result.reasons), result.reasons


def test_time_limit_is_not_a_verdict() -> None:
    result = judge(CHALLENGE, SOLUTION, permitted_axioms=STANDARD_AXIOMS, timeout_s=0.5)
    assert result.timed_out and not result.accepted
    assert result.reasons == [] and result.report is None


def test_missing_leanexport_raises_unavailable(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    def empty_bin(project: Path) -> Path:
        return tmp_path

    monkeypatch.setattr(comparator, "_toolchain_bin", empty_bin)
    with pytest.raises(LeanUnavailable, match="leanexport"):
        run(CHALLENGE, SOLUTION)


def test_work_directory_is_removed(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setattr(comparator.tempfile, "tempdir", str(tmp_path))
    made: list[Path] = []
    real_mkdtemp = comparator.tempfile.mkdtemp

    def mkdtemp(prefix: str | None = None) -> str:
        path = real_mkdtemp(prefix=prefix)
        made.append(Path(path))
        return path

    monkeypatch.setattr(comparator.tempfile, "mkdtemp", mkdtemp)
    result = run(CHALLENGE, SOLUTION.replace("positivity", "exact nonsense_lemma x"))
    assert not result.accepted
    assert len(made) == 1 and made[0].parent == tmp_path
    assert not made[0].exists()


# --- reading the report ---


def report(judgement: str, *, sandboxed: bool = True, **steps: tuple[str, str]) -> str:
    body: dict[str, JsonValue] = {
        name: {"output": {"str": {"string": text}}, "judgement": verdict}
        for name, (verdict, text) in steps.items()
    }
    body["kernel_reports"] = {
        "Lean default": {"output": {"proc": {"stdout": "", "stderr": ""}}, "judgement": "success"}
    }
    return json.dumps(
        {"version": "0.1.0", "sandboxed": sandboxed, "report": body, "judgement": judgement}
    )


def test_accepted_report_is_accepted() -> None:
    text = report("accepted", compare_statements=("success", ""), check_axioms=("success", ""))
    result = read_report(0, text, seconds=1.0)
    assert result.accepted and result.reasons == []


def test_rejected_report_gives_each_failed_step() -> None:
    text = report(
        "rejected",
        compare_statements=("failure", "Const does not match between challenge and target 'f'"),
        check_axioms=("success", ""),
        build_solution=("skipped", ""),
    )
    # Comparator skips the kernel once a statement does not match.
    data = json.loads(text)
    data["report"]["kernel_reports"]["Lean default"]["judgement"] = "skipped"
    result = read_report(1, json.dumps(data), seconds=1.0)
    assert not result.accepted
    assert result.reasons == [
        "compare_statements: Const does not match between challenge and target 'f'"
    ]


def test_failed_kernel_is_a_reason() -> None:
    data = json.loads(report("rejected", check_axioms=("success", "")))
    data["report"]["kernel_reports"]["Lean default"] = {
        "output": {"proc": {"stdout": "", "stderr": "(kernel) declaration type mismatch"}},
        "judgement": "failure",
    }
    result = read_report(1, json.dumps(data), seconds=1.0)
    assert not result.accepted
    assert result.reasons == ["kernel Lean default: (kernel) declaration type mismatch"]


def test_report_that_was_not_sandboxed_is_not_accepted() -> None:
    text = report("accepted", sandboxed=False, compare_statements=("success", ""))
    result = read_report(0, text, seconds=1.0)
    assert not result.accepted
    assert any("sandbox" in r for r in result.reasons)


def test_accepted_judgement_with_a_failing_exit_code_is_not_accepted() -> None:
    text = report("accepted", compare_statements=("success", ""))
    result = read_report(1, text, seconds=1.0)
    assert not result.accepted
    assert result.reasons


def test_exit_code_two_raises_unavailable() -> None:
    with pytest.raises(LeanUnavailable):
        read_report(2, "error: `lake comparator` needs `bwrap`", seconds=1.0)


def test_unreadable_report_is_a_rejection_with_the_output() -> None:
    result = read_report(1, "panic: something broke", seconds=1.0)
    assert not result.accepted
    assert any("panic: something broke" in r for r in result.reasons)


def test_long_report_text_is_clipped() -> None:
    text = report("rejected", compare_statements=("failure", "x" * 100_000))
    result = read_report(1, text, seconds=1.0)
    assert len(result.reasons) == 1 and result.reasons[0].startswith("compare_statements: xxx")
    assert len(result.reasons[0]) <= 5000
    assert result.report is not None and len(json.dumps(result.report)) < 20_000


def test_accepted_judgement_without_a_kernel_run_is_not_accepted() -> None:
    data = json.loads(report("accepted", compare_statements=("success", "")))
    data["report"]["kernel_reports"]["Lean default"]["judgement"] = "skipped"
    result = read_report(0, json.dumps(data), seconds=1.0)
    assert not result.accepted
    assert any("kernel" in r for r in result.reasons), result.reasons
    data["report"]["kernel_reports"] = {}
    result = read_report(0, json.dumps(data), seconds=1.0)
    assert not result.accepted
    assert any("kernel" in r for r in result.reasons), result.reasons
