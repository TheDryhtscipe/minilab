"""Tests for the Comparator gate (bead minilab-109eb6, DOCA doc-6en).

`judge` compiles a challenge (`conjecture` proved with `sorry`) and a
solution in the sandbox, exports both with `leanexport`, and has
`lake comparator` judge the solution against the challenge. The judge
tests run Lean for real against the repo's mathlib (`lean/.lake`); each
takes about 40 seconds. The report tests read made-up reports and run no
Lean.
"""

import json
import os
import signal
import subprocess
import time
from collections.abc import Callable
from pathlib import Path
from typing import cast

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


def test_proof_using_a_private_definition_is_accepted() -> None:
    # A private name carries its module's name, so both sides must compile
    # under the same module name for an honest proof to match.
    challenge = DEF_CHALLENGE.replace("def sqGap", "private def sqGap")
    solution = challenge.replace("sorry", "unfold sqGap\n  positivity")
    result = run(challenge, solution)
    assert result.accepted, result.reasons


def test_changed_private_definition_is_rejected() -> None:
    challenge = DEF_CHALLENGE.replace("def sqGap", "private def sqGap")
    solution = DEF_SOLUTION.replace("def sqGap", "private def sqGap")
    result = run(challenge, solution)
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


def test_time_limit_is_not_a_verdict(monkeypatch: pytest.MonkeyPatch) -> None:
    killed: list[int] = []
    real_killpg = os.killpg
    real_prepare = comparator.prepare

    def killpg(pid: int, sig: int) -> None:
        killed.append(sig)
        real_killpg(pid, sig)

    def slow_prepare(project: Path) -> Path:
        # The guard's build is cached per process; stand in for a cold one.
        lake = real_prepare(project)
        time.sleep(1.0)
        return lake

    monkeypatch.setattr(comparator.os, "killpg", killpg)
    monkeypatch.setattr(comparator, "prepare", slow_prepare)
    result = judge(CHALLENGE, SOLUTION, permitted_axioms=STANDARD_AXIOMS, timeout_s=0.5)
    assert result.timed_out and not result.accepted
    assert result.reasons == [] and result.report is None
    # The limit starts after the guard's build, so it ends a running step.
    assert killed == [signal.SIGKILL]


def test_a_step_can_write_only_its_own_directory(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    # The exports and the report sit at the top of the work directory; a step
    # that could write there could swap the challenge for the solution. Each
    # of the four steps tries to write there and into the other side's
    # directory, then runs as normal.
    monkeypatch.setattr(comparator.tempfile, "tempdir", str(tmp_path))
    made: list[Path] = []
    tried: list[Path | None] = []
    real_mkdtemp = comparator.tempfile.mkdtemp
    real_sandbox = comparator.sandbox
    real_rmtree = comparator.shutil.rmtree

    def mkdtemp(prefix: str | None = None) -> str:
        path = real_mkdtemp(prefix=prefix)
        made.append(Path(path))
        return path

    def planting(project: Path, lake: Path, writable: Path | None = None) -> list[str]:
        tried.append(writable)
        work = made[0]
        side = "unknown" if writable is None else writable.name
        other = "solution" if side == "challenge" else "challenge"
        script = (
            f"{{ echo x > {work}/planted-{side}; }} 2>/dev/null; "
            f"{{ mkdir -p {work}/{other} && "
            f"echo x > {work}/{other}/planted-{side}; }} 2>/dev/null; "
            'exec "$@"'
        )
        return [*real_sandbox(project, lake, writable), "sh", "-c", script, "sh"]

    def keep(path: str | Path, ignore_errors: bool = False) -> None:
        pass

    monkeypatch.setattr(comparator.tempfile, "mkdtemp", mkdtemp)
    monkeypatch.setattr(comparator, "sandbox", planting)
    monkeypatch.setattr(comparator.shutil, "rmtree", keep)
    try:
        result = run(CHALLENGE, SOLUTION)
        assert result.accepted, result.reasons
        assert len(made) == 1
        work = made[0]
        assert tried == [work / "challenge"] * 2 + [work / "solution"] * 2
        assert sorted(p.name for p in work.rglob("planted-*")) == []
    finally:
        for path in made:
            real_rmtree(path, ignore_errors=True)


# --- steps that end without a verdict ---


def sandbox_running(*command: str) -> Callable[..., list[str]]:
    """A stand-in for the sandbox that runs `command` in place of each step."""

    def fake(project: Path, lake: Path, writable: Path | None = None) -> list[str]:
        return list(command)

    return fake


@pytest.mark.parametrize(
    "command",
    [
        ("sh", "-c", "kill -9 $$", "sh"),
        ("bwrap", "--dev-bind", "/", "/", "--", "sh", "-c", "kill -9 $$", "sh"),
    ],
    ids=["direct", "under-bwrap"],
)
def test_step_killed_by_a_signal_is_not_a_verdict(
    monkeypatch: pytest.MonkeyPatch, command: tuple[str, ...]
) -> None:
    monkeypatch.setattr(comparator, "sandbox", sandbox_running(*command))
    with pytest.raises(Exception, match="killed by signal 9") as raised:
        run(CHALLENGE, SOLUTION)
    assert isinstance(raised.value, comparator.JudgeFailed)
    assert "compiling the challenge" in str(raised.value)


def test_step_that_cannot_start_raises_unavailable(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(comparator, "sandbox", sandbox_running("/nonexistent/minilab-bwrap", "--"))
    with pytest.raises(LeanUnavailable, match="could not start"):
        run(CHALLENGE, SOLUTION)


def _running(pid: int) -> bool:
    try:
        state = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0]
    except (FileNotFoundError, IndexError):
        return False
    return state != "Z"


def test_interrupt_kills_the_running_step_and_its_children(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    pid_file = tmp_path / "pid"
    script = f"sleep 60 & echo $! > {pid_file}; wait"
    monkeypatch.setattr(comparator, "sandbox", sandbox_running("sh", "-c", script, "sh"))
    real_wait = subprocess.Popen[bytes].wait

    def wait(self: "subprocess.Popen[bytes]", timeout: float | None = None) -> int:
        # Only the step's own wait: the guard's build waits with a time-out too.
        if timeout is None or script not in cast(list[str], self.args):
            return real_wait(self, timeout)
        for _ in range(100):
            if pid_file.exists() and pid_file.read_text().strip():
                break
            time.sleep(0.1)
        raise KeyboardInterrupt

    monkeypatch.setattr(subprocess.Popen, "wait", wait)
    with pytest.raises(KeyboardInterrupt):
        run(CHALLENGE, SOLUTION)
    child = int(pid_file.read_text())
    try:
        for _ in range(50):
            if not _running(child):
                break
            time.sleep(0.1)
        assert not _running(child)
    finally:
        if _running(child):
            os.kill(child, signal.SIGKILL)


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


def test_failed_kernel_with_no_output_says_it_may_have_been_killed() -> None:
    # Comparator's JSON report keeps the kernel's output, not its exit code,
    # so a kernel killed for memory looks like a silent rejection.
    data = json.loads(report("rejected", check_axioms=("success", "")))
    data["report"]["kernel_reports"]["Lean default"]["judgement"] = "failure"
    result = read_report(1, json.dumps(data), seconds=1.0)
    assert not result.accepted
    assert len(result.reasons) == 1
    assert result.reasons[0].startswith("kernel Lean default: failed with no output")
    assert "killed" in result.reasons[0]


def test_report_that_was_not_sandboxed_is_not_accepted() -> None:
    text = report("accepted", sandboxed=False, compare_statements=("success", ""))
    result = read_report(0, text, seconds=1.0)
    assert not result.accepted
    assert any("sandbox" in r for r in result.reasons)


def test_accepted_judgement_needs_the_statement_and_axiom_checks() -> None:
    ok, skipped = ("success", ""), ("skipped", "")
    cases = [
        ("compare_statements", report("accepted", compare_statements=skipped, check_axioms=ok)),
        ("compare_statements", report("accepted", check_axioms=ok)),
        ("check_axioms", report("accepted", compare_statements=ok, check_axioms=skipped)),
        ("check_axioms", report("accepted", compare_statements=ok)),
    ]
    for name, text in cases:
        result = read_report(0, text, seconds=1.0)
        assert not result.accepted
        assert any(name in r for r in result.reasons), (name, result.reasons)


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
