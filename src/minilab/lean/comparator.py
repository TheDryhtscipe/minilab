"""The Comparator gate: Lean's `lake comparator` judges an accepted proof.

Bead minilab-109eb6; DOCA decision doc-6en.

`judge` takes a challenge, a Lean file that states `conjecture` and proves
it with `sorry`, and a solution, the file with the proof. It accepts the
solution only if `lake comparator` does: `conjecture`, and every constant
its statement uses, is the same kernel term in both files; the proof uses
no axiom outside `permitted_axioms`; and Lean's kernel accepts the proof
when it replays it. This catches what the prover's own checks cannot: they
compare the text Lean prints, and two different statements can print the
same.

In its normal mode Comparator builds both files itself from an empty
`.lake`, which would rebuild Mathlib for every check. So the gate builds the
exports itself and hands them over (`--challenge-from-export`,
`--solution-from-export`):

1. Each file, with `import Minilab.Guard` put first as the Lean runner does,
   is compiled to an `.olean` with `lake env lean -o`, as the module
   `Conjecture` (`MODULE`) in a directory of its own. Both use the one
   module name because a private name carries its module's name.
2. `leanexport` exports `conjecture` and the constants Lean's kernel treats
   as built in (`KERNEL_CONSTANTS`). Comparator compares the constants that
   both exports name, so an export without them fails with
   `Const not found in challenge`. The list depends on the toolchain: when
   the toolchain changes, check it against the output of `lake comparator`.
3. `lake comparator --json` judges the two exports in a directory that
   holds `comparator.json` and the project's `lean-toolchain`.

Steps 1 and 2 run under the Lean runner's bwrap sandbox: both load files
the model wrote. Each step can write only its own file's directory (and a
private /tmp that is thrown away). The export step finds its own `.olean`
before any other on `LEAN_PATH`. The challenge is exported
before the solution is compiled. The exports, `comparator.json`, and the
report sit at the top of the work directory, which no sandbox can write,
and each is created new by the gate. Step 3 runs outside our sandbox,
because bwrap cannot start inside bwrap here, and Comparator runs its own
bwrap sandbox for the kernel. A report that says it was not sandboxed is
never an acceptance.

A time-out is never a verdict (`timed_out`), and nor is a step killed by a
signal, such as running out of memory (`JudgeFailed`). A missing
`leanexport`, `lake`, or bwrap, or Comparator unable to start (exit code
2), raises `LeanUnavailable`. Anything else that keeps Comparator from
accepting is a rejection with reasons: a file that did not compile or
export, a failed step, or a report that could not be read. The work
directory, with its exports of 27 to 47 MB, is deleted when the gate ends.
"""

import json
import os
import shutil
import signal
import subprocess
import tempfile
import time
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import cast

from pydantic import BaseModel, ConfigDict, JsonValue

from minilab.lean.runner import (
    IMPORT_GUARD,
    MAX_TEXT,
    LeanUnavailable,
    elan_home,
    lean_env,
    lean_project,
    prepare,
    sandbox,
)

__all__ = [
    "DEFAULT_JUDGE_TIMEOUT_S",
    "KERNEL_CONSTANTS",
    "Judgement",
    "JudgeFailed",
    "judge",
    "read_report",
]

DEFAULT_JUDGE_TIMEOUT_S = 900.0
"""The longest the whole gate may take: two compiles, two exports, one judgement."""

THEOREM = "conjecture"

KERNEL_CONSTANTS: tuple[str, ...] = (
    "Quot",
    "Quot.mk",
    "Quot.lift",
    "Quot.ind",
    "propext",
    "Quot.sound",
    "Classical.choice",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.gcd",
    "Nat.div",
    "Nat.mod",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "String.ofList",
    "Char.ofNat",
    "List",
    "eagerReduce",
    "Nat",
    "String",
    "String.mk",
    "Char",
    "optParam",
    "autoParam",
    "semiOutParam",
    "outParam",
)
"""The constants Lean's kernel treats as built in, on Lean 4.37.0-rc1."""

MODULE = "Conjecture"
"""The module both files compile as. A private name carries its module's
name, so the challenge and the solution must share one."""

# Comparator's exit code when it could not start.
_CANNOT_START = 2

# The report steps an acceptance needs to have succeeded, besides the kernels.
_REQUIRED_STEPS = ("compare_statements", "check_axioms")

# Comparator's JSON report keeps a kernel's output but not its exit code.
_SILENT_KERNEL = (
    "failed with no output. Comparator's report does not give the exit code, so the "
    "kernel may have been killed (out of memory, say) rather than have rejected the proof"
)

# A process bwrap ran that a signal killed exits with this plus the signal.
_SIGNAL_BASE = 128


class JudgeFailed(Exception):
    """A signal killed a step of the gate (running out of memory, say).

    Not a verdict: nothing was judged, and the gate can run again.
    """


class Judgement(BaseModel):
    """What the gate found.

    - `accepted`: Comparator accepted the solution, in its sandbox.
    - `timed_out`: the gate hit its time limit. Nothing else counts.
    - `reasons`: why it was not accepted, one per failed step. Empty if it was.
    - `report`: Comparator's JSON report with long text clipped, or None if
      Comparator did not run or its report could not be read.
    - `seconds`: how long the gate took.
    """

    model_config = ConfigDict(frozen=True, extra="forbid")

    accepted: bool
    timed_out: bool
    reasons: list[str]
    report: JsonValue
    seconds: float


def _clip(text: str) -> str:
    return text if len(text) <= MAX_TEXT else text[: MAX_TEXT - 3] + "..."


def _clipped(value: JsonValue) -> JsonValue:
    if isinstance(value, str):
        return _clip(value)
    if isinstance(value, list):
        return [_clipped(v) for v in value]
    if isinstance(value, dict):
        return {k: _clipped(v) for k, v in value.items()}
    return value


def _output_text(step: JsonValue) -> str:
    """The text a report step printed: its string, or its process's output."""
    if not isinstance(step, dict):
        return ""
    output = step.get("output")
    if not isinstance(output, dict):
        return ""
    found = output.get("str")
    if isinstance(found, dict) and isinstance(found.get("string"), str):
        return cast(str, found["string"]).strip()
    proc = output.get("proc")
    if isinstance(proc, dict):
        parts = [proc.get("stdout"), proc.get("stderr")]
        return "\n".join(p.strip() for p in parts if isinstance(p, str) and p.strip())
    return ""


def _reason(head: str, text: str) -> str:
    return _clip(f"{head}: {text}" if text else head)


def _failed_steps(body: dict[str, JsonValue]) -> list[str]:
    reasons: list[str] = []
    for name, step in body.items():
        if name in ("config", "kernel_reports") or not isinstance(step, dict):
            continue
        if step.get("judgement") not in ("success", "skipped"):
            reasons.append(_reason(name, _output_text(step)))
    kernels = body.get("kernel_reports")
    if isinstance(kernels, dict):
        for name, step in kernels.items():
            if isinstance(step, dict) and step.get("judgement") not in ("success", "skipped"):
                text = _output_text(step) or _SILENT_KERNEL
                reasons.append(_reason(f"kernel {name}", text))
    return reasons


def read_report(code: int, stdout: str, *, seconds: float) -> Judgement:
    """Read `lake comparator --json`'s exit code and output.

    Accepted only if the exit code is 0, the judgement is `accepted`, the
    report says Comparator ran sandboxed, and the statement comparison, the
    axiom check, and every kernel succeeded. Raise LeanUnavailable on exit
    code 2: Comparator could not start, so nothing was judged.
    """
    if code == _CANNOT_START:
        raise LeanUnavailable(_clip(f"lake comparator could not start: {stdout.strip()}"))
    try:
        loaded = cast(JsonValue, json.loads(stdout))
    except json.JSONDecodeError:
        loaded = None
    if not isinstance(loaded, dict) or not isinstance(loaded.get("report"), dict):
        return Judgement(
            accepted=False,
            timed_out=False,
            reasons=[_clip(f"Comparator's report could not be read (exit code {code}): {stdout}")],
            report=None,
            seconds=seconds,
        )
    report = cast(dict[str, JsonValue], _clipped(loaded))
    reasons = _failed_steps(cast(dict[str, JsonValue], report["report"]))
    judgement = report.get("judgement")
    if judgement != "accepted" and not reasons:
        reasons.append(f"Comparator's judgement is {judgement!r}, with no failed step named")
    if report.get("sandboxed") is not True:
        reasons.append("Comparator did not run in its sandbox, so its judgement does not count")
    kernels = cast(dict[str, JsonValue], report["report"]).get("kernel_reports")
    ran = isinstance(kernels, dict) and bool(kernels)
    if judgement == "accepted" and not (
        ran
        and all(
            isinstance(k, dict) and k.get("judgement") == "success"
            for k in cast(dict[str, JsonValue], kernels).values()
        )
    ):
        reasons.append("Comparator reported `accepted` but not every kernel checked the proof")
    body = cast(dict[str, JsonValue], report["report"])
    for name in _REQUIRED_STEPS:
        step = body.get(name)
        if judgement == "accepted" and not (
            isinstance(step, dict) and step.get("judgement") == "success"
        ):
            reasons.append(f"Comparator reported `accepted` but its {name} step did not succeed")
    if code != 0 and judgement == "accepted":
        reasons.append(f"Comparator reported `accepted` but exited with code {code}")
    return Judgement(
        accepted=not reasons and code == 0 and judgement == "accepted",
        timed_out=False,
        reasons=reasons,
        report=report,
        seconds=seconds,
    )


def _toolchain_bin(project: Path) -> Path:
    """The `bin` directory of the toolchain `project`'s `lean-toolchain` names."""
    name = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    return elan_home() / "toolchains" / name.replace("/", "--").replace(":", "---") / "bin"


class _Timeout(Exception):
    pass


def _create(path: Path) -> int:
    """Open a new file for writing; never an existing file or a symlink."""
    return os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)


def _write_new(path: Path, text: str) -> None:
    with os.fdopen(_create(path), "w", encoding="utf-8") as handle:
        handle.write(text)


def _killed_by(code: int) -> int | None:
    """The signal that killed a step, or None if it exited.

    Python gives a negative code for a process a signal killed; bwrap
    passes on its child's death by a signal as 128 plus the signal.
    """
    if code < 0:
        return -code
    if _SIGNAL_BASE < code < _SIGNAL_BASE + 32:
        return code - _SIGNAL_BASE
    return None


def _kill(proc: "subprocess.Popen[bytes]") -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    proc.wait()


def _run(
    args: Sequence[str],
    *,
    step: str,
    cwd: Path,
    env: dict[str, str],
    deadline: float,
    stdout: Path | None,
) -> tuple[int, str]:
    """Run `args` until `deadline`; give its exit code and its output, clipped.

    With `stdout`, a new file, the standard output goes there and only the
    standard error is given. Raise _Timeout at the deadline, JudgeFailed if
    a signal killed the step (`step` names it), and LeanUnavailable if it
    could not start. On any of these, and on any exception while it runs,
    its whole process group is killed first.
    """
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        raise _Timeout
    with tempfile.TemporaryFile() as err, tempfile.TemporaryFile() as captured:
        out_handle = os.fdopen(_create(stdout), "wb") if stdout is not None else captured
        try:
            try:
                proc = subprocess.Popen(
                    list(args),
                    cwd=cwd,
                    stdin=subprocess.DEVNULL,
                    stdout=out_handle,
                    stderr=err,
                    env=env,
                    start_new_session=True,
                )
            except OSError as exc:
                raise LeanUnavailable(f"{step}: {args[0]} could not start: {exc}") from exc
            try:
                code = proc.wait(timeout=remaining)
            except subprocess.TimeoutExpired:
                _kill(proc)
                raise _Timeout from None
            except BaseException:
                _kill(proc)
                raise
        finally:
            if stdout is not None:
                out_handle.close()
        parts: list[bytes] = []
        for stream in (captured, err):
            stream.seek(0)
            parts.append(stream.read(16 * 1024**2))
    text = b"\n".join(parts).decode("utf-8", "replace").strip()
    killed = _killed_by(code)
    if killed is not None:
        raise JudgeFailed(_reason(f"{step} was killed by signal {killed} (exit code {code})", text))
    return code, text


def _config(permitted_axioms: Iterable[str]) -> str:
    return json.dumps(
        {
            "challenge_module": MODULE,
            "solution_module": MODULE,
            "theorem_names": [THEOREM],
            "permitted_axioms": sorted(permitted_axioms),
        }
    )


def _export(
    side: str,
    source: str,
    *,
    work: Path,
    project: Path,
    lake: Path,
    env: dict[str, str],
    deadline: float,
) -> str | None:
    """Compile `source` and export it to `work/<side>.export`; or say why not.

    Both steps run in the sandbox with only `work/<side>` writable. The
    export file is opened here, outside the sandbox, so the step cannot
    choose where it goes.
    """
    side_dir = work / side
    olean = side_dir / "olean"
    olean.mkdir(parents=True)
    source_file = side_dir / f"{MODULE}.lean"
    body = source if source.endswith("\n") else source + "\n"
    _write_new(source_file, IMPORT_GUARD + body)
    code, out = _run(
        [
            *sandbox(project, lake, side_dir),
            str(lake),
            "env",
            "lean",
            f"--root={side_dir}",
            "-o",
            str(olean / f"{MODULE}.olean"),
            str(source_file),
        ],
        step=f"compiling the {side}",
        cwd=project,
        env=env,
        deadline=deadline,
        stdout=None,
    )
    if code != 0:
        return _reason(f"the {side} did not compile (exit code {code})", out)
    code, out = _run(
        [
            *sandbox(project, lake, side_dir),
            str(lake),
            "env",
            "sh",
            "-c",
            # `lake env` puts its own paths first; this side's olean goes first.
            'LEAN_PATH="$0:$LEAN_PATH" exec leanexport "$@"',
            str(olean),
            MODULE,
            "--",
            THEOREM,
            *KERNEL_CONSTANTS,
        ],
        step=f"exporting the {side}",
        cwd=project,
        env=env,
        deadline=deadline,
        stdout=work / f"{side}.export",
    )
    if code != 0:
        return _reason(f"the {side} did not export (exit code {code})", out)
    return None


def judge(
    challenge: str,
    solution: str,
    *,
    permitted_axioms: Iterable[str],
    timeout_s: float = DEFAULT_JUDGE_TIMEOUT_S,
    project: Path | None = None,
) -> Judgement:
    """Judge `solution` against `challenge`, as the module describes.

    `timeout_s` covers the compiles, the exports, and the judgement; not the
    check of the Lean project and the guard's build before them. Raise
    LeanUnavailable if Lean, `leanexport`, bwrap, or Comparator cannot be
    run at all, and JudgeFailed if a signal killed a step.
    """
    start = time.monotonic()
    project = lean_project() if project is None else project
    lake = prepare(project)
    if not (_toolchain_bin(project) / "leanexport").exists():
        raise LeanUnavailable(f"leanexport is not in {_toolchain_bin(project)}")
    env = lean_env(lake)
    toolchain = (project / "lean-toolchain").read_text(encoding="utf-8")
    deadline = time.monotonic() + timeout_s
    work = Path(tempfile.mkdtemp(prefix="minilab-judge-"))

    def rejected(reason: str) -> Judgement:
        return Judgement(
            accepted=False,
            timed_out=False,
            reasons=[_clip(reason)],
            report=None,
            seconds=time.monotonic() - start,
        )

    try:
        # The challenge is compiled and exported before the solution's file
        # is written, and neither step can see the other's directory.
        for side, source in (("challenge", challenge), ("solution", solution)):
            failure = _export(
                side, source, work=work, project=project, lake=lake, env=env, deadline=deadline
            )
            if failure is not None:
                return rejected(failure)
        _write_new(work / "comparator.json", _config(permitted_axioms))
        _write_new(work / "lean-toolchain", toolchain)
        code, out = _run(
            [
                str(lake),
                "comparator",
                "--challenge-from-export",
                "challenge.export",
                "--solution-from-export",
                "solution.export",
                "--json",
            ],
            step="lake comparator",
            cwd=work,
            env=env,
            deadline=deadline,
            stdout=work / "report.json",
        )
        printed = (work / "report.json").read_text(encoding="utf-8", errors="replace")
        return read_report(
            code, printed if printed.strip() else out, seconds=time.monotonic() - start
        )
    except _Timeout:
        return Judgement(
            accepted=False,
            timed_out=True,
            reasons=[],
            report=None,
            seconds=time.monotonic() - start,
        )
    finally:
        shutil.rmtree(work, ignore_errors=True)
