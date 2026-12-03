---
id: doc-6en
title: 'Comparator gate: judge accepted proofs with lake comparator'
type: decision
scope: internal
created_at: '2026-12-01T02:59:25.566204Z'
updated_at: '2026-12-01T11:53:46.467670Z'
---

Bead: minilab-109eb6. Extends the prover stage (design doc-gmj, stage 7; prover decisions doc-2uq). Code: `src/minilab/lean/comparator.py` (`judge`) and `run_prover_stage` in `src/minilab/prove/loop.py`.

## Decision

Before the prover stage sets a record to `proved`, it runs Lean's built-in `lake comparator` on the accepted proof. A record becomes `proved` only if Comparator accepts the proof. Comparator works from exports that minilab builds itself. It does not build anything itself.

## Context

The prover loop checks each candidate proof with the text gate, the command check, the probe, and the axiom check. Then `statement_mismatch` compares the candidate's statement with the formaliser's statement. That comparison reads the text that Lean prints. Two different statements can print the same text, so the loop refuses any statement whose printed text was cut.

Comparator is part of Lean from version 4.35. The repo uses 4.37.0-rc1. Comparator takes a challenge (a theorem proved with `sorry`) and a solution. It accepts the solution only if all of these hold:

- the theorem's statement, and every constant that the statement uses, is the same kernel term in both files;
- the proof uses no axiom outside the permitted list;
- Lean's kernel accepts the proof when it replays it.

With `--paranoid`, the other kernel checkers in the toolchain also check the proof.

## What the prototype showed

The test was run on 1 December 2026, in a scratch directory, against the repo's Mathlib.

| Case | Result |
|---|---|
| Proof of a Mathlib statement about a file `def` | accepted |
| The same proof, with the `def` changed so the statement prints the same | rejected: `Const does not match between challenge and target 'sqGap'` |
| Small project, proof with an added `axiom` | rejected: `Illegal axiom detected: 'cheat'` |

Times for the Mathlib case:

| Step | Time |
|---|---|
| Compile the proof file | about 6 s |
| Export each module | 13 to 20 s |
| Judge the two exports | about 16 s |

Each export was 27 to 47 MB.

## How the gate works

`judge(challenge, solution, permitted_axioms=...)` runs these steps in a new temporary work directory:

1. Compile the challenge to an `.olean`, then export it. Do the same for the solution. The challenge is exported before the solution's file is written.
2. Write `comparator.json` and a copy of the repo's `lean-toolchain` at the top of the work directory.
3. Run `lake comparator --challenge-from-export challenge.export --solution-from-export solution.export --json` there.
4. Read the JSON report. Accept only if the exit code is 0, the judgement is `accepted`, the report says `sandboxed`, and `compare_statements`, `check_axioms`, and every kernel report say `success`.
5. Delete the work directory, exports included. Only Comparator's report is kept, in the record.

Each file has `import Minilab.Guard` put first, as the Lean runner does. The compile command is `lake env lean --root=<side dir> -o <side dir>/olean/Conjecture.olean <side dir>/Conjecture.lean`. The export command is `leanexport Conjecture -- conjecture <kernel constants>`, with the olean directory on `LEAN_PATH`.

Both files compile as the module `Conjecture`, each in its own directory. A private name carries its module's name (`_private.Conjecture.0.sqGap`). With two module names, a formalisation with a `private def` made every honest proof fail `compare_statements`. `comparator.json` names `Conjecture` as both modules; with exports, Comparator accepts that. It also names `conjecture` as the theorem and `STANDARD_AXIOMS` (`propext`, `Quot.sound`, and `Classical.choice`) as the permitted axioms.

Comparator compares constants that are named in both exports. Each export must therefore name `conjecture` and the constants that Lean's kernel treats as built in (`KERNEL_CONSTANTS`). These are `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `propext`, `Quot.sound`, `Classical.choice`, the `Nat` operations, `String`, `Char`, `List`, `eagerReduce`, `optParam`, `autoParam`, `semiOutParam`, and `outParam`. If an export leaves them out, Comparator fails with `Const not found in challenge`. The list depends on the toolchain. When the toolchain changes, take it from the output of `lake comparator` on a small project, and test it.

## Sandboxing

With exports, Comparator does not sandbox the build. minilab's own runner therefore does the compile and the export, under the Lean runner's bwrap sandbox, with `Minilab.Guard` imported. `leanexport` loads the solution's `.olean`, which is untrusted input, so it runs in the sandbox too.

- Each compile and export step can write only its own side's directory (`challenge/` or `solution/`), and a private `/tmp` that is thrown away. It cannot write the other side's directory or the top of the work directory.
- The export step puts its own side's olean directory first on `LEAN_PATH`. `lake env` puts its own paths first, so without this a stray `Conjecture.olean` on the project's path would be exported for both sides.
- The exports, `comparator.json`, `lean-toolchain`, and `report.json` sit at the top of the work directory. The gate creates each one new, and never follows a symlink (`O_CREAT | O_EXCL | O_NOFOLLOW`). A review showed why: when steps could write the whole work directory, a symlink from the challenge export to the solution export made Comparator accept a wrong proof. Today the Guard stops the code that could plant it; this layout stops it even if code ran.
- `lake comparator` runs outside minilab's sandbox, because bwrap cannot start inside bwrap on this machine. Comparator runs its own bwrap sandbox for the kernel replay. A report that does not say `sandboxed: true` is never an acceptance.

## Where the gate runs

The gate runs once for each accepted proof, not for each attempt. The existing checks stay as the prover's fast feedback to the model. Comparator is the last check before `proved`.

A proof as stated is judged against the formaliser's `sorry` file.

A weakened proof (one that adds hypotheses) does not match the original statement. When the hypothesis audit accepts it, the stage builds a second challenge: the formaliser's file with the restated theorem and `sorry` as its proof. The proof is judged against that. The record stays held for review, as doc-2uq sets out. If the second challenge cannot be built, the gate does not run, and the record is held with that reason.

## Results and record status

| Result | Record status |
|---|---|
| Comparator accepts | `proved`, as before |
| Comparator rejects, or a file does not compile or export, or the report cannot be read | the record stays `survived`, held for the user's review. The hold reason starts "the Comparator gate did not accept the proof:" and names each failed step. The stage data's `comparator` field holds the whole judgement and Comparator's report. |
| Time-out | not a verdict. The stage raises `LeanTimeout` and writes nothing, so it can run again. |
| A step killed by a signal, such as running out of memory | not a verdict. The stage raises `JudgeFailed` and writes nothing. The pipeline skips the record for the rest of the `drive` call (`SKIP_RECORD`). Under bwrap, a signal death shows as exit code 128 plus the signal. |
| `lake`, `leanexport`, or bwrap missing, a step that cannot start, or Comparator exit code 2 | not a verdict. The gate raises `LeanUnavailable`, which stops the run. |

On any exception while a step runs, including Ctrl-C, the gate kills the step's whole process group.

`timeout_s` (900 s by default) covers the compiles, the exports, and the judgement. It does not cover the check of the Lean project or the guard's build before them.

## Timings as built

Measured on 1 December 2026 with the repo's Mathlib: compile 6 to 12 s, export 8 to 13 s, judge 8.6 s. The whole gate takes about 40 s for each proof.

## Settled questions

The user decided these on 1 December 2026:

- **`--paranoid`: no.** All six kernel checkers in the toolchain accepted the test proof, but the judge step took 27 s against 8.6 s.
- **Exports: built at gate time in a temporary directory, and deleted after.** Only Comparator's report is kept.
- **Records already `proved`: not in this bead.** Re-judging them is bead minilab-c0b53b.

## Known limits

- A Comparator time-out or `JudgeFailed` leaves the stage unwritten, so the next run repeats the whole prover loop and spends its budget again.
- A weakened proof's challenge comes from the model's own restated statement. There Comparator checks only that the kernel accepts the proof and that it uses no other axioms. The hypothesis audit, not Comparator, checks the statement. The record is held for review in any case.
- The pipeline does not pass a judge time-out, so the gate always uses 900 s.
- Comparator's JSON report keeps a kernel's output but not its exit code. A kernel killed for memory therefore looks like a rejection with no output. The gate holds the record, and the reason says the kernel failed with no output and may have been killed.
- A step that fails for a reason outside the proof but exits 1, such as bwrap failing to set up or the disk filling with a 27 to 47 MB export, reads as "did not compile" or "did not export". The gate holds the record with that reason. The same failure would also stop the prover's own Lean checks, so it is unlikely to reach the gate alone.
- `statement_end`, which finds the `:=` that ends the restated statement, skips strings, `let`, `have`, `letI`, and `haveI`. A statement in equation-compiler form (`| x => ...`, with no `:=`) can still be cut in the wrong place. The gate then judges the proof against the wrong challenge, or cannot build one. This fails safe: a weakened proof's record is held for review whatever the gate finds.

## Options not chosen

- **Comparator's normal mode.** It rebuilds Mathlib for every check.
- **Comparator in place of `statement_mismatch`.** The loop needs fast, specific feedback for each attempt. Comparator takes about 40 s and needs two exports.
- **Comparator on every attempt.** That would add about 40 s to each of up to eight attempts.
