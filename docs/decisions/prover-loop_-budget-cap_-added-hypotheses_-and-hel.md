---
id: doc-2uq
title: 'Prover loop: budget cap, added hypotheses, and held proofs'
type: decision
scope: internal
created_at: '2026-11-27T00:00:24.828397Z'
updated_at: '2026-12-07T00:11:09.590798Z'
---

# Prover loop: budget cap, added hypotheses, and held proofs

Bead minilab-880beb. Build plan doc-5wh, Task 13. Design doc-gmj, stage 7. Code: `src/minilab/prove/loop.py`.

## Decisions

1. **A proof that needs an added hypothesis is held, not proved** (user, 2026-11-26). The model may restate `conjecture` with extra hypotheses. The hypothesis audit then checks the restated theorem. If the audit accepts it, the record stays `survived` and is held for review. The stage keeps the proof, the statement Lean proved, and the audit. If the audit rejects it, the loop goes on and the model sees the audit's reasons.
2. **A proof of a flagged formalisation is held** (user, 2026-11-26). The prover reads the formaliser stage's flags with the triviality screen's `hold_reasons`. If there is a flag, a proof leaves the record `survived` and held. This matches the screen's hold rule (doc-6yq).
3. **The prover is Claude, else Gemini, else Codex** (user, 2026-11-26). This is the screen's order. `Role.prove` joins `GEMINI_ROLES`. Gemini still checks nothing. The audit's checker is never the prover's family and never Gemini.
4. **The prover skips a record the screen held or did not screen.** Its stage says why, and no model is called.
5. **The budget is per conjecture.** The default is 8 prover calls and 200,000 tokens. The tokens are the input and output of the prover's own calls. The loop checks the token cap before each call, so the last call can go over the cap by its own tokens. The audit's calls count towards the pair's budget but not towards this cap. The ledger charges them to the formaliser stage, because `ROLE_STAGE` maps `Role.audit` there.
6. **A restatement is compared with the original statement and refused unless it only adds hypotheses.** The original binders must all stay, in order and unchanged. Every added binder must be a hypothesis. The conclusion, the definitions, and the other declarations must not change.
7. **A restatement is refused when Lean's printed statement was cut.** The probe cuts a binder type or the conclusion at 1500 characters. Two different statements can then print the same text. Before this rule, the review swapped a false conjecture for a true one this way and got `proved`. A tactic proof is still accepted, because it replaces only the `sorry` and leaves the statement text as it is.
8. **If Lean times out on every attempt, the stage is not written.** `run_prover_stage` raises `LeanTimeout` and the record is unchanged, so the prover can run again. A time-out on some attempts is only the outcome of those attempts.
9. **Axioms come from Lean.** `FormalOutput.axioms` holds the axioms that `conjecture` uses, as Lean's axiom check reported them. The prover refuses `sorryAx` and any axiom outside Lean's standard three. The formaliser's proved mode refuses these as well.
10. **A reply with no code fence that Lean refuses is a decline, and the loop stops** (bead minilab-4214af, 2026-12-06). In smoke run smoke-itopt-5, Claude replied seven times that it had no proof. Each reply went to Lean as a proof, and the loop asked again. This cost about 38,000 tokens. A reply with no ``` and no ~~~ is now checked in Lean once, so a correct proof sent without a fence still counts. If Lean does not accept it, the attempt is `declined`, and the stage records `stopped: declined`. The attempt's detail keeps the first 8,000 characters of the reply (`DECLINE_SHOWN`). The first prompt and each retry prompt tell the model to reply without a code block if it cannot prove the theorem. A reply with any fence is checked and retried as before, even if the fence is malformed or unclosed. So a reply cut off at the output limit is retried. The stage records the prover's model id on every result, including a result with no proof.

## Known limits

- A model that declines but quotes the goal in a code block is not treated as declining. The loop retries it until the budget stops it.
- If Lean times out on some attempts and the model then declines, the stage is written. Lean gave no verdict, but the stage does not raise `LeanTimeout`, because not every attempt timed out.
- A decline costs one Lean check, which takes about 4 to 7 seconds on this machine. The check uses no tokens.

- The audit sees no witness for added hypotheses. It cannot tell whether the falsifier's witness satisfies them.
- A transient failure that makes the formaliser's file fail its re-check is recorded as a skip, so the prover does not run again on that record.
