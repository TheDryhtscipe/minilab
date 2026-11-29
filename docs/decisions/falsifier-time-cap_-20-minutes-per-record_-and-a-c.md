---
id: doc-a8t
title: 'Falsifier time cap: 20 minutes per record, and a capped record survives'
type: decision
scope: internal
created_at: '2026-11-29T21:24:56.182919Z'
updated_at: '2026-11-29T21:24:56.182919Z'
---

# Falsifier time cap: 20 minutes per record, and a capped record survives

Bead: minilab-6dac78. User decisions of 29 November 2026.

## Context

In smoke run smoke-itopt-3, one record spent 2 h 40 min in the falsifier. Its encoding computes a high-precision integral at every point, so each local search took about 40 minutes. The sandbox caps each call at 60 s and `SearchBudget` caps the number of evaluations, but nothing capped a record's total time in the falsifier. The token budget did not stop it either, because the search spends almost no tokens.

## Decision

1. The falsifier spends at most `FALSIFIER_TIME_CAP_S` = 1200 s (20 minutes) on one record. The cap covers the direct search and the reformulations together.
2. A record that reaches the cap is written `survived`, with the coverage the search reached. "Survived" already means only "no counterexample found under this coverage" (doc-gmj).
3. Candidates found before the cap are still certified. A kill found in time stands.
4. The mechanism check after a kill is not capped. Kills are rare, and their explanation is worth the time.

## How the cap works

- `Deadline` (`minilab.falsify.search`) starts when the stage starts.
- The search always evaluates its starting samples. It checks the cap before every later batch: each local optimisation round, the boundary rays, and each bisection step.
- The reformulation loop checks the cap before it asks for a reformulation, after the model replies, and after the reformulation's maps pass their check. Once the cap has passed, no further reformulation is searched.
- The cap is soft. Past the cap, the stage may still finish one search batch, or one reformulation's model call and the check of its maps. It also certifies the candidates found and, after a kill, runs the mechanism check.

## What a capped record shows

- The coverage report has `capped: true`. Its `uncovered` list says that the cap stopped the search, that a reformulation's search stopped, or how many reformulations were not searched. The queue shows this report.
- The falsifier stage data has `time_cap`: `seconds`, `hit`, and `reformulations_not_tried`. The stage notes say that the cap stopped the falsifier.

## Consequences

- How far a capped search gets depends on the machine's speed. A rerun of a capped record may search fewer or more points than the first run.
- Slow encodings get less search than fast ones. Their coverage reports say so, so the reviewer can weigh a capped survival.
- Rejected option: a new status that keeps a capped record off the queue. It would bias the benchmark against analysis-heavy conjectures, whose encodings are slow.
- Rejected option: skip the record and retry it on resume. The search is seeded, so a retry would repeat the same slow search.
