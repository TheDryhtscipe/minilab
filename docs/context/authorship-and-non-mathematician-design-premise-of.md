---
id: doc-q7v
title: Authorship and non-mathematician design premise of Minilab
type: context
scope: public
created_at: '2026-12-08T19:23:52.647190Z'
updated_at: '2026-12-08T19:33:10.502078Z'
summary: Explains the non-mathematician, zero-steering premise of Minilab and attributes
  the mathematical conjectures and triage outputs to the models and automated checks.
---

# Authorship and non-mathematician design premise of Minilab

## The dual experiment

Minilab tests two hypotheses at once. The first is whether language models can propose novel mathematical conjectures from cross-domain prompting (`domain A` paired with `domain B`) and automated filtering. The second is whether that pipeline can still work when designed by someone who is not a mathematician.

## Author background and zero steering

The repository author is a machine learning enthusiast, has dyscalculia, and has no formal mathematics background. The author built the software harness, the isolation boundaries, and the Python and Lean 4 filter stages. The author did not write, select, or refine the mathematical content of any conjecture.

## Attribution of mathematical outputs

The conjectures, Python encodings, literature searches, Lean 4 formalisations, and follow-up triage checks come from language models and automated verification scripts. In the `bench-plain-1` triage, models and Python scripts also produced the counterexamples, elementary proofs, and mathematical obstructions. Readers should attribute all mathematical claims and findings in this repository to those models and checks, not to mathematical steering by the author.

## How to read surviving conjectures

Treat every surviving conjecture as an unsteered, model-generated proposal verified only to the extent recorded in its triage document. Survival means a conjecture passed automated falsification, literature filtering, and follow-up numerical checks, not that a trained mathematician has vetted or endorsed it.