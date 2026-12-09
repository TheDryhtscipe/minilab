---
id: doc-2jv
title: Explaining the von Mises circle energy results (g-bdcbaf0c)
type: context
scope: public
created_at: '2026-12-09T20:08:33.520850Z'
updated_at: '2026-12-09T20:09:28.068615Z'
summary: 'Non-expert explainer for the von Mises circle energy work (g-bdcbaf0c):
  what the problem is, why it matters, what is proved versus open, and honest verification
  limits.'
keywords:
- evergreen
- von-mises
- bench-plain-1
- g-bdcbaf0c
- explainer
relates_to:
- doc-ebz
- doc-q7v
- doc-wug
---

# Explaining the von Mises circle energy results (`g-bdcbaf0c`)

## What this release contains

Minilab, an automated conjecture pipeline built by a non-mathematician, proposed a three-part conjecture about beads repelling each other around a circle (record `g-bdcbaf0c`). Follow-up work proved one part unconditionally inside the Lean 4 proof assistant. It also proved the other two parts for up to 6 beads and for all sharp repulsion profiles. A clean open problem remains for 7 or more beads at moderate repulsion.

Language models and verification scripts generated and checked all mathematical claims, proofs, and code. The repository author built the pipeline without steering the mathematics. See [Authorship and non-mathematician design premise of Minilab](./authorship-and-non-mathematician-design-premise-of.md) for the project premise. Formal statements and verification commands live in [Von Mises circle energy (`g-bdcbaf0c`): proved results, verification, and open problem](../reference/von-mises-circle-energy-_g-bdcbaf0c__-proved-resul.md).

## The puzzle in plain terms: beads on a ring

Imagine $n$ identical beads sliding freely on a smooth circular wire, each pushing every other bead away. The energy $E$ is a single number measuring how crowded the beads are. Gradient flow is what happens when you release the beads and let each one slide downhill toward lower energy until motion stops. The global minimum is the lowest possible energy arrangement: all $n$ beads spaced evenly around the ring, like hours on a clock.

Two questions follow. First, can the beads get stuck in a local minimum (an uneven valley where every tiny nudge raises the energy)? Second, if you start the beads from a random position, does gradient flow almost always reach the evenly spaced ring?

The answer depends on the push law between two beads. For classical electric charges (Coulomb repulsion), two beads push infinitely hard as they get close. That interaction is convex (bowl-shaped) between every pair, which makes it straightforward to prove no uneven trap exists.

This conjecture uses the von Mises kernel, $k(t) = \exp(\kappa \cos t)$, a circular version of a Gaussian bell curve closely related to softmax similarity. The parameter $\kappa > 0$ sets the sharpness of the bell. Small $\kappa$ gives a gentle, wide push; large $\kappa$ gives a narrow, sharp push. Because the bell curve flattens at its peak ($t = 0$), two nearly overlapping beads feel almost no force pushing them apart. In geometric terms, the potential is concave at short range.

Short-range flatness creates balanced uneven arrangements, such as clumps of stacked beads, and breaks standard convexity proofs. Numerical tests suggest those uneven states are always saddle points (balanced on a knife-edge, like a ball on a mountain pass), never stable traps.

## Why this is notable (and what it is not)

### Relation to existing mathematics and machine learning theory

Cohn and Kumar (2007) proved universal optimality on the circle, showing that the evenly spaced ring gives the global minimum of this energy. Researchers studying simplified models of transformer self-attention as interacting particles on circles and spheres (Polyanskiy, Rigollet, and Yao, 2025) studied the same exponential-cosine energy. When the interaction is attractive ($\kappa < 0$, so particles pull together), genuine local traps exist. In the repulsive case ($\kappa > 0$), global optimality was known. Before the June 2026 cut-off, absence of local minima and almost-everywhere convergence remained open.

### A machine-checked theorem (Part b)

Global optimality alone only guarantees that nudging an evenly spaced ring cannot decrease its energy. That means the curvature matrix (the Hessian) is non-negative at the evenly spaced ring, allowing flat zero-curvature directions. Part (b) proves the Hessian is strictly positive in every direction except rigid rotation, for all $n \ge 2$ and all $\kappa > 0$.

The Lean 4 proof assistant checks this entire proof with zero gaps (`sorry`), relying only on standard mathematical axioms. Verifying Part (b) requires trusting Lean's kernel, not an AI model or the repository author. Modified Bessel functions ($I_m$) appear as the Fourier weights of the energy. To handle them, the Lean proof formalised the Turán inequality ($I_{m-1} I_{m+1} < I_m^2$) from first principles.

### Mapping where standard techniques break

Parts (a) and (c) hold for $n = 2$ to $6$ at every $\kappa > 0$, and for $n \ge 3$ at large $\kappa$. The work also proved why three tempting general proof strategies fail. Gap convexity fails because the kernel curves downward at short range. The two-equation window inequality fails at $n = 7$ because five far-field beads can outweigh two neighbours. Total positivity (cyclic variation diminishing) fails for $\kappa$ above roughly $0.4943$, ruling out sign-change counting.

### Relevance to the Minilab experiment

Minilab tests whether an unsteered pipeline built by a non-mathematician can propose and filter non-trivial cross-domain conjectures. This single survivor (`g-bdcbaf0c`) passed automated falsification and literature filtering, led to a complete Lean 4 theorem, and reached a clearly demarcated research boundary.

### Honest limits

This work does not claim to solve a famous named conjecture. Human domain mathematicians have not peer-reviewed the proofs yet. The hand proofs ($n \le 4$), ball-arithmetic certificates ($n = 5, 6$), and large-$\kappa$ theorem rest on cross-family AI audits and open scripts. Claude and Gemini audited each other's outputs independently. During those audits, the checking model caught real errors, including an underestimated remainder bound in the $n = 6$ script, which were fixed and re-verified.

## What is proved, how it was checked, and what remains open

Three levels of evidence establish the results in this release:

1. Lean 4 formal proof (highest certainty): Part (b) is kernel-checked for all $n \ge 2$ and $\kappa > 0$, wired directly into the conjecture file.
2. Hand-written proofs (cross-family audited): Parts (a) and (c) hold for $n = 2, 3, 4$ at every $\kappa > 0$. They also hold for all $n \ge 3$ above an explicit Clump-Marching threshold in $\kappa$ (for instance, $\kappa \ge 69.20$ at $n = 7$).
3. Ball-arithmetic computer proofs with Arb (cross-family audited): Parts (a) and (c) hold for $n = 5$ and $n = 6$ at every $\kappa > 0$.

Ball arithmetic replaces approximate floating-point numbers with guaranteed intervals, storing a centre and a strict error radius for every calculation. Covering the full space of bead arrangements with certified boxes proves no hidden valley can sit between grid points.

Parts (a) and (c) remain open for $7$ or more beads when $\kappa$ lies below the Clump-Marching threshold. High-precision numerical searches up to $40$ beads found no uneven trap, so the full conjecture appears true. Closing that intermediate regime for $n \ge 7$ appears to need a genuinely new global argument.

## Where to read next

- [Von Mises circle energy (`g-bdcbaf0c`): proved results, verification, and open problem](../reference/von-mises-circle-energy-_g-bdcbaf0c__-proved-resul.md): formal statements, exact thresholds, closed leads, and commands to reproduce every Lean and Python check.
- [Authorship and non-mathematician design premise of Minilab](./authorship-and-non-mathematician-design-premise-of.md): the experimental premise and model attribution rules.
- [Bench-plain-1 conjecture triage: open conjectures and discarded candidates](../reference/bench-plain-1-conjecture-triage_-open-conjectures-.md): all six surviving candidates from the benchmark run.
