---
id: doc-ebz
title: 'Von Mises circle energy (g-bdcbaf0c): proved results, verification, and open
  problem'
type: reference
scope: public
created_at: '2026-12-09T17:07:36.543806Z'
updated_at: '2026-12-09T20:46:02.565746Z'
summary: 'Consolidated reference for the von Mises circle energy conjecture (g-bdcbaf0c):
  proved results in Lean 4, hand proofs, and Arb certificates, reproduction commands,
  closed leads, and the open problem for n >= 7.'
keywords:
- evergreen
- von-mises
- bench-plain-1
- g-bdcbaf0c
- lean4
relates_to:
- doc-2jv
- doc-q7v
- doc-wug
- doc-uvx
- doc-ge6
- doc-mwe
- doc-7jg
- doc-j7t
- doc-cn8
---

# Von Mises circle energy (`g-bdcbaf0c`): proved results, verification, and open problem

## Provenance and attribution

Record: `runs/bench-plain-1/records/bench-plain-1.g-bdcbaf0c3431e200.json` (`gradient-flows` and `kernels`, run `bench-plain-1`, literature date cap `2026-06-30`).

Language models and verification scripts produced and checked the conjecture, Lean 4 proofs, hand proofs, and ball-arithmetic certificates. The repository author did not steer the mathematical content. See [Authorship and non-mathematician design premise of Minilab](../context/authorship-and-non-mathematician-design-premise-of.md) and [Bench-plain-1 conjecture triage: open conjectures and discarded candidates](./bench-plain-1-conjecture-triage_-open-conjectures-.md).

Every result below underwent cross-family checking. A second model family (Claude or Gemini) audited the proofs and re-ran the scripts independently of the authoring family.

## Problem statement and reductions

Fix $\kappa > 0$ and an integer $n \ge 2$. Set $k(t) = \exp(\kappa \cos t)$ on $S^1 = \mathbb{R}/2\pi\mathbb{Z}$, and define the pairwise energy on $(S^1)^n$ by
$$E(\theta) = \frac{1}{n^2}\sum_{i=0}^{n-1}\sum_{j=0}^{n-1} k(\theta_i - \theta_j).$$
Let $I_m(\kappa) = \frac{1}{2\pi}\int_0^{2\pi} e^{\kappa \cos t}\cos(mt)\,dt$ be the modified Bessel function of the first kind. For each integer $r$, define $S_r = \sum_{m \equiv r \pmod n} m^2 I_m(\kappa)$.

The conjecture in [g_bdcbaf0c_von_mises_circle.lean](../../lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_circle.lean) states three claims:

- **Part (a):** Every local minimiser of $E$ on $(S^1)^n$ (allowing coincident points) is equispaced up to rotation and relabelling.
- **Part (b):** At an equispaced configuration, the Hessian is strictly positive definite orthogonal to $(1, \dots, 1)$. Equivalently, $S_r - S_0 > 0$ for every $1 \le r \le n - 1$, because the nonzero Hessian eigenvalues are $\frac{2}{n}(S_r - S_0)$.
- **Part (c):** Under gradient flow $\dot{\theta} = -\nabla E(\theta)$, initial points not converging to an equispaced configuration form a set of Lebesgue measure zero.

### Reduction through second-order critical points

Call a critical point $\theta$ second order if its Hessian $H(\theta)$ is positive semidefinite. Define three properties:

- **Property P2:** Every second-order critical point of $E$ is equispaced up to rotation and relabelling.
- **Conjecture P3:** Every critical point of $E$ with $n$ pairwise distinct points is equispaced up to rotation and relabelling.
- **Conjecture C:** Every critical point of $E$ with coincident points has some cluster site $x$ where $U''(x) < 0$, with $U(y) = \sum_{j=0}^{n-1} k(y - \theta_j)$.

Conjectures P3 and C together imply Property P2. If distinct indices $a$ and $b$ coincide at $x$, then $v = e_a - e_b$ satisfies $v^T H(\theta) v = \frac{4}{n^2} U''(x) < 0$.

Property P2 implies Part (a), because every local minimiser is second order. Property P2 also implies Part (c). Because $E$ is real analytic on a compact torus, the Łojasiewicz inequality gives convergence of every trajectory to a single critical point. Lemma A.1 of Geshkovski, Letrouit, Polyanskiy, and Rigollet ("A mathematical perspective on transformers") then shows that almost every initial point converges to a second-order critical point.

## Summary of proved results

| Result | Range | Proof method | Cross-family check | Repository artefact |
|---|---|---|---|---|
| Part (b): $S_r - S_0 > 0$ | All $n \ge 2$, $\kappa > 0$, $1 \le r \le n - 1$ | Lean 4 (no `sorry`, standard axioms) | Refereed by Claude | `lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_part_b.lean` |
| P2, (a), and (c) for $n \in \{2, 3\}$ | All $\kappa > 0$ | Hand proof | Refereed by Gemini | `scripts/prove_or_kill/von_mises_circle_checks.py` |
| P2, (a), and (c) for $n = 4$ | All $\kappa > 0$ | Hand proof | Refereed by Gemini | `scripts/prove_or_kill/von_mises_p2_n4_checks.py` |
| P2, (a), and (c) for $n = 5$ | $\kappa \ge 0.345$ | 64-bit Arb certificate for $(W_5)$ (35,923 boxes) | Refereed by Gemini | `scripts/prove_or_kill/von_mises_window_certificate.py` |
| P2, (a), and (c) for $n = 5$ | $0 < \kappa \le 0.345$ | 64-bit Arb desingularised certificate (18,471 boxes) | Refereed by Claude | `scripts/prove_or_kill/von_mises_p2_n5_small_kappa_certificate.py` |
| P2, (a), and (c) for $n = 6$ | $\kappa \ge 0.67$ | 64-bit Arb certificate for $(W_6)$ (453,531 boxes) | Refereed by Gemini | `scripts/prove_or_kill/von_mises_window_certificate.py` |
| P2, (a), and (c) for $n = 6$ | $0 < \kappa \le 0.67$ | 64-bit Arb three-order desingularised certificate (272,069 boxes) | Refereed by Claude | `scripts/prove_or_kill/von_mises_p2_n6_small_kappa_certificate.py` |
| P2, (a), and (c) for all $n \ge 3$ | $\kappa \ge \kappa_{\text{high}}^{\text{sharp}}(n)$ | Sharpened Bidirectional Clump-Marching Theorem | Refereed by Claude | `scripts/prove_or_kill/von_mises_general_n_checks.py` |

Shared Lean 4 definitions (`vonMises`, `energy`, `besselI`, `modeSum`, `IsEquispacedRotation`, `gradEnergy`, `IsGradientFlow`, `ConvergesToEquispaced`, and `BadInitialSet`) live in `lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_defs.lean`. Both `g_bdcbaf0c_von_mises_part_b.lean` and `g_bdcbaf0c_von_mises_circle.lean` import that module. Theorem `conjecture` in `g_bdcbaf0c_von_mises_circle.lean` discharges Part (b) via `modeSum_sub_modeSum_zero_pos_all` and leaves `sorry` only on Parts (a) and (c).

### General-n structural lemmas

These lemmas hold for all $n \ge 2$ and $\kappa > 0$:

- **Hessian split:** $H = \frac{2}{n^2}(\operatorname{diag}(U'') - K_2)$ where $K_2$ has entries $k''(\theta_a - \theta_b)$ and is negative semidefinite. Also $\sum_{a=0}^{n-1} U''(\theta_a) = -\sum_{m \in \mathbb{Z}} m^2 I_m(\kappa) |\rho_m|^2 < 0$, where $\rho_m = \sum_a e^{im\theta_a}$.
- **No majority cluster:** A second-order critical point has no cluster of mass $M \ge n/2$. Conjecture C holds whenever every occupied site has mass at least $2$.
- **Sub-inflection gap:** Let $t_0(\kappa) \in (0, \pi/2)$ be the unique inflection point of $k$ on $(0, \pi)$, solving $\kappa \sin^2 t_0 = \cos t_0$. Every non-equispaced critical point has at least one consecutive gap below $t_0(\kappa)$, counting coincident points as gap $0$.

## Proof summaries

### Part (b): unconditional Lean 4 proof

Theorem `modeSum_sub_modeSum_zero_pos_all` proves $0 < \operatorname{modeSum} n\, \kappa\, r - \operatorname{modeSum} n\, \kappa\, 0$ for all $\kappa > 0$, $n \ge 2$, and $1 \le r \le n - 1$. It depends only on `[propext, Classical.choice, Quot.sound]`. The proof stitches two overlapping regimes:

- **Regime A:** Assumes $\cos(2\pi/n) < \kappa \sin^2(2\pi/n)$, which holds for $n \le 4$ and for $n \ge 5$ with $\kappa > n^2 / 32$. Fourier inversion of $-k''$ on `AddCircle (2 * π)` gives $S_r - S_0 = \frac{1}{n}\sum_{j=1}^{n-1} k''(2\pi j/n)(1 - \cos(2\pi r j/n))$, with $k''(t) > 0$ at each nonzero sample point.
- **Regime B:** Assumes $n \ge 5$ and $\kappa \le n^2 / 32$. Integration by parts gives $I_{m-1} - I_{m+1} = \frac{2m}{\kappa} I_m$, and a double-integral swap proves the Turán inequality $I_{m-1} I_{m+1} < I_m^2$. Cauchy-Schwarz and polynomial positivity bounds then give $\Delta^2(m^2 I_m) \ge 0$ for $m \ge 4$ and $\kappa \le m^2 / 8$. Folding residue classes yields $S_r - S_0 \ge s^2 I_s(\kappa) > 0$, where $s = \min(r, n - r)$.

### P2 for n = 2, 3, and 4

For $n = 2$ and $n = 3$, analysing consecutive gaps and the Hessian form on $da + db + dc = 0$ excludes every non-equispaced configuration. For $n = 4$, any coincident cluster has mass $M \ge 2 = n/2$, which the majority-cluster lemma rules out. For four distinct points, a two-case argument around $t_0(\kappa)$ uses $\psi(y) - \psi(x + y) < \psi(x)$ to exclude non-square critical points.

### P2 for n = 5 and n = 6

For $n \ge 5$, a window lemma reduces Conjecture P3 at $\kappa$ to the inequality $(W_n)$: $\psi(a) - \psi(a + \frac{n-2}{2}\sigma) < \psi(\sigma)$ for $0 < \sigma < \min(t_0, 2\pi/n)$ and $0 \le a \le \pi - \frac{n-2}{2}\sigma$, where $\psi = -k'$.

- **Large $\kappa$:** `von_mises_window_certificate.py` certifies $(W_5)$ for $\kappa \ge 0.345$ and $(W_6)$ for $\kappa \ge 0.67$ in 64-bit Arb ball arithmetic. Rescaled variables $(\eta = \kappa^{-1/2}, x, y)$ extend the compact box cover down to $\eta = 0$. The bound $\sup k''/|k''(0)| < 1/2$ for $\kappa \ge 2/3$ and the sharper cluster-mass bound prove Conjecture C on the same ranges.
- **Small $\kappa$:** `von_mises_p2_n5_small_kappa_certificate.py` and `von_mises_p2_n6_small_kappa_certificate.py` cover $0 < \kappa \le 0.345$ and $0 < \kappa \le 0.67$. Both split the dihedral fundamental domain into an equispaced basin and its complement. An interval Mean Value Theorem contraction certifies uniqueness in the basin. Adaptive branch-and-bound in centred-form dual Arb arithmetic prunes the complement using desingularised force, divided-difference Hessian, and cofactor elimination witnesses. During the $n = 6$ audit, Claude found an underestimated remainder in the `psi2` derivative enclosure. Fixing that tail bound and adding a regression test kept all box counts unchanged (`272,069` boxes, zero stuck boxes).

### Sharpened Bidirectional Clump-Marching Theorem

For every integer $n \ge 3$ and every
$$\kappa \ge \kappa_{\text{high}}^{\text{sharp}}(n) := \frac{n^2}{11}\Bigl(\ln 2 + \lfloor n/2 \rfloor \ln\bigl(\tfrac{3}{2}(n - 1)\bigr)\Bigr) + \frac{3}{4}n^2,$$
every critical point of $E$ satisfies Conjectures P3 and C, and hence Property P2, Part (a), and Part (c). Particles are grouped into maximal $\epsilon$-clumps of diameter below $t_0(\kappa)$. Bidirectional cyclic force-balance marching from a gap $g_0 \ge 2\pi/n$ in at most $\lfloor n/2 \rfloor$ steps keeps every inter-clump gap at least $\pi/n > t_0(\kappa)$. Distinct-point configurations then lie in the strict-convexity region, and multi-particle clumps either have $U'' < 0$ at a cluster or violate split-clump force balance. Sample thresholds are $8.22$ ($n = 3$), $69.20$ ($n = 7$), $199.61$ ($n = 10$), and $1543.35$ ($n = 20$).

## Open problem, closed leads, and numerical coverage

### Remaining open problem

Property P2, Part (a), and Part (c) remain open for $n \ge 7$ with $0 < \kappa < \kappa_{\text{high}}^{\text{sharp}}(n)$ (for instance, $0 < \kappa < 69.20$ at $n = 7$). Proving Conjectures P3 and C on that region would settle the full conjecture.

### Closed leads

- **Convexity in gaps:** Fails because $k''(t) < 0$ on $[0, t_0(\kappa))$.
- **Window method $(W_n)$:** Fails for $\kappa < \cos(2\pi/n)/\sin^2(2\pi/n)$ ($\approx 0.3416$ for $n = 5$ and $2/3$ for $n = 6$). It also fails for $n = 7$ at $\kappa \ge 3$, where the ratio limit approaches $1.115$ as $\kappa$ grows. Because it uses only two force equations, $n - 2 \ge 5$ windows near the maximum of $k''$ can balance $2\psi(\sigma)$.
- **Cyclic variation diminishing:** Fails for $\kappa > 1/2$ at order $2$ (Munk, 1999) and already fails at $\kappa \approx 0.4943$ at order $6$. `von_mises_p2_n5_n6_checks.py` verifies explicit negative $3 \times 3$ and $7 \times 7$ minors at 250 digits.
- **Sitewise $U'' < 0$ at every cluster:** False. At $n = 5$ and $\kappa = 0.1$, the antipodal $(3, 2)$ critical point has $U'' = +0.456 |k''(0)|$ at the mass-2 site. At $n = 7$ and $\kappa = 0.05$, the $(2, 1, 2, 2)$ critical point has $U'' > 0$ at a mass-2 site.

### Unproved leads for follow-up

- **Telescoping Clump-Marching:** Separating the nearest neighbour clump from further-left clumps telescopes adjacent mass ratios across the march. This should lower $\kappa_{\text{high}}^{\text{sharp}}(n)$ from $O(n^3 \ln n)$ to $O(n^2 \ln n)$.
- **Small-$\kappa$ Fourier-order obstruction:** As $\kappa \to 0^+$, a limit $\theta^*$ of non-equispaced second-order critical points sits on critical points of a degree-$k$ trigonometric polynomial $\Phi$ at the lowest nonzero limiting mode $k \in \{2, \dots, \lfloor n/2 \rfloor\}$. Numerical LP sampling over 10,000 random $\Phi$ for each $k \in \{2, 3, 4\}$ gave $\sup n < 2k$ ($3.993$, $5.724$, and $7.340$). A proof for all $k \ge 2$ would settle P2 for all $n \ge 3$ at small $\kappa$.
- **Stronger Conjecture C targets:** Across all tested clustered critical points, $U''(x)$ at the site maximising $U$ remained negative. The weighted sum $\sum_j m_j(m_j - 1) U''(\phi_j)$ also remained negative.

### Numerical counterexample searches

- **140-digit damped Newton ($n = 2$ to $8$, $\kappa \in \{0.5, 3, 12, 30, 80\}$):** Covered every partition of $n$ into multiplicities and found zero non-equispaced second-order critical points.
- **Large-$n$ searches ($n = 9$ to $40$):** Trust-region minimisation (8,640 runs across $\kappa/\kappa_c \in [0.25, 6]$ plus small-$\kappa$ checks) found zero counterexamples. Newton enumeration over cluster patterns (over 24,500 critical points), branch continuation (190 branches), and 40/60-digit refinements also found none.
- **300-bit Arb gap searches (`von_mises_general_n_checks.py`):** Converged on 240 critical points across $n \in \{17, 20, 25, 30\}$ ($\kappa \in \{0.05, 0.2, 0.5, 1.0\}$) and $n \in \{7, 8\}$ ($\kappa \in \{0.05, 0.2, 1.0, 5.0, 20.0\}$). Zero non-equispaced PSD points and zero Conjecture C failures appeared.

## Verification commands

First install dependencies and build the Lean environment from the repository root: `uv sync` and `cd lean && lake exe cache get && lake build`.

### Lean 4 verification (from `lean/`)

```bash
lake build conjectures.bench_plain_1.g_bdcbaf0c_von_mises_part_b
lake env lean conjectures/bench_plain_1/g_bdcbaf0c_von_mises_part_b.lean
lake env lean conjectures/bench_plain_1/g_bdcbaf0c_von_mises_circle.lean
```

`modeSum_sub_modeSum_zero_pos_all` prints only `[propext, Classical.choice, Quot.sound]`. `g_bdcbaf0c_von_mises_circle.lean` warns only on `conjecture` using `sorry` for Parts (a) and (c).

### Python tests and certificates (from repository root)

```bash
uv run pytest -n 0 tests/test_von_mises_n5_small_kappa.py tests/test_von_mises_n6_small_kappa.py tests/test_von_mises_general_n.py
uv run python scripts/prove_or_kill/von_mises_general_n_checks.py --trials 1
uv run python scripts/prove_or_kill/von_mises_window_certificate.py
uv run python scripts/prove_or_kill/von_mises_p2_n5_small_kappa_certificate.py
uv run python scripts/prove_or_kill/von_mises_circle_checks.py
uv run python scripts/prove_or_kill/von_mises_p2_n4_checks.py
uv run python scripts/prove_or_kill/von_mises_p2_n5_n6_checks.py
```

To re-run the full 6D Arb certificate for $n = 6$ and $0 < \kappa \le 0.67$ (takes about 5 to 6 minutes on 16 workers), run:

```bash
uv run python scripts/prove_or_kill/von_mises_p2_n6_small_kappa_certificate.py --split-depth 14 --workers 16 --verbose
```

## Literature context

The automated `bench-plain-1` filter used a `2026-06-30` date cap. An uncapped check of arXiv and MathOverflow on 9 December 2026 also found no prior proof of Parts (a), (b) strictness, or (c).

- **Global optimality:** H. Cohn and A. Kumar ("Universally optimal distribution of points on spheres", *J. Amer. Math. Soc.* 20 (2007)) prove universal optimality of the regular $n$-gon on $S^1$. Because $\exp(\kappa \cos t) = e^\kappa \exp(-\kappa d^2/2)$ is completely monotone in squared chordal distance $d^2$, the regular $n$-gon globally minimises $E$. That implies $S_r - S_0 \ge 0$, not strictness or absence of spurious local minima.
- **Mean-field synchronization:** Y. Polyanskiy, P. Rigollet, and Y. Yao ("Synchronization of mean-field models on the circle", arXiv:2507.22857, 2025) apply Cohn and Kumar to the repulsive case. Their remark on spurious local extrema with positive-volume basins concerns the attractive sign ($\kappa < 0$).
- **Gradient-flow convergence:** B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet ("A mathematical perspective on transformers", Lemma A.1) give the centre-stable manifold result showing that almost every smooth gradient-flow trajectory avoids strict saddles.
- **Order-2 variation diminishing:** A. Munk ("Optimal inference for circular variation diminishing experiments with applications to the von-Mises distribution and the Fisher-Efron parabola model", *Metrika* 50 (1999), 1 to 17) and S. Huckemann et al. (arXiv:1404.3300) show that the von Mises kernel is order-2 variation diminishing if and only if $\kappa \le 1/2$.
