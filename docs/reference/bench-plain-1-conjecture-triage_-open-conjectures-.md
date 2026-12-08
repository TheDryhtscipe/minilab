---
id: doc-wug
title: 'Bench-plain-1 conjecture triage: open conjectures and discarded candidates'
type: reference
scope: public
created_at: '2026-12-08T19:24:36.532950Z'
updated_at: '2026-12-08T19:50:28.285535Z'
summary: 'Triage of six surviving candidates from bench-plain-1: three open conjectures
  (g-79e092ab, g-bdcbaf0c, g-dfc93d92) and three discarded candidates with proofs
  or counterexamples.'
relates_to:
- doc-q7v
---

# Bench-plain-1 conjecture triage: open conjectures and discarded candidates

## Run metadata and provenance

Run ID: `bench-plain-1`, mode `plain`, started 7 December 2026 (`2026-12-07T00:43:31Z`). The run covered 7 domain pairs with memory policy `blind`, literature date cap `2026-06-30`, and a budget of 1,000,000 tokens per pair. The pipeline used `claude-opus-5-5` (`claude`), `gpt-6.2-astra` (`codex`), and `qwen3.5:4b` (`local`).

All conjectures, encodings, formalisations, and follow-up triage checks come from language models and Python verification scripts without mathematical steering from the repository author. See [Authorship and non-mathematician design premise of Minilab](../context/authorship-and-non-mathematician-design-premise-of.md). Six surviving candidates from `bench-plain-1` underwent follow-up triage on 8 December 2026: three remained open conjectures and three were discarded.

## Open conjectures

### g-79e092ab: expected top eigenvalue of a randomly signed graph versus matching polynomial root

Record: `runs/bench-plain-1/records/bench-plain-1.g-79e092ab79579cc1-sfebd24.json` (`graphs-spectral` and `random-matrices`).

Statement: Let $G$ be a finite simple graph with at least one edge. Let $\mu(G)$ be the largest real root of its matching polynomial $m_G(x) = \sum_{k \ge 0} (-1)^k m_k(G) x^{n-2k}$. Let $A_s$ be the signed adjacency matrix of $G$ under a uniform random signing $s \in \{-1, +1\}^{E(G)}$. Then $\mathbb{E}_s[\lambda_{\max}(A_s)] \ge \frac{\sqrt{3}}{2}\mu(G)$. Equality holds when the edge set of $G$ is a single triangle $C_3$, where $\mathbb{E}_s[\lambda_{\max}(A_s)] = 3/2$ and $\mu(C_3) = \sqrt{3}$.

Known context: Godsil and Gutman (1981) show that $\mathbb{E}_s[\det(xI - A_s)] = m_G(x)$. Marcus, Spielman, and Srivastava (2015) show via interlacing families that signings exist with $\lambda_{\max}(A_s) \ge \mu(G)$ and $\lambda_{\max}(A_s) \le \mu(G)$. Their result does not bound the uniform average from below. Combining $\lambda_{\max}(A_s) \ge \sqrt{\Delta}$ with Heilmann and Lieb's bound $\mu(G) \le 2\sqrt{\Delta - 1}$ gives only the constant $1/2$.

Verification: Exhaustive exact switching-class evaluation over all 994 connected simple graphs on $3 \le n \le 7$ vertices confirms the inequality with unique minimum $\sqrt{3}/2 \approx 0.866025$ at $C_3$. The next smallest ratios occur at the sun graph ($C_3$ with 3 pendant edges, $n = 6$, ratio $0.921067$) and $C_4$ ($\cos(\pi/8) \approx 0.923880$). Checks on 19 structured graph families up to $n = 14$ (Petersen, Heawood, $Q_3$, icosahedron, line graphs, Mycielski, prisms, and complete multipartite graphs) exceed $\sqrt{3}/2$. Complete graphs $K_n$ up to $n = 80$ also stay above $\sqrt{3}/2$, and their ratio crosses $1$ near $n = 40$.

Formalisation note: No Lean proof exists yet. The raw formaliser file included `hn_upper : n <= 6` from the test instance family. The standalone statement in [g_79e092ab_signed_matching_root.lean](../../lean/conjectures/bench_plain_1/g_79e092ab_signed_matching_root.lean) removes that bound, rewrites the graph predicate on `SimpleGraph (Fin n)`, and ends with `sorry`.

### g-bdcbaf0c: no spurious local minima for the von Mises kernel energy on the circle

Record: `runs/bench-plain-1/records/bench-plain-1.g-bdcbaf0c3431e200.json` (`gradient-flows` and `kernels`).

Statement: Fix $\kappa > 0$ and an integer $n \ge 2$. Let $k(\theta) = \exp(\kappa \cos\theta)$ on $S^1 = \mathbb{R}/2\pi\mathbb{Z}$, and define $E(\theta) = \frac{1}{n^2} \sum_{i,j=1}^n k(\theta_i - \theta_j)$ on $(S^1)^n$. Part (a): every local minimiser of $E$ on $(S^1)^n$ (including configurations with coincident points) is a rotation of an equispaced configuration. Part (b): at an equispaced configuration, the Hessian is strictly positive definite orthogonal to $(1, \dots, 1)$. Equivalently, $S_r - S_0 > 0$ for every $1 \le r \le n - 1$, where $S_r = \sum_{m \equiv r \pmod n} m^2 I_m(\kappa)$ and $I_m$ are modified Bessel functions. Part (c): under Euclidean gradient flow $\dot{\theta} = -\nabla E(\theta)$, initial points not converging to an equispaced configuration form a Lebesgue-null set.

Known context: Global optimality of equispaced configurations follows from universal optimality on $S^1$ (Cohn and Kumar, 2007). This applies because $e^{\kappa \cos\theta} = e^\kappa e^{-\kappa d^2/2}$ is completely monotone in squared chordal distance $d^2 = 2 - 2\cos\theta$, and implies $S_r - S_0 \ge 0$. Absence of spurious local minima on $S^1$ is classical for convex repulsive potentials on $(0, 2\pi)$ (Harvey Cohn, 1960) and proved for singular Coulomb and Riesz MMD flows (Boufadène and Vialard, 2024). By contrast, $e^{\kappa \cos\theta}$ is concave for $|\theta| < \theta_c(\kappa)$, where $\cos\theta_c = \kappa \sin^2\theta_c$ and $\theta_c \to \pi/2$ as $\kappa \to 0^+$. Convexity arguments therefore do not apply.

Verification: The benchmark falsifier tested only Part (b). Follow-up L-BFGS-B and projected Newton refinement (to $\|\nabla E\| < 10^{-10}$) from random and clustered starts found zero genuine spurious local minima. These checks covered $n \in \{4, 5, 6, 7, 8, 9, 10, 12, 15, 20\}$ and $\kappa \in \{0.1, 0.5, 1, 2, 5, 10, 30, 100, 500\}$. Forty optimisation trials per $n \in \{5, 6, 7, 8, 9, 10\}$ in the small-$\kappa$ hierarchical limit also found zero spurious local minima. Scaled Bessel (`ive`) checks up to $n = 100$ in the regime $\kappa = \alpha n^2 / (4\pi^2)$ confirm $S_r - S_0 > 0$ strictly, with smallest relative margin $3.8 \times 10^{-3}$.

Formalisation note: No Lean proof exists yet. The standalone Lean 4 statement (ending with `sorry`) is in [g_bdcbaf0c_von_mises_circle.lean](../../lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_circle.lean).

### g-dfc93d92: universal variance bound for the top eigenvalue of a randomly signed graph

Record: `runs/bench-plain-1/records/bench-plain-1.g-dfc93d92292b4faf-s3d03e2.json` (`graphs-spectral` and `random-matrices`).

Statement: Determine $\sup_G \mathrm{Var}_s(\lambda_{\max}(A_s))$ over all finite simple graphs $G$ with at least one edge under uniform random edge signings $s \in \{-1, +1\}^{E(G)}$. The conjecture claims that $\mathrm{Var}_s(\lambda_{\max}(A_s)) \le 1/2$ for every such graph $G$, without claiming sharpness for $1/2$.

Known context and obstructions: Standard Efron-Stein combined with convexity gives $\mathrm{Var}_s(\lambda_{\max}(A_s)) \le 4(1 - 1/n)$. Even the exact Efron-Stein bound $\frac{1}{2}\sum_e \mathbb{E}[(f(s) - f(s^{\oplus e}))_+^2]$ evaluates to $3/4 > 1/2$ on a single triangle $C_3$ with zero slack. Gaussian Poincaré gives $\le 2(1 - 1/n)$. For i.i.d. $\mathcal{N}(0, 1)$ edge weights, $\mathrm{Var}(\lambda_{\max}(A_g))$ already exceeds $1/2$ on $K_4$ ($0.508$), $K_6$ ($0.523$), and $K_{10}$ ($0.507$). Neither Efron-Stein nor Gaussian comparison can therefore prove $1/2$. Asymptotically, dense Wigner matrices exhibit $O(n^{-1/3})$ superconcentration (Tao and Vu, 2013; Chatterjee, 2014).

Verification: Exhaustive exact evaluation over all connected simple graphs on $n \le 7$ peaks at $K_4$ ($0.260449$). Monte Carlo evaluation of $K_n$ up to $n = 80$ peaks between $n = 20$ and $n = 30$ near $0.298$ before decaying ($K_{60} \approx 0.269$, $K_{80} \approx 0.265$). Structured families (complete bipartite and tripartite, Erdős-Rényi, split, hypercube, clique-with-star, and disjoint-clique graphs) never exceeded $0.30$. Monte Carlo hill-climbing up to $n = 24$ also stayed below $0.30$.

Formalisation note: No Lean proof exists yet. The raw formaliser output omitted `noncomputable` on `lambdaMax`, `signingAverage`, and `signingVariance`. The standalone statement in [g_dfc93d92_signed_variance.lean](../../lean/conjectures/bench_plain_1/g_dfc93d92_signed_variance.lean) adds `noncomputable` so it type-checks without `Minilab.Guard`, and ends with `sorry`.

## Discarded candidates

### g-0e791b3d: convex Poincaré constant on the discrete cube (disproved)

Record: `runs/bench-plain-1/records/bench-plain-1.g-0e791b3db47d96ea.json` (`optimisation` and `probability`).

Claimed bound: $\mathrm{Var}\, f(X) \le (5 - 2\sqrt{2})/8 \approx 0.271447$ for convex Euclidean $1$-Lipschitz $f: \mathbb{R}^n \to \mathbb{R}$ and uniform $X \in \{0, 1\}^n$.

Counterexample at $n = 3$: Take $f(x) = \max\big((x_1+x_2)/\sqrt{2}, (x_1+x_3)/\sqrt{2}, (x_2+x_3)/\sqrt{2}, (x_1+x_2+x_3)/\sqrt{3}\big)$. This function is convex and $1$-Lipschitz on $\mathbb{R}^3$. Its exact variance on $\{0, 1\}^3$ is $21/16 - ((9/\sqrt{2} + \sqrt{3})/8)^2 \approx 0.288353 > 0.271447$.

True sharp constant: The sharp constant over all $n \ge 1$ is $1/2$. Efron-Stein plus convexity gives $\mathrm{Var}\, f(X) \le \frac{1}{2}\mathbb{E}[\|\nabla f(X)\|_2^2] \le 1/2$. The family $f_n(x) = \max_{|S|=k_n} (\sum_{i \in S} x_i)/\sqrt{k_n}$ with $k_n = \lfloor n/2 + n^{3/4} \rfloor$ approaches $1/2$ as $n \to \infty$.

Pipeline note: The codex falsifier wrote this $n = 3$ construction in its reformulation comments, but all three reformulations failed Pydantic validation on `Fraction` lists.

### g-771ea8b7: dimension-free Gaussian-smoothing Hessian contraction on the torus (disproved)

Record: `runs/bench-plain-1/records/bench-plain-1.g-771ea8b70a74dbca-sb83ca7-s55d991.json` (`optimisation` and `probability`).

Claimed bound: $\|\nabla^2 g_\sigma(x)\|_{\mathrm{op}} \le A \cdot S(\sigma)$ on $\mathbb{T}^d$, matching the 1D square-wave constant $S(\sigma) = \frac{4}{\pi}\sum_{j=0}^\infty \frac{(-1)^j}{2j+1} e^{-(2j+1)^2\sigma^2/2}$.

Counterexample at $d = 2$ and $\sigma = 0.85$ ($S(0.85) = 0.87079412$): Symmetric even trigonometric polynomials optimised via ADMM along $v = (1, 1)/\sqrt{2}$ produce off-diagonal shear exceeding $S(\sigma)$. Evaluation on a $2048 \times 2048$ grid with a continuous Taylor and Bernstein bound $A_{\mathrm{true}} \le A_{\mathrm{grid}} / (1 - 2(\pi K / 2048)^2)$ certifies the counterexample. The certified ratio is at least $0.87374623$ at $K = 14$ and at least $0.87776125$ at $K = 20$. Preconditioned Airy-stress dual bounds place the 2D optimum roughly $2\%$ above $S(\sigma)$ for intermediate $\sigma$ (for example near $0.919$ against $S(0.8) = 0.9008$).

Pipeline note: The instance family drew random uniform Fourier coefficients with $K \le 3$. The violation appears only with structured off-diagonal shear and $K \ge 14$.

### g-17356e4c: Rademacher Hanson-Wright with Gaussian constants (true, elementary)

Record: `runs/bench-plain-1/records/bench-plain-1.g-17356e4c221a8932-se20fea.json` (`hd-statistics` and `probability`).

Claimed bound: $\mathbb{P}(\varepsilon^T A \varepsilon \ge t) \le \exp(-t^2 / (4\|A\|_F^2 + 4\|A\|_{\mathrm{op}} t))$ for nonzero symmetric zero-diagonal $A$, uniform $\varepsilon \in \{-1, +1\}^n$, and $t > 0$.

Proof: Because $A_{kk} = 0$, the quadratic form $x^T A x$ is affine in each coordinate $x_k$. Coordinate-wise Gaussian replacement via $\cosh(u) \le e^{u^2/2}$ and Tonelli's theorem gives $\mathbb{E}[e^{s \varepsilon^T A \varepsilon}] \le \mathbb{E}[e^{s g^T A g}]$ for all $s \in \mathbb{R}$. Applying Lemma 1 of Laurent and Massart (2000) with $\mathrm{tr}(A) = 0$ yields $\log \mathbb{E}[e^{s g^T A g}] \le s^2 \|A\|_F^2 / (1 - 2s\|A\|_{\mathrm{op}})$ for $0 < s < 1/(2\|A\|_{\mathrm{op}})$. Substituting $s = t / (2\|A\|_F^2 + 2\|A\|_{\mathrm{op}} t)$ into the Chernoff bound gives the exact claimed exponent. This short proof applies to any independent $1$-sub-Gaussian coordinates and slightly tightens the diagonal-free constants $c_1 = 2, c_2 = 1$ in Ziemann (arXiv:2509.00881).