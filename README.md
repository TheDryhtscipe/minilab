# Minilab

Minilab is a filter-first search loop for cross-domain machine learning mathematics. It pairs two mathematical domains, asks language models to propose conjectures, and runs each conjecture through Python and Lean 4 filters. Only surviving conjectures, proved non-trivial results, and certified kills with tested mechanisms reach the human review queue. The underlying notion is that simply telling LLMs to "think" about two different subjects can produce "ideas" at the intersections of those two concept. There is no claim here that these are actually "ideas" in the strongest sense, but novelty has already emerged from the approach.

Minilab is an experimental research tool. It is currently under evaluation on a blinded retrodiction benchmark before any scale-up. Note that while it does not require substantial steer on prompting to produce "ideas", it does require some steer for followup if you want to actually prove anything you find. The harness will be added to as experimentation proceeds on that front.

## Authorship and scope

Minilab tests two things: whether language models propose novel cross-domain conjectures from domain-pair prompting and automated filters, and whether a non-mathematician can build that pipeline. The repository author is a machine learning enthusiast, has dyscalculia, and has no formal mathematics background. The author built the software harness and filter architecture without steering the mathematical content.

All conjectures, Python encodings, literature checks, Lean 4 formalisations, and follow-up triage outputs come from the models and verification scripts rather than from the author. See [Authorship and non-mathematician design premise of Minilab](docs/context/authorship-and-non-mathematician-design-premise-of.md).

## Core principles

- Code and Lean 4 decide verdicts, while language models propose conjectures and write encodings.
- Every kill requires a certificate recomputed from library code on two independent encodings. Every survival requires a search coverage report.
- A model family never checks its own work.
- Every model call runs in an empty temporary working directory with file tools, web tools, and MCP disabled.
- Untrusted model code never runs in the host process. Python encodings run under `bwrap` and a systemd user scope; Lean checks run under `bwrap` with code generation disabled by `Minilab.Guard`.

## Domains

Minilab selects pairs from ten domains defined in `src/minilab/scheduler.py`, giving 45 unordered pairs:

- `optimisation`: convex and nonconvex optimisation
- `information-theory`: information theory
- `probability`: probability and concentration
- `hd-statistics`: high-dimensional statistics
- `random-matrices`: random matrices and linear algebra
- `optimal-transport`: optimal transport
- `kernels`: kernels and approximation theory
- `gradient-flows`: gradient flows and dynamical systems
- `information-geometry`: information geometry
- `graphs-spectral`: graph theory and spectral methods

## Pipeline stages

Each conjecture is stored as a JSON record under `runs/<run_id>/records/`. Each stage reads the record and appends its own fields without editing earlier stages.

1. Pair scheduler (`src/minilab/scheduler.py`): picks domain pairs from `state/pairs.json`, weighted toward less visited pairs, or reads an explicit JSON pair list.
2. Generator (`src/minilab/generate/`): proposes conjectures with explicit assumptions, a domain of validity, and a finite family of test instances. Supports `plain` mode (one prompt) and `structured` mode (elicit, abstract, cross). Claims without a finite test family get status `untestable`.
3. Encoding (`src/minilab/encoding/`): two different model families write independent Python encodings of the conjecture. A script compares margins and predicates on shared random samples. Disagreement sets status `ambiguous` and creates a sharpened child record.
4. Falsifier (`src/minilab/falsify/`, `src/minilab/certify/`): searches for counterexamples, optionally reformulating the parametrisation. A `killed` verdict requires a library-checked certificate confirmed on both encodings at repeated higher precision. Supported certificates are exact rational, `python-flint` interval enclosure, and primal and dual bounds. Kills can carry a tested structural mechanism.
5. Known-result filter (`src/minilab/literature/`): searches Loogle, the arXiv API, and MathOverflow (Stack Exchange API) with an optional submission date cap. Downloaded arXiv PDFs convert locally through sandboxed `pdftotext`.
6. Formaliser (`src/minilab/formalise/`): translates the conjecture into Lean 4 and runs a vacuity check. It also runs a cross-family English round-trip translation and audits extra hypotheses.
7. Triviality screen (`src/minilab/screen/`): tests `exact?`, `aesop`, `simp`, `positivity`, and `nlinarith` before spending prover budget. It also runs local model, frontier model, and corollary checks.
8. Prover loop (`src/minilab/prove/`, `src/minilab/lean/comparator.py`): attempts Lean 4 proofs with compiler feedback under per-record attempt and token caps. Accepted proofs undergo kernel-level verification with `lake comparator`.
9. Scorer and human queue (`src/minilab/score.py`, `src/minilab/queue.py`): ranks queued items by triviality near misses and lexical statement-to-proof compression.

## Model families

Default families in `src/minilab/run.py`:

| Family | Default model | Role | Backend |
|---|---|---|---|
| `claude` | `claude-opus-5-5` | Generator, frontier prover, encoder | `claude -p` |
| `codex` | `gpt-6.2-astra` | Checker, second encoder | `codex exec` |
| `local` | `qwen3.5:4b` | Triviality screen | Ollama HTTP API |

In the automated CLI harness (`minilab run` and `minilab resume`), Gemini is retired (`minilab-fb5ed0`) and refused for automated model calls. Launching headless Antigravity CLI calls from another harness risks account bans. Saved manifests and records that name Gemini still load.

Outside the automated pipeline, interactive Antigravity sessions use Gemini Carbon and Gemini Neon directly for postulation, follow-up proof work, and cross-family refereeing. No other harness ever launches those sessions.

## Requirements

- Linux with `bwrap` (bubblewrap) and systemd user scopes (`systemd-run --user`).
- Python 3.13 or newer and `uv`.
- Lean 4 toolchain `leanprover/lean4:v4.37.0-rc1` (`elan`, `lake`) and `lake comparator`.
- `pdftotext` (Poppler) for local arXiv PDF conversion.
- Model tools matching `--families`: `claude`, `codex`, and a running Ollama server.
- Optional: a MuninnDB MCP endpoint (`MUNINN_MCP_TOKEN` or `~/.muninn/mcp.token`) for cross-run memory (`pair` or `all` policies) and finished-record sync.

## Setup and checks

Install Python dependencies and build the Lean guard module:

```bash
uv sync
cd lean && lake exe cache get && lake build
```

Run the offline test suite and static checks:

```bash
uv run pytest
uv run pyright
uv run ruff check
```

`uv run pytest` skips `@pytest.mark.live` tests by default and runs with four `pytest-xdist` workers. `uv run pyright` runs in strict mode on `src/` and `tests/`. `uv run ruff check` enforces linting rules and bans `typing.Any`.

Verify model isolation before benchmark runs:

```bash
uv run python scripts/probe_isolation.py
```

## CLI reference

Every command accepts `--root PATH` to set the directory holding `runs/` and `state/` (default: the current directory).

### Start a run

```bash
uv run minilab run --mode <plain|structured> --budget-tokens-per-pair <N> [OPTIONS]
```

Options:

- `--mode`: generation mode, `plain` or `structured` (required).
- `--budget-tokens-per-pair`: total input and output tokens allowed per pair across all calls (required).
- `--pairs`: `auto` or a JSON file of `[domain, domain]` lists (default: `auto`).
- `--pair-count`: number of pairs picked when `--pairs` is `auto` (default: `1`).
- `--memory`: MuninnDB read policy, `blind`, `pair`, or `all` (default: `blind`).
- `--memory-before`: ISO timestamp capping memory reads (requires `pair` or `all`).
- `--literature-before`: `YYYY-MM-DD` submission date cap for arXiv and MathOverflow.
- `--families`: comma-separated model families (default: `claude,codex,local`).
- `--conjectures-per-family`: conjectures requested per generating family per pair (default: `4`).
- `--run-id`: explicit run identifier (default: `<mode>-YYYYMMDD-HHMMSS`).
- `--seed`: seed for pair selection and falsifier search (default: `0`).
- `--benchmark`: require benchmark blinding rules (`blind` memory, literature cap on or before `2026-06-30`, at most 8 pairs, and isolated families).

Exit codes: `0` when finished, `1` on configuration or lock error, `2` when stopped early or waiting for resume.

### Resume a run

```bash
uv run minilab resume <run_id> [--root PATH]
```

Continues from each record's last written stage.

### Inspect and review the human queue

```bash
uv run minilab queue <run_id> [--root PATH]
uv run minilab review <record_id> --verdict <interesting|not-interesting|known> [--note TEXT] [--root PATH]
```

`minilab queue` displays ranked items and starts review timing. `minilab review` stores the verdict on the record and logs review minutes to the ledger.

### Print a cost report

```bash
uv run minilab report <run_id> [--root PATH]
```

Reports total tokens, machine hours, review hours, tokens and hours per reviewed survivor, and per-family shares.

## Preliminary results: bench-plain-1

Six surviving candidates from run `bench-plain-1` underwent follow-up mathematical and numerical triage on 8 December 2026. Three remained open conjectures, two were disproved (`g-0e791b3d` and `g-771ea8b7`), and one is true by a five-line elementary proof (`g-17356e4c`).

- `g-79e092ab` (`graphs-spectral` and `random-matrices`): For every finite simple graph $G$ with at least one edge, $\mathbb{E}_s[\lambda_{\max}(A_s)] \ge \frac{\sqrt{3}}{2}\mu(G)$ under uniform random edge signings, with equality at $C_3$. Unproved Lean 4 statement (`sorry`): [g_79e092ab_signed_matching_root.lean](lean/conjectures/bench_plain_1/g_79e092ab_signed_matching_root.lean).
- `g-bdcbaf0c` (`gradient-flows` and `kernels`): For the von Mises energy on $(S^1)^n$ ($\kappa > 0$, $n \ge 2$), the claim has three parts: (a) all local minimisers are equispaced; (b) the transverse Hessian at an equispaced configuration is strictly positive definite, that is $S_r - S_0 > 0$; (c) gradient flow converges to an equispaced configuration for almost every initial point. Cohn and Kumar (2007) give global optimality, while short-range concavity near zero blocks convex-potential proofs. For a non-expert overview, see [Explaining the von Mises circle energy results (g-bdcbaf0c)](docs/context/explaining-the-von-mises-circle-energy-results-_g-.md). For formal statements, thresholds, and reproduction commands, see [Von Mises circle energy (g-bdcbaf0c): proved results, verification, and open problem](docs/reference/von-mises-circle-energy-_g-bdcbaf0c__-proved-resul.md) (beads `minilab-55285a` and `minilab-6b6d72`):
  - Part (b) is true and formally proved in Lean 4 without `sorry` for every $\kappa > 0$, $n \ge 2$, and $1 \le r \le n - 1$ (`modeSum_sub_modeSum_zero_pos_all` in [g_bdcbaf0c_von_mises_part_b.lean](lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_part_b.lean)). The proof stitches Regime A ($\cos(2\pi/n) < \kappa \sin^2(2\pi/n)$, covering $n \le 4$ and $\kappa > n^2/32$) with Regime B ($n \ge 5$, $\kappa \le n^2/32$) via Bessel recurrence, the Turán inequality, and discrete convexity of $m^2 I_m(\kappa)$. Both files share definitions via [g_bdcbaf0c_von_mises_defs.lean](lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_defs.lean).
  - Parts (a) and (c) follow from property P2: every critical point with a positive semidefinite Hessian is equispaced up to rotation and relabelling. P2 is proved on paper for $n \in \{2, 3, 4\}$, certified in Arb ball arithmetic for $n = 5$ at every $\kappa > 0$ ($\kappa \ge 0.345$ in PR #52, and $0 < \kappa \le 0.345$ in [von_mises_p2_n5_small_kappa_certificate.py](scripts/prove_or_kill/von_mises_p2_n5_small_kappa_certificate.py)), and certified in Arb ball arithmetic for $n = 6$ at every $\kappa > 0$ ($\kappa \ge 0.67$ in PR #52, and $0 < \kappa \le 0.67$ in [von_mises_p2_n6_small_kappa_certificate.py](scripts/prove_or_kill/von_mises_p2_n6_small_kappa_certificate.py)). For every $n \ge 3$, the sharpened bidirectional Clump-Marching Theorem proves P2 whenever $\kappa \ge \kappa_{\text{high}}^{\text{sharp}}(n) = \frac{n^2}{11}(\ln 2 + \lfloor n/2 \rfloor \ln(\frac{3}{2}(n - 1))) + \frac{3}{4} n^2$ (improving the earlier $\kappa_{\text{high}}(n)$ by $2.6\times$ at $n = 7$, from $177.4$ to $69.2$, and $7.3\times$ asymptotically; verified in 300-bit Arb for $n \le 60$ alongside the all-$n \ge 3$ analytic tail and monotonicity bounds in [von_mises_general_n_checks.py](scripts/prove_or_kill/von_mises_general_n_checks.py)). A Lean 4 force-balance cut proof ([g_bdcbaf0c_von_mises_clump.lean](lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_clump.lean), [g_bdcbaf0c_von_mises_clump_threshold.lean](lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_clump_threshold.lean)) now proves P3, C, P2, and Part (a) for every $n \ge 3$ and $\kappa > 0$ satisfying $(n - 2)(\kappa + 1) \le \exp(\kappa(1 - \cos(\pi/n)))$. This condition holds for $\kappa \ge \frac{8}{9} n^2 \ln n$ and for $\kappa \ge \kappa_{\text{high}}^{\text{sharp}}(n)$ (lowering the general-$n$ threshold from $O(n^3 \ln n)$ to $O(n^2 \ln n)$, and down to $\kappa \approx 57.31$ at $n = 7$).
  - The remaining open case for P2, (a), and (c) is $n \ge 7$ below the $(n - 2)(\kappa + 1) \le \exp(\kappa(1 - \cos(\pi/n)))$ threshold (for example, $0 < \kappa < 57.31$ at $n = 7$). Across $n \in \{17, 20, 25, 30\}$ ($\kappa \in \{0.05, 0.2, 0.5, 1.0\}$) and $n \in \{7, 8\}$ ($\kappa \in \{0.05, 0.2, 1.0, 5.0, 20.0\}$), 300-bit Arb searches over 240 critical points found no counterexample.
  - A model from a second family (Claude) refereed the Lean 4 Part (b) proof, the $n = 5$ certificate, and the earlier Clump-Marching Theorem on 9 December 2026 (DOCA doc-j7t, section 6): Part (b) and $n = 5$ hold, and the minor $n = 3$ monotonicity and printout gaps in Clump-Marching are now closed in [von_mises_general_n_checks.py](scripts/prove_or_kill/von_mises_general_n_checks.py). Claude also refereed the $n = 6$ small-$\kappa$ certificate and the sharpened bidirectional Clump-Marching bound, which a Gemini model wrote (DOCA doc-cn8, section 6). It found two defects: the derivative remainder bound for $\psi_2$ in the $n = 6$ certificate was too small, and the $n = 3$ shift bound used $1/\cos\delta$ where that bound does not hold. Both are fixed, and every certificate still proves with the same box counts. With the fixes, both results hold. On 15 December 2026, Gemini refereed the Lean 4 force-balance cut modules (PR #71, DOCA doc-5wc) and verified the build, standard axioms, and kernel replay with no defects.
  - In [g_bdcbaf0c_von_mises_circle.lean](lean/conjectures/bench_plain_1/g_bdcbaf0c_von_mises_circle.lean), `conjecture` discharges Part (b) directly via `modeSum_sub_modeSum_zero_pos_all` and leaves `sorry` on Parts (a) and (c). [von_mises_circle_checks.py](scripts/prove_or_kill/von_mises_circle_checks.py) and [von_mises_general_n_checks.py](scripts/prove_or_kill/von_mises_general_n_checks.py) rerun the numerical checks.
- `g-dfc93d92` (`graphs-spectral` and `random-matrices`): Over all finite simple graphs $G$ with at least one edge, $\sup_G \mathrm{Var}_s(\lambda_{\max}(A_s)) \le 1/2$, with observed values peaking near $0.298$ around $K_{20}$ to $K_{30}$. Both exact Efron-Stein ($3/4$ on $C_3$) and Gaussian comparison ($0.523$ on $K_6$) fail to reach $1/2$. Unproved Lean 4 statement (`sorry`): [g_dfc93d92_signed_variance.lean](lean/conjectures/bench_plain_1/g_dfc93d92_signed_variance.lean).

Full statements, verification details, counterexamples, Lean formalisation fixes, and the five-line proof are in [Bench-plain-1 conjecture triage](docs/reference/bench-plain-1-conjecture-triage_-open-conjectures-.md).

## Repository layout

- `src/minilab/`: Python package containing pipeline stages, model adapter, sandbox, Lean runner, and CLI.
- `lean/`: Lean 4 project containing `Minilab/Guard.lean`, pinned Mathlib (`v4.37.0-rc1`), and standalone conjecture statements under `lean/conjectures/`.
- `tests/`: Automated tests and pilot validation fixtures.
- `scripts/`: Live isolation probe (`probe_isolation.py`) and helper scripts.
- `docs/`: Point-in-time design decisions and build plan exported from DOCA.
- `runs/`: Local per-run manifests, records, cost ledgers, and driver logs (gitignored except dated isolation probe reports under `runs/probes/`).

## Documentation

The full design and build plan live in DOCA and are mirrored as point-in-time documents under `docs/`:

- [Minilab design](docs/decisions/minilab-design_-a-filter-first-search-loop-for-cro.md)
- [Minilab build plan](docs/guides/minilab-build-plan.md)
- [Authorship and non-mathematician design premise of Minilab](docs/context/authorship-and-non-mathematician-design-premise-of.md)
- [Bench-plain-1 conjecture triage](docs/reference/bench-plain-1-conjecture-triage_-open-conjectures-.md)
- [Von Mises circle energy (`g-bdcbaf0c`): proved results, verification, and open problem](docs/reference/von-mises-circle-energy-_g-bdcbaf0c__-proved-resul.md)
- [Explaining the von Mises circle energy results (`g-bdcbaf0c`)](docs/context/explaining-the-von-mises-circle-energy-results-_g-.md)

## Licence

Minilab is licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
