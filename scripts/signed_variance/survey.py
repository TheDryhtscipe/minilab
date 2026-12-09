"""Monte Carlo survey of top-eigenvalue variance over graph families; prints the top 25.

Run: uv run --no-project --with numpy python survey.py
"""

from __future__ import annotations

import numpy as np
import numpy.typing as npt

rng = np.random.default_rng(2)


def mcvar(A: npt.NDArray[np.float64], N: int = 6000) -> float:
    n = len(A)
    iu = np.triu_indices(n, 1)
    out = []
    for _ in range(0, N, 1000):
        S = np.zeros((1000, n, n))
        vals = rng.choice([-1.0, 1.0], size=(1000, len(iu[0]))) * A[iu]
        S[:, iu[0], iu[1]] = vals
        S = S + S.transpose(0, 2, 1)
        out.append(np.linalg.eigvalsh(S)[:, -1])
    return float(np.concatenate(out).var())


res: list[tuple[float, str]] = []
for n in [12, 20, 30, 40]:
    for p in [0.3, 0.5, 0.7, 0.85, 0.95]:
        for _ in range(2):
            A = np.triu((rng.random((n, n)) < p).astype(float), 1)
            A = A + A.T
            res.append((mcvar(A), f"G({n},{p})"))
for a, b in [(2, 20), (3, 20), (5, 20), (10, 10), (15, 15), (20, 20), (5, 40), (10, 30)]:
    A = np.zeros((a + b, a + b))
    A[:a, a:] = 1
    A = A + A.T
    res.append((mcvar(A), f"K{a},{b}"))
for n in [16, 24, 30, 40]:
    A = 1 - np.eye(n)
    for i in range(0, n, 2):
        A[i, i + 1] = A[i + 1, i] = 0
    res.append((mcvar(A), f"K{n}-PM"))
    for k in [2, 3, 4, 6]:
        A = 1 - np.eye(n)
        g = np.arange(n) % k
        A[g[:, None] == g[None, :]] = 0
        res.append((mcvar(A), f"K_{k}x{n // k}"))
res.sort(reverse=True)
for r in res[:25]:
    print(round(r[0], 4), r[1])
