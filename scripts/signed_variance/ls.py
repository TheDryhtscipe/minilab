"""Annealing search for graphs maximising Monte Carlo eigenvalue variance; writes ls.pkl.

Run: uv run --no-project --with numpy python ls.py
"""

from __future__ import annotations

import pickle
from multiprocessing import Pool

import numpy as np
import numpy.typing as npt


def run(
    args: tuple[int, int, int],
) -> tuple[float, float, int, int, npt.NDArray[np.float64]]:
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    N = 1500
    R = rng.choice([-1.0, 1.0], size=(N, n, n))
    R = np.triu(R, 1)
    R = R + R.transpose(0, 2, 1)

    def f(A: npt.NDArray[np.float64]) -> float:
        return float(np.linalg.eigvalsh(R * A)[:, -1].var())

    A = np.triu((rng.random((n, n)) < rng.uniform(0.3, 1)).astype(float), 1)
    A = A + A.T
    cur = f(A)
    best = (cur, A.copy())
    T = 0.01
    for _ in range(steps):
        B = A.copy()
        for _ in range(rng.integers(1, 4)):
            i, j = rng.choice(n, 2, replace=False)
            B[i, j] = B[j, i] = 1 - B[i, j]
        v = f(B)
        if v > cur or rng.random() < np.exp((v - cur) / T):
            A, cur = B, v
        if cur > best[0]:
            best = (cur, A.copy())
        T *= 0.998
    # re-evaluate with fresh signs
    R2 = np.random.default_rng(seed + 999).choice([-1.0, 1.0], size=(20000, n, n))
    R2 = np.triu(R2, 1)
    R2 = R2 + R2.transpose(0, 2, 1)
    fresh = np.linalg.eigvalsh(R2 * best[1])[:, -1].var()
    return best[0], fresh, n, int(best[1].sum() // 2), best[1]


if __name__ == "__main__":
    jobs = [(n, s, 1500) for n in [6, 8, 10, 12, 16, 20, 24] for s in range(2)]
    with Pool(14) as P:
        out = P.map(run, jobs)
    out.sort(key=lambda r: -r[1])
    pickle.dump(out, open("ls.pkl", "wb"))
    for r in out:
        print(round(r[0], 4), round(r[1], 4), r[2], r[3])
