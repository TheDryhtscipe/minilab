"""Monte Carlo top-eigenvalue variance for dense graphs in graphs9.pkl; writes dense9.pkl.

Run: uv run --no-project --with numpy python dense9.py
"""

from __future__ import annotations

import pickle
from multiprocessing import Pool

import numpy as np


def mc(e: list[tuple[int, int]]) -> tuple[float, list[tuple[int, int]]]:
    n = 9
    A = np.zeros((n, n))
    for u, v in e:
        A[u, v] = A[v, u] = 1
    rng = np.random.default_rng(len(e) * 7919 + hash(tuple(e)) % 100000)
    S = rng.choice([-1.0, 1.0], size=(4000, n, n))
    S = np.triu(S, 1)
    S = (S + S.transpose(0, 2, 1)) * A
    return float(np.linalg.eigvalsh(S)[:, -1].var()), e


if __name__ == "__main__":
    gs = [g for g in pickle.load(open("graphs9.pkl", "rb")) if len(g) > 24]
    print(len(gs))
    with Pool(14) as P:
        out = P.map(mc, gs, chunksize=50)
    out.sort(key=lambda r: -r[0])
    for r in out[:8]:
        print(round(r[0], 4), len(r[1]))
    pickle.dump(out, open("dense9.pkl", "wb"))
