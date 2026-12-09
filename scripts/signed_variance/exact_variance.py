"""Exact top-eigenvalue variance for each graph in graphsN.pkl; writes varN.pkl.

Run: uv run --no-project --with numpy python exact_variance.py N [MAX_EDGES]
"""

from __future__ import annotations

import pickle
import sys
from multiprocessing import Pool

import numpy as np


def var(args: tuple[int, list[tuple[int, int]]]) -> tuple[float, list[tuple[int, int]]]:
    n, edges = args
    # spanning forest via union-find
    par = list(range(n))

    def f(x: int) -> int:
        while par[x] != x:
            x = par[x]
        return x

    tree = []
    ch = []
    for u, v in edges:
        a, b = f(u), f(v)
        if a == b:
            ch.append((u, v))
        else:
            par[a] = b
            tree.append((u, v))
    b = len(ch)
    cnt = 1 << b
    s1 = 0.0
    s2 = 0.0
    CH = 1 << 14
    for st in range(0, cnt, CH):
        p = np.arange(st, min(cnt, st + CH))
        M = np.zeros((len(p), n, n))
        for u, v in tree:
            M[:, u, v] = M[:, v, u] = 1
        for k, (u, v) in enumerate(ch):
            s = 2 * ((p >> k) & 1) - 1
            M[:, u, v] = M[:, v, u] = s
        lam = np.linalg.eigvalsh(M)[:, -1]
        s1 += lam.sum()
        s2 += (lam * lam).sum()
    m = s1 / cnt
    return s2 / cnt - m * m, edges


if __name__ == "__main__":
    n = int(sys.argv[1])
    gs = pickle.load(open(f"graphs{n}.pkl", "rb"))
    maxm = int(sys.argv[2]) if len(sys.argv) > 2 else 99
    gs = [g for g in gs if len(g) <= maxm and len(g) > 0]
    gs.sort(key=len, reverse=True)
    with Pool(14) as P:
        out = list(P.imap_unordered(var, [(n, g) for g in gs], chunksize=1))
    out.sort(key=lambda r: -r[0])
    for r in out[:15]:
        print(round(r[0], 6), len(r[1]), r[1])
    pickle.dump(out, open(f"var{n}.pkl", "wb"))
