"""Rigorous (arb ball) exact variance of the largest eigenvalue over all signings of a graph.

Run: uv run --no-project --with python-flint python cert.py N EDGES_JSON N EDGES_JSON
"""

from __future__ import annotations

import json
import sys

import flint

flint.ctx.prec = 200


def lam_max(n: int, entries: list[int]) -> flint.arb:
    M = flint.fmpz_mat(n, n, entries)
    p = M.charpoly()
    roots = [r for r, mult in p.complex_roots()]
    # symmetric integer matrix: all roots real; pick the root ball with largest
    # real midpoint and check it's separated
    re = [r.real for r in roots]
    best = max(re, key=lambda x: x.mid())
    for x in re:
        if x is not best:
            assert x.upper() < best.lower(), "roots not separated"
    for r in roots:
        assert r.imag.contains(0)
    return best


def variance(n: int, edges: list[tuple[int, int]]) -> flint.arb:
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
    s1 = flint.arb(0)
    s2 = flint.arb(0)
    cnt = 1 << len(ch)
    for p in range(cnt):
        A = [0] * (n * n)
        for u, v in tree:
            A[u * n + v] = A[v * n + u] = 1
        for k, (u, v) in enumerate(ch):
            s = 1 if p >> k & 1 else -1
            A[u * n + v] = A[v * n + u] = s
        lam = lam_max(n, A)
        s1 += lam
        s2 += lam * lam
    m = s1 / cnt
    return s2 / cnt - m * m


if __name__ == "__main__":
    n = int(sys.argv[1])
    edges = json.loads(sys.argv[2])
    v = variance(n, [tuple(e) for e in edges])
    print(v.str(30, radius=True))
    print("lower", v.lower(), "upper", v.upper())
