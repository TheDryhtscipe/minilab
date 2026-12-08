"""Exact variance of the max of t independent eigenvalue samples; needs atlas.pkl.

Run: uv run --no-project --with numpy --with networkx python union.py
"""

from __future__ import annotations

import pickle

import networkx as nx
import numpy as np
import numpy.typing as npt

res = pickle.load(open("atlas.pkl", "rb"))
# connected only
conn = []
for v, n, e, lam in res:
    G = nx.Graph(e)
    if nx.is_connected(G):
        conn.append((v, n, e, np.sort(lam)))


def maxdist(dists: list[npt.NDArray[np.float64]]) -> float:
    # exact distribution of max of independent discrete uniform-weight samples
    vals = np.unique(np.round(np.concatenate(dists), 12))
    F = np.ones(len(vals))
    for d in dists:
        F *= np.searchsorted(np.round(d, 12), vals, side="right") / len(d)
    p = np.diff(np.concatenate([[0], F]))
    m = (p * vals).sum()
    return float((p * vals**2).sum() - m * m)


best = []
for _, n, e, lam in conn:
    for t in range(1, 40):
        best.append((maxdist([lam] * t), t, n, e))
best.sort(key=lambda r: -r[0])
for r in best[:10]:
    print(r)
# pairs of distinct connected graphs (top 150 by distinct shapes)
pb = []
L = conn
for i in range(len(L)):
    for j in range(i, len(L)):
        pb.append((maxdist([L[i][3], L[j][3]]), L[i][2], L[j][2]))
pb.sort(key=lambda r: -r[0])
print(pb[:5])
