"""Exact top-eigenvalue distribution over all signings of each atlas graph; writes atlas.pkl.

Run: uv run --no-project --with numpy --with networkx python atlas.py
"""

from __future__ import annotations

import pickle

import networkx as nx
import numpy as np
import numpy.typing as npt


def dist(G: nx.Graph[int]) -> npt.NDArray[np.float64]:
    n = G.number_of_nodes()
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    T = nx.minimum_spanning_tree(G)  # spanning forest if G is disconnected
    tree = set(map(frozenset, T.edges()))
    chords = [e for e in G.edges() if frozenset(e) not in tree]
    b = len(chords)
    cnt = 1 << b
    M = np.zeros((cnt, n, n))
    for u, v in T.edges():
        M[:, idx[u], idx[v]] = M[:, idx[v], idx[u]] = 1
    p = np.arange(cnt)
    for k, (u, v) in enumerate(chords):
        s = 2 * ((p >> k) & 1) - 1
        M[:, idx[u], idx[v]] = M[:, idx[v], idx[u]] = s
    return np.linalg.eigvalsh(M)[:, -1]


res = []
for G in nx.graph_atlas_g()[1:]:
    if G.number_of_edges() == 0:
        continue
    lam = dist(G)
    res.append((lam.var(), G.number_of_nodes(), sorted(G.edges()), lam))
res.sort(key=lambda r: -r[0])
for v, n, e, _ in res[:15]:
    print(round(v, 5), n, e)
pickle.dump(res, open("atlas.pkl", "wb"))
