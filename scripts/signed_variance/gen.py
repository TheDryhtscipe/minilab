"""Generate graphsN.pkl (graphs up to isomorphism, one vertex at a time).

Run: uv run --no-project --with networkx --with pynauty python gen.py N
Run with N=8 first: N>=9 extends graphs8.pkl, which must exist.
"""

from __future__ import annotations

import os
import pickle
import sys

import networkx as nx
import pynauty


def cert(n: int, edges: list[tuple[int, int]]) -> bytes:
    adj = {i: [] for i in range(n)}
    for u, v in edges:
        adj[u].append(v)
    return pynauty.certificate(pynauty.Graph(n, adjacency_dict=adj))


N = int(sys.argv[1])
prev = (
    pickle.load(open("graphs8.pkl", "rb"))
    if os.path.exists("graphs8.pkl") and N >= 9
    else [sorted(G.edges()) for G in nx.graph_atlas_g() if G.number_of_nodes() == 7]
)
for n in range(9 if N >= 9 else 8, N + 1):
    seen = {}
    for e in prev:
        for mask in range(1 << (n - 1)):
            ne = e + [(i, n - 1) for i in range(n - 1) if mask >> i & 1]
            c = cert(n, ne)
            if c not in seen:
                seen[c] = ne
    prev = list(seen.values())
    print(n, len(prev), flush=True)
    pickle.dump(prev, open(f"graphs{n}.pkl", "wb"))
