"""Generate graphsN.pkl (unlabelled simple graphs up to isomorphism, one vertex at a time).

Run: uv run python scripts/signed_variance/gen.py N
Run with N=8 first: N>=9 extends graphs8.pkl when present on disk.
"""

from __future__ import annotations

import os
import pickle
import sys
from collections.abc import Sequence
from typing import cast

type Edge = tuple[int, int]
type EdgeList = list[Edge]


def cert(n: int, edges: Sequence[Edge]) -> int:
    """Canonical upper-triangle adjacency bitmask under individualise-and-refine."""
    if n < 0:
        raise ValueError(f"n must be non-negative, got {n}")
    adj = [0] * n
    for u, v in edges:
        if u < 0 or u >= n or v < 0 or v >= n:
            raise ValueError(f"edge ({u}, {v}) out of range for n={n}")
        if u == v:
            raise ValueError(f"self-loop ({u}, {v}) is not a simple graph edge")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    if n <= 1:
        return 0

    def refine(cols: tuple[int, ...]) -> tuple[int, ...]:
        while True:
            sigs = [
                (cols[v], tuple(sorted(cols[u] for u in range(n) if (adj[v] >> u) & 1)))
                for v in range(n)
            ]
            uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
            nxt = tuple(uniq[s] for s in sigs)
            if nxt == cols:
                return cols
            cols = nxt

    def search(cols: tuple[int, ...]) -> int:
        cols = refine(cols)
        by_col: dict[int, list[int]] = {}
        for v, c in enumerate(cols):
            by_col.setdefault(c, []).append(v)
        if len(by_col) == n:
            order = [by_col[c][0] for c in sorted(by_col)]
            code = 0
            bit = 0
            for i in range(n):
                ai = adj[order[i]]
                for j in range(i + 1, n):
                    if (ai >> order[j]) & 1:
                        code |= 1 << bit
                    bit += 1
            return code
        _, cell = min((len(vs), c) for c, vs in by_col.items() if len(vs) > 1)
        vs = by_col[cell]
        # True or false twins inside the same colour cell form an automorphism orbit,
        # so branching on one representative per twin class preserves the maximum leaf code.
        reps: list[int] = []
        for v in vs:
            if not any(((adj[v] ^ adj[u]) & ~((1 << v) | (1 << u))) == 0 for u in reps):
                reps.append(v)
        next_id = max(cols) + 1
        best = -1
        for v in reps:
            branched = list(cols)
            branched[v] = next_id
            val = search(tuple(branched))
            if val > best:
                best = val
        return best

    init = tuple(adj[v].bit_count() for v in range(n))
    return search(init)


def extend_one_vertex(n: int, prev: Sequence[EdgeList]) -> list[EdgeList]:
    """Extend a complete list of (n - 1)-vertex graphs to all n-vertex graphs up to isomorphism."""
    seen: dict[int, EdgeList] = {}
    for edges in prev:
        for mask in range(1 << (n - 1)):
            extended: EdgeList = [*edges, *((i, n - 1) for i in range(n - 1) if (mask >> i) & 1)]
            code = cert(n, extended)
            if code not in seen:
                seen[code] = extended
    return list(seen.values())


def main(argv: Sequence[str] | None = None) -> None:
    args = list(sys.argv[1:] if argv is None else argv)
    if len(args) != 1:
        raise ValueError("expected one integer argument N")
    target = int(args[0])
    if target < 1:
        raise ValueError(f"N must be at least 1, got {target}")
    prev: list[EdgeList]
    if target >= 9 and os.path.exists("graphs8.pkl"):
        with open("graphs8.pkl", "rb") as handle:
            prev = cast(list[EdgeList], pickle.load(handle))
        start = 9
    else:
        prev = [[]]
        start = 2
    if target == 1:
        print(1, len(prev), flush=True)
        with open("graphs1.pkl", "wb") as handle:
            pickle.dump(prev, handle)
        return
    for n in range(start, target + 1):
        prev = extend_one_vertex(n, prev)
        if n >= 8 or n == target:
            print(n, len(prev), flush=True)
            with open(f"graphs{n}.pkl", "wb") as handle:
                pickle.dump(prev, handle)


if __name__ == "__main__":
    main()
