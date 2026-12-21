"""Descriptive sensitivity to regrouping the sixteen recorded source batches."""

import sys
from dataclasses import dataclass
from itertools import combinations
from math import fsum
from pathlib import Path
from statistics import mean

from ranks import METRICS, SEEDS, SITES, Rank, frozen, order, read, rho


@dataclass(frozen=True)
class Agreement:
    pairs: int
    rho: float
    hits: float


def agreement(scores: list[list[float]]) -> tuple[Agreement, Agreement]:
    """Compare each pair of singletons and every unordered balanced partition."""
    if len(scores) != 16:
        raise ValueError("Expected sixteen batches")
    single = list(combinations(map(order, scores), 2))

    def panel(indices: tuple[int, ...]) -> Rank:
        return order([fsum(scores[j][i] for j in indices) / 8 for i in SITES])

    def summarise(pairs: list[tuple[Rank, Rank]]) -> Agreement:
        return Agreement(
            len(pairs),
            mean(rho(a, b) for a, b in pairs),
            mean(float(a[0] == b[0]) for a, b in pairs),
        )

    # Lexicographic reversal complements subsets of size eight in a set of sixteen.
    halves = [panel(indices) for indices in combinations(range(16), 8)]
    mid = len(halves) // 2
    return summarise(single), summarise(
        list(zip(halves[:mid], halves[: mid - 1 : -1], strict=True))
    )


def run(path: Path) -> None:
    frozen(path)
    data = {(int(r["seed"]), r["panel"], int(r["batch"]), int(r["layer"])): r for r in read(path)}
    for metric in METRICS:
        results = [
            agreement(
                [[float(data[s, p, j, i][metric]) for i in SITES] for p in "AB" for j in range(8)]
            )
            for s in SEEDS
        ]
        for n, column in zip((1, 8), zip(*results, strict=True), strict=True):
            print(
                metric,
                n,
                column[0].pairs,
                mean(t.rho for t in column),
                mean(t.hits for t in column),
            )


if __name__ == "__main__":
    run(Path(sys.argv[1]) / "source.csv")
