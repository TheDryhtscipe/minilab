"""Account for the 128 possible eight bit significands at a fixed exponent."""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from pathlib import Path

import numpy as np
from precision.probe import Float
from spacing import factor


def squares(n: int) -> int:
    return n * (n + 1) * (2 * n + 1) // 6


def finite(n: float) -> float:
    """Second moment assuming equal mass on integers from 128 through 255."""
    if n <= 128:
        return factor(n)
    numerator = squares(128) if n == 256 else squares(255) - squares(127)
    return 12 * numerator / (128 * n**2)


@dataclass(frozen=True)
class Bin:
    exponent: int
    count: int
    ratio: float
    uniform: float
    restricted: float
    observed: float
    ties: int
    exact: int


def profile(weights: Float) -> list[Bin]:
    """Use the constant 2**-8 step shared by the eleven failing windows."""
    m, h = np.frexp(weights)
    if np.any(m == 0) or np.any(m * 256 != np.rint(m * 256)):
        raise ValueError("Expected nonzero weights on an eight bit grid")
    stats: list[Bin] = []
    for j in range(int(h.min()), int(h.max()) + 1):
        scaled = weights[h == j] * 256
        if not scaled.size:
            continue
        dist = np.abs(scaled - np.rint(scaled))
        n = 2.0 ** (-j)
        stats.append(
            Bin(
                j - 1,
                scaled.size,
                n,
                factor(n),
                finite(n),
                float(12 * np.mean(dist**2)),
                int(np.count_nonzero(dist == 0.5)),
                int(np.count_nonzero(dist == 0)),
            )
        )
    return stats


if __name__ == "__main__":
    with np.load(
        Path(sys.argv[1]) / "maps_stress/stress_wiki_40448_0_down.npz", allow_pickle=False
    ) as data:
        bins = profile(data["w"].astype(np.float64))
    with Path(sys.argv[2]).open("x") as stream:
        out = csv.writer(stream, lineterminator="\n")
        out.writerow([f.name for f in fields(Bin)])
        out.writerows(astuple(r) for r in bins)
