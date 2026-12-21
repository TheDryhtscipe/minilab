"""Reconcile fixed grid decisions with the saved curves and inspect guard failures."""

import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, fields
from itertools import pairwise
from math import isfinite
from pathlib import Path

from allocation.forecast import TOLERANCES
from margin import Decision, Series, audit, plans, score
from ranks import read


@dataclass(frozen=True)
class Counts:
    exact: int
    under: int
    over: int
    misses: int
    added: int
    remaining: int
    full: int


def replay(series: Series, grid: list[Decision]) -> Counts:
    if (
        len(series) < 2
        or any(not isfinite(x) or x < 0 for point in series for x in point)
        or any(a[0] <= b[0] for a, b in pairwise(series))
        or series[-2][0] > min(TOLERANCES)
        or min(e for _, e in series) > min(TOLERANCES)
    ):
        raise ValueError("Invalid precision curve")
    if any(d != score(series, d.tolerance) for d in grid):
        raise ValueError("Fixed grid mismatch")
    return Counts(
        sum(d.bits == d.observed for d in grid),
        sum(d.bits < d.observed for d in grid),
        sum(d.bits > d.observed for d in grid),
        sum(d.error > d.tolerance for d in grid),
        sum(d.add for d in grid),
        sum(d.conditional > d.tolerance for d in grid),
        sum(d.full > d.tolerance for d in grid),
    )


def ratios(series: Series) -> tuple[tuple[float, int], tuple[float, int]]:
    """Upper limits on error divided by tolerance, computed after measuring errors.

    Without a guard, tolerance is at least scaled base RMS divided by .95.
    With a guard, tolerance is at least predicted RMS before adding the bit.
    """
    plain = max(
        (err / (series[0][0] * 2.0 ** (-p) / 0.95), p) for p, (_, err) in enumerate(series[:-1])
    )
    extra = max((series[p + 1][1] / pred, p) for p, (pred, _) in enumerate(series[:-1]))
    return plain, extra


def report(root: Path, model: str) -> None:
    selected = plans(model)
    curves: dict[tuple[str, str], Series] = {p: [] for p in selected}
    grids: dict[tuple[str, str], list[Decision]] = {p: [] for p in selected}
    for row in read(root / f"{model}_curves.csv"):
        series = curves[row["case"], row["plan"]]
        if int(row["bits"]) != len(series):
            raise ValueError("Incomplete precision curve")
        series.append((float(row["rms"]), float(row["error"])))
    for r in read(root / f"{model}.csv"):
        grids[r["case"], r["plan"]].append(
            Decision(
                float(r["tolerance"]),
                int(r["bits"]),
                int(r["observed"]),
                int(r["add"]),
                float(r["error"]),
                float(r["conditional"]),
                float(r["full"]),
            )
        )
    counts: list[Counts] = []
    failures: Counter[str] = Counter()
    widths: dict[str, float] = defaultdict(float)
    witnesses: list[tuple[float, tuple[str, str], Decision]] = []
    for p in sorted(selected):
        series, grid = curves[p], grids[p]
        if tuple(d.tolerance for d in grid) != TOLERANCES:
            raise ValueError("Incomplete tolerance grid")
        counts.append(replay(series, grid))
        for label, risk in audit(series).items():
            if risk.witness:
                failures[label] += 1
                widths[label] += risk.width
                if label == "conditional":
                    witnesses.append((risk.width, p, score(series, risk.witness)))
    print(
        model,
        len(selected),
        Counts(*(sum(getattr(c, f.name) for c in counts) for f in fields(Counts))),
    )
    for i, name in enumerate(("no extra bit", "extra bit")):
        print(
            name,
            "largest ratio and predicted bits",
            max((ratios(s)[i], p) for p, s in curves.items()),
        )
    print("curves with failures", failures, "sum of linear widths", dict(widths))
    print("widest total conditional failures with example", sorted(witnesses, reverse=True)[:3])
    for tol in TOLERANCES:
        rows = [d for grid in grids.values() for d in grid if d.tolerance == tol]
        print(
            tol,
            "added, misses before, after",
            sum(d.add for d in rows),
            sum(d.error > tol for d in rows),
            sum(d.conditional > tol for d in rows),
        )


if __name__ == "__main__":
    for model in ("neo", "qwen", "stress"):
        report(Path(sys.argv[1]), model)
