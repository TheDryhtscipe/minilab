"""Check the full paired design before reporting seed differences."""

import csv
import sys
from importlib import import_module
from itertools import product
from math import isfinite, sqrt
from pathlib import Path
from statistics import mean, stdev
from typing import Protocol, cast

ARMS = ("fp32", "low", "final", "earlier")
type Row = dict[str, str]
type Table = dict[tuple[int, str, int], Row]


class Student(Protocol):
    def ppf(self, quantile: float, df: int) -> float: ...


class Stats(Protocol):
    t: Student


def paired(rows: list[Row], seeds: range, steps: tuple[int, ...]) -> Table:
    table: Table = {}
    for row in rows:
        key = int(row["seed"]), row["route"], int(row["step"])
        if key in table:
            raise ValueError(f"Found duplicate {key}")
        if any(
            not isfinite(float(v))
            for k, v in row.items()
            if k in ("ce", "native") or k.startswith("dx")
        ):
            raise ValueError("Nonfinite observation")
        table[key] = row
    if table.keys() != set(product(seeds, ARMS, steps)):
        raise ValueError("Incomplete or unexpected result grid")
    if len({row["val"] for row in rows}) != 1:
        raise ValueError("Validation mismatch")
    for s in seeds:
        start = table[s, "fp32", 0]
        for r, k in product(ARMS, steps):
            item = table[s, r, k]
            if any(item[key] != start[key] for key in ("init", "train", "val")):
                raise ValueError(f"Unpaired inputs at {s} {r} {k}")
            if k == 0 and (item["weights"] != start["init"] or item["ce"] != start["ce"]):
                raise ValueError("Initial states differ")
        if len({table[s, r, steps[-1]]["weights"] for r in ARMS}) != 4:
            raise ValueError("Two interventions produced identical weights")
    if len({table[s, "fp32", 0]["train"] for s in seeds}) != len(seeds):
        raise ValueError("Reused training stream")
    return table


def compare(a: list[float], b: list[float]) -> tuple[float, float, float, int]:
    diffs = [x - y for x, y in zip(a, b, strict=True)]
    estimate = mean(diffs)
    t = cast(Stats, import_module("scipy.stats")).t
    width = float(t.ppf(0.975, len(diffs) - 1)) * stdev(diffs) / sqrt(len(diffs))
    return estimate, estimate - width, estimate + width, sum(x < 0 for x in diffs)


def read(paths: list[Path]) -> list[Row]:
    rows: list[Row] = []
    for path in paths:
        with path.open() as f:
            rows.extend(csv.DictReader(f))
    return rows


def reuse_reference(initial: list[Row], token: list[Row]) -> list[Row]:
    if any(r["route"] == "fp32" for r in token):
        raise ValueError("Unexpected second FP32 reference")
    return [r for r in initial if r["route"] == "fp32"] + token


def report(rows: list[Row], adapt: bool, dest: Path | None = None) -> None:
    seeds = range(21, 25) if adapt else range(11, 19)
    steps = (0, 64) if adapt else (0, 250, 500, 750, 1000)
    table = paired(rows, seeds, steps)
    if dest is not None:
        with dest.open("x") as f:
            writer = csv.DictWriter(
                f, fieldnames=list(next(iter(table.values()))), lineterminator="\n"
            )
            writer.writeheader()
            writer.writerows(table[k] for k in sorted(table))
    endpoints: dict[str, list[float]] = {}
    for r in ARMS:
        endpoints[r] = [float(table[s, r, steps[-1]]["ce"]) for s in seeds]
        print(r, "means", [mean(float(table[s, r, k]["ce"]) for s in seeds) for k in steps])
        if not adapt:
            print("native", mean(float(table[s, r, steps[-1]]["native"]) for s in seeds))
    for k in (0, steps[-1]):
        print(
            "FP32 local errors",
            k,
            [
                mean(float(table[s, "fp32", k][f"dx{i}"]) for s in seeds)
                for i in range(6 if adapt else 4)
            ],
        )
    for target, control in (
        ("final", "low"),
        ("final", "earlier"),
        ("low", "fp32"),
        ("final", "fp32"),
    ):
        print(
            target,
            control,
            "delta, lower, upper, wins",
            compare(endpoints[target], endpoints[control]),
        )


if __name__ == "__main__":
    source = Path(sys.argv[1])
    for name, control in (("runs", "tokens"), ("adapt", "adapt_tokens")):
        if len(sys.argv) == 3:
            baseline = read(sorted((source / name).glob("*.csv")))
            extra = read(sorted((source / control).glob("*.csv")))
            for key, rows in [(name, baseline), (control, reuse_reference(baseline, extra))]:
                print(key)
                report(rows, name == "adapt", Path(sys.argv[2]) / f"{key}.csv")
        else:
            for key in (name, control):
                print(key)
                report(read([source / f"{key}.csv"]), name == "adapt")
