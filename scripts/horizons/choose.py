"""Lock rankings using training partition measurements alone."""

import csv
import sys
from math import isfinite
from pathlib import Path
from statistics import mean

from transfer.ranks import Rank, Row, order, read

SEEDS = range(51, 59)
LAYERS = range(6)
ROUTES = range(-2, 6)
ENDPOINTS = {"sustained": (1, 2, 4, 8, 16, 32, 56), "pulse": (1, 2, 4, 8, 16)}
MEAN = (4, 8, 16)
type Key = tuple[int, str, int]
type Choices = dict[tuple[int, str, str], Rank]


def grid() -> set[Key]:
    return {
        (i, m, h)
        for m, offsets in ENDPOINTS.items()
        for h in offsets
        for i in (ROUTES if m == "sustained" else LAYERS)
    }


def assignment(losses: dict[int, list[float]], offsets: tuple[int, ...]) -> Rank:
    return order([-mean(losses[h][i] for h in offsets) for i in LAYERS])


def check_score(row: Row) -> None:
    ce = float(row["ce"])
    if not isfinite(ce) or ce < 0 or not 0 <= float(row["accuracy"]) <= 1:
        raise ValueError("Invalid score")


def validate(rows: list[Row], seed: int) -> dict[Key, Row]:
    table = {(int(r["layer"]), r["policy"], int(r["offset"])): r for r in rows}
    if len(table) != len(rows) or table.keys() != grid():
        raise ValueError("Calibration grid mismatch")
    if {int(r["seed"]) for r in rows} != {seed} or any(
        len({r[k] for r in rows}) != 1 for k in ("train", "cal", "warm", "start")
    ):
        raise ValueError("Unpaired calibration data")
    for r in rows:
        check_score(r)
        if r["start"] == r["warm"] or r["weights"] in {r["warm"], r["start"]}:
            raise ValueError("Missing update")
    for i in LAYERS:
        if any(
            table[i, "sustained", 1][k] != table[i, "pulse", 1][k]
            for k in ("weights", "ce", "accuracy")
        ):
            raise ValueError("Inconsistent first step fork")
    return table


def choices(path: Path) -> Choices:
    result: Choices = {}
    rows = read(path)
    for key in ("seed", "start", "warm", "train", "cal"):
        if len({r[key] for r in rows}) != len(SEEDS):
            raise ValueError("Unexpected stream count")
    for seed in SEEDS:
        table = validate([r for r in rows if int(r["seed"]) == seed], seed)
        if len({r["weights"] for r in table.values()}) != len(table) - len(LAYERS):
            raise ValueError("Repeated checkpoints beyond the shared first step")
        for policy, steps in ENDPOINTS.items():
            ce = {h: [float(table[i, policy, h]["ce"]) for i in LAYERS] for h in steps}
            for h in steps:
                result[seed, policy, str(h)] = assignment(ce, (h,))
            result[seed, policy, "mean"] = assignment(ce, MEAN)
    return result


def lock(root: Path) -> None:
    data = choices(root / "calibration.csv")
    with (root / "rankings.csv").open("x") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["seed", "policy", "offset", "order"])
        for key, value in data.items():
            writer.writerow([*key, "".join(map(str, value))])


if __name__ == "__main__":
    lock(Path(sys.argv[1]))
