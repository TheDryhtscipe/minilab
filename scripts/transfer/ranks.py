"""Lock source choices, then score their stability and matched downstream performance."""

import csv
import sys
from itertools import permutations, product
from math import fsum, isfinite
from pathlib import Path
from statistics import mean

from qkv.analyse import compare

SEEDS = range(41, 49)
SITES = range(6)
COUNTS = (1, 2, 4, 8)
METRICS = ("local", "update", "loss")
type Rank = tuple[int, ...]
type Choices = dict[tuple[int, str, int], tuple[Rank, Rank]]
type Row = dict[str, str]


def order(values: list[float]) -> Rank:
    if len(values) != 6 or not all(isfinite(v) for v in values):
        raise ValueError("Expected six finite scores")
    return tuple(sorted(SITES, key=lambda i: (-values[i], i)))


def rho(a: Rank, b: Rank) -> float:
    """Spearman correlation between two permutations of the six layer indices."""
    return 1 - sum((a.index(i) - b.index(i)) ** 2 for i in SITES) / 35


def decision(a: list[list[float]], b: list[list[float]], n: int) -> tuple[Rank, Rank]:
    def rank(panel: list[list[float]]) -> Rank:
        return order([mean(row[i] for row in panel[:n]) for i in SITES])

    return rank(a), rank(b)


def transfer(rank: Rank, losses: list[float]) -> dict[str, float]:
    target = order([-x for x in losses])
    return {
        "rho": rho(rank, target),
        "choice": losses[rank[0]],
        "random": mean(losses),
        "regret": losses[rank[0]] - min(losses),
        "hit": float(rank[0] == target[0]),
    }


def read(path: Path) -> list[Row]:
    with path.open() as f:
        return list(csv.DictReader(f))


def frozen(path: Path) -> Choices:
    rows = read(path)
    data = {(int(r["seed"]), r["panel"], int(r["batch"]), int(r["layer"])): r for r in rows}
    if len(data) != len(rows) or data.keys() != set(product(SEEDS, "AB", range(8), SITES)):
        raise ValueError("Source grid mismatch")
    if len({r["start"] for r in rows}) != 1:
        raise ValueError("Source model mismatch")
    if any(len({r[k] for r in rows}) != len(SEEDS) for k in ("anchor", "warm")) or any(
        r["anchor"] == r["start"] for r in rows
    ):
        raise ValueError("Repeated or unchanged warm state")
    inputs: set[str] = set()
    for s in SEEDS:
        anchors = {(r["anchor"], r["warm"]) for k, r in data.items() if k[0] == s}
        if len(anchors) != 1:
            raise ValueError("Inconsistent warm start")
        for panel, j in product("AB", range(8)):
            for key in ("train", "selection"):
                stamps = {data[s, panel, j, i][key] for i in SITES}
                if len(stamps) != 1 or stamps & inputs:
                    raise ValueError("Overlapping or inconsistent panels")
                inputs.update(stamps)
    scores: Choices = {}
    for seed, metric in product(SEEDS, METRICS):
        a, b = (
            [[float(data[seed, p, j, i][metric]) for i in SITES] for j in range(8)] for p in "AB"
        )
        for n in COUNTS:
            scores[seed, metric, n] = decision(a, b, n)
    return scores


def lock(path: Path, choices: Choices) -> None:
    with path.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["seed", "metric", "batches", "panel_A", "panel_B"])
        for key, (a, b) in choices.items():
            out.writerow([*key, "".join(map(str, a)), "".join(map(str, b))])


def target(path: Path) -> dict[tuple[int, int], Row]:
    rows = read(path)
    table = {(int(r["seed"]), int(r["layer"])): r for r in rows}
    if len(table) != len(rows) or table.keys() != set(product(SEEDS, range(-2, 6))):
        raise ValueError("Target grid mismatch")
    if len({r["test"] for r in rows}) != 1 or len({r["train"] for r in rows}) != len(SEEDS):
        raise ValueError("Unexpected target streams")
    if len({r["start"] for r in rows}) != len(SEEDS):
        raise ValueError("Repeated target starts")
    for seed in SEEDS:
        group = [table[seed, i] for i in range(-2, 6)]
        if len({(r["start"], r["train"], r["initial_ce"], r["initial_acc"]) for r in group}) != 1:
            raise ValueError("Unpaired target inputs")
        if len({r["weights"] for r in group}) != 8 or any(
            r["weights"] == r["start"] for r in group
        ):
            raise ValueError("Repeated target weights")
        if any(
            not 0 <= float(r["initial_acc"]) <= 1
            or not 0 <= float(r["initial_ce"]) < float("inf")
            or not 0 <= float(r["accuracy"]) <= 1
            or not 0 <= float(r["ce"]) < float("inf")
            for r in group
        ):
            raise ValueError("Invalid target scores")
    return table


def assignments(picks: list[int], losses: list[list[float]]) -> tuple[int, int]:
    """Count distinct assignments to eight streams with no greater mean loss."""

    def cost(selection: Rank) -> float:
        return fsum(v[i] for v, i in zip(losses, selection, strict=True))

    actual = cost(tuple(picks))
    alternatives = set(permutations(picks))
    return sum(cost(p) <= actual for p in alternatives), len(alternatives)


def contrast(a: list[float], b: list[float]) -> str:
    d, lo, hi, w = compare(a, b)
    return f"{d:+.6f} [{lo:+.6f},{hi:+.6f}] lower={w}"


def report(root: Path) -> None:
    choices = frozen(root / "source.csv")
    stored = read(root / "rankings.csv")
    expected = {
        (s, m, n): ("".join(map(str, a)), "".join(map(str, b)))
        for (s, m, n), (a, b) in choices.items()
    }
    if (
        len(stored) != len(choices)
        or {
            (int(r["seed"]), r["metric"], int(r["batches"])): (r["panel_A"], r["panel_B"])
            for r in stored
        }
        != expected
    ):
        raise ValueError("Frozen ranking mismatch")
    rows = target(root / "target.csv")
    ce = {s: [float(rows[s, i]["ce"]) for i in SITES] for s in SEEDS}
    low = [float(rows[s, -1]["ce"]) for s in SEEDS]
    random = [mean(ce[s]) for s in SEEDS]
    print(
        "initial CE, accuracy",
        *(mean(float(rows[s, -1][k]) for s in SEEDS) for k in ("initial_ce", "initial_acc")),
    )
    for i in range(-2, 6):
        print(
            "route",
            i,
            "loss, accuracy",
            *(mean(float(rows[s, i][k]) for s in SEEDS) for k in ("ce", "accuracy")),
        )
    print("random, best", mean(random), mean(min(c) for c in ce.values()))
    for m in METRICS:
        stability: dict[int, list[float]] = {}
        losses: dict[int, list[float]] = {}
        for n in COUNTS:
            pairs = [choices[s, m, n] for s in SEEDS]
            stability[n] = [rho(a, b) for a, b in pairs]
            info = [transfer(choices[s, m, n][0], ce[s]) for s in SEEDS]
            losses[n] = [z["choice"] for z in info]
            ranks = [z["rho"] for z in info]
            acc = mean(float(rows[s, choices[s, m, n][0][0]]["accuracy"]) for s in SEEDS)
            print(
                m,
                n,
                "stable",
                round(mean(stability[n]), 4),
                sum(a[0] == b[0] for a, b in pairs),
                "transfer",
                round(mean(ranks), 4),
                sum(z["hit"] for z in info),
                "loss",
                round(mean(losses[n]), 6),
                "regret",
                round(mean(z["regret"] for z in info), 6),
                "acc",
                round(acc, 6),
                "picks",
                "".join(str(a[0]) for a, _ in pairs),
            )
            if n == 8:
                if m == "loss":
                    print(
                        "reassignments at least as good",
                        assignments([a[0] for a, _ in pairs], list(ce.values())),
                    )
                print("stability change", contrast(stability[n], stability[1]))
                print("transfer rho", contrast(ranks, [0.0] * len(ranks)))
                print("loss vs 1", contrast(losses[n], losses[1]))
                print("loss vs random", contrast(losses[n], random))
                print("loss vs low", contrast(losses[n], low))
                print(
                    "all pairings rho, CE",
                    mean(transfer(a, values)["rho"] for a, _ in pairs for values in ce.values()),
                    mean(values[a[0]] for a, _ in pairs for values in ce.values()),
                )


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if sys.argv[2:] == ["lock"]:
        lock(root / "rankings.csv", frozen(root / "source.csv"))
    else:
        report(root)
