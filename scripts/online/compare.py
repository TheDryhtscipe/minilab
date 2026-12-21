"""Reconstruct probes and budgets before opening the paired comparisons."""

import random
import sys
from itertools import product
from math import isfinite
from pathlib import Path
from statistics import mean

from transfer.ranks import Row, contrast, read

SEEDS = range(61, 69)
FIXED = tuple(map(str, range(6)))
POLICIES = ("online", "random", *FIXED)


def audit_cost(row: Row) -> int:
    online = row["policy"] == "online"
    kept = int(row["kept"])
    if kept == (64 if online else 104):
        expected = (104, 24, 768, 2048)
    elif kept == (36 if online else 64):
        expected = (56, 12, 384, 1024) if online else (64, 16, 512, 1024)
    else:
        raise ValueError("Unknown budget checkpoint")
    actual = tuple(int(row[k]) for k in ("paid", "forks", "monitor", "assess"))
    if actual != expected:
        raise ValueError("Observed budget mismatch")
    return actual[0] - kept


def audit_round(rows: list[Row], seed: int, name: str, r: int) -> int:
    online = name == "online"
    if len(rows) != 6:
        raise ValueError("Incomplete schedule")
    rng = random.Random(10100 + seed)
    routes = (
        [rng.randrange(6) for _ in range(7)]
        if name == "random"
        else [int(name)] * 7
        if not online
        else []
    )
    start = 8 + (14 if online else 24) * r
    tail = start + (2 if online else 12)
    scores = [float(row["ce"]) for row in rows]
    if not all(isfinite(v) and v >= 0 for v in scores):
        raise ValueError("Invalid calibration score")
    win = scores.index(min(scores)) if online else -1
    labels = (
        str(win) * 12
        if online
        else "".join(str(routes[(t - 8) // 14]) for t in range(tail, tail + 12))
    )
    for i, row in enumerate(rows):
        begin = start if online else start + 2 * i
        expected = (
            name,
            r,
            i,
            begin,
            begin + 2,
            i if online else routes[(begin - 8) // 14],
            win,
            tail,
            tail + 12,
            labels,
        )
        actual = (
            row["policy"],
            *(
                int(row[k])
                for k in (
                    "round",
                    "trial",
                    "begin",
                    "end",
                    "layer",
                    "picked",
                    "tail_begin",
                    "tail_end",
                )
            ),
            row["tail_layers"],
        )
        if actual != expected:
            raise ValueError("Inconsistent schedule")
    return win


def report(root: Path) -> None:
    inputs = read(root / "inputs.csv")
    counts = {"test": 1024, **{f"train{s}": 832 for s in SEEDS}, **{f"cal{s}": 128 for s in SEEDS}}
    stamps = {r["name"]: r["digest"] for r in inputs}
    if (
        len(inputs) != len(counts)
        or len(set(stamps.values())) != len(counts)
        or {r["name"]: int(r["count"]) for r in inputs} != counts
    ):
        raise ValueError("Unexpected input streams")
    events = read(root / "events.csv")
    log = {(int(r["seed"]), r["policy"], int(r["round"]), int(r["trial"])): r for r in events}
    if len(log) != len(events) or log.keys() != set(product(SEEDS, POLICIES, range(4), range(6))):
        raise ValueError("Wrong event grid")
    choices: dict[int, list[int]] = {}
    for seed in SEEDS:
        choices[seed] = []
        for name, r in product(POLICIES, range(4)):
            picked = audit_round([log[seed, name, r, i] for i in range(6)], seed, name, r)
            if name == "online":
                choices[seed].append(picked)
        # Each fixed control must reproduce its matching initial trial exactly.
        for i in range(6):
            if log[seed, str(i), 0, 0]["ce"] != log[seed, "online", 0, i]["ce"]:
                raise ValueError("Different probe from a shared start")
    rows = read(root / "scores.csv")
    states = {(int(r["seed"]), r["policy"], int(r["kept"])): r for r in rows}
    expected = {
        (s, m, n)
        for s in SEEDS
        for m in POLICIES
        for n in ((36, 64) if m == "online" else (64, 104))
    }
    if len(rows) != len(states) or states.keys() != expected:
        raise ValueError("Wrong outcome grid")
    if any(len({r[k] for r in rows}) != len(SEEDS) for k in ("start", "warm")):
        raise ValueError("Repeated initialisations")
    for (s, m, n), r in states.items():
        audit_cost(r)
        if not (0 <= float(r["ce"]) < float("inf") and 0 <= float(r["accuracy"]) <= 1):
            raise ValueError("Invalid test score")
        if any(r[k] != stamps[k + str(s)] for k in ("train", "cal")) or r["test"] != stamps["test"]:
            raise ValueError("Wrong samples")
        if (
            any(r[k] != states[s, "online", 64][k] for k in ("start", "warm"))
            or len({r[k] for k in ("start", "warm", "weights")}) != 3
        ):
            raise ValueError("Unpaired state")
        if (
            n == (64 if m == "online" else 104)
            and r["weights"] == states[s, m, 36 if m == "online" else 64]["weights"]
        ):
            raise ValueError("Unchanged final state")
    print("selected layers", choices)
    print(
        "switches",
        sum(a != b for v in choices.values() for a, b in zip(v[:-1], v[1:], strict=True)),
    )
    for h in range(4):
        gains: list[float] = []
        for s in SEEDS:
            values = [float(log[s, "online", h, i]["ce"]) for i in range(6)]
            gains.append(mean(values) - min(values))
        print("round", h, "within calibration improvement", mean(gains))

    def scores(m: str, n: int, k: str) -> list[float]:
        if m == "uniform":
            return [mean(float(states[s, i, n][k]) for i in FIXED) for s in SEEDS]
        return [float(states[s, m, n][k]) for s in SEEDS]

    online = scores("online", 64, "ce")
    print("online", mean(online), mean(scores("online", 64, "accuracy")))
    for n in (64, 104):
        for m in ("random", "uniform", *FIXED):
            ce = scores(m, n, "ce")
            print(
                n,
                m,
                round(mean(ce), 6),
                round(mean(scores(m, n, "accuracy")), 6),
                contrast(online, ce),
            )
        print(
            "minimum fixed CE in hindsight",
            mean(min(float(states[s, m, n]["ce"]) for m in FIXED) for s in SEEDS),
        )
    print(
        "online minus random accuracy",
        contrast(scores("online", 64, "accuracy"), scores("random", 104, "accuracy")),
    )
    print(
        "online minus fixed 4 accuracy",
        contrast(scores("online", 64, "accuracy"), scores("4", 104, "accuracy")),
    )


if __name__ == "__main__":
    report(Path(sys.argv[1]))
