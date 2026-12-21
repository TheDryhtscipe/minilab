"""Audit the calibration lock and compare early choices with untouched test scores."""

import hashlib
import sys
from itertools import product
from pathlib import Path
from statistics import mean

from choose import ENDPOINTS, LAYERS, ROUTES, SEEDS, check_score, choices
from transfer.ranks import Row, contrast, read, transfer


def matched(row: Row, old: Row) -> None:
    check_score(row)
    if any(row[k] != old[k] for k in ("seed", "start", "warm", "train", "cal", "weights", "layer")):
        raise ValueError("Unpaired endpoint")


def report(root: Path) -> None:
    pinned = Path(__file__).with_name("selection.sha256").read_text().splitlines()
    expected = {name: value for value, name in (line.split() for line in pinned)}
    if expected.keys() != {"calibration.csv", "rankings.csv"} or any(
        hashlib.sha256((root / name).read_bytes()).hexdigest() != value
        for name, value in expected.items()
    ):
        raise ValueError("Selection digest mismatch with locked study")
    cal = root / "calibration.csv"
    locked = choices(cal)
    saved = read(root / "rankings.csv")
    if len(saved) != len(locked) or {
        (int(r["seed"]), r["policy"], r["offset"]): r["order"] for r in saved
    } != {key: "".join(map(str, value)) for key, value in locked.items()}:
        raise ValueError("Ranking lock mismatch")
    data = read(cal)
    last = {(int(r["seed"]), int(r["layer"])): r for r in data if r["offset"] == "56"}
    rows = read(root / "endpoints.csv")
    test = {(int(r["seed"]), int(r["layer"])): r for r in rows}
    if len(rows) != len(test) or test.keys() != set(product(SEEDS, ROUTES)):
        raise ValueError("Test grid mismatch")
    for key, row in test.items():
        matched(row, last[key])
    streams = read(root / "streams.csv")
    expected_counts = {
        "held": 1024,
        **{f"train{s}": 512 for s in SEEDS},
        **{f"cal{s}": 128 for s in SEEDS},
    }
    if {r["name"]: int(r["count"]) for r in streams} != expected_counts:
        raise ValueError("Unexpected stream counts")
    stamps = {r["name"]: r["digest"] for r in streams}
    if len(streams) != 17 or len(set(stamps.values())) != 17:
        raise ValueError("Missing or repeated sample")
    for (s, _), row in test.items():
        if any(
            stamps[name] != row[k]
            for name, k in (("held", "held"), (f"train{s}", "train"), (f"cal{s}", "cal"))
        ):
            raise ValueError("Stream digest mismatch")
    ce = {s: [float(test[s, i]["ce"]) for i in LAYERS] for s in SEEDS}
    acc = {s: [float(test[s, i]["accuracy"]) for i in LAYERS] for s in SEEDS}
    random = [mean(ce[s]) for s in SEEDS]
    print(
        "uniform CE, accuracy and hindsight CE",
        mean(random),
        mean(mean(x) for x in acc.values()),
        mean(min(x) for x in ce.values()),
    )
    for i in ROUTES:
        print("route", i, *(mean(float(test[s, i][k]) for s in SEEDS) for k in ("ce", "accuracy")))
    one = [ce[s][locked[s, "sustained", "1"][0]] for s in SEEDS]
    baseline = [ce[s][2] for s in SEEDS]
    for policy, steps in ENDPOINTS.items():
        for label in (*map(str, steps), "mean"):
            picks = [locked[s, policy, label] for s in SEEDS]
            info = [transfer(rank, ce[s]) for s, rank in zip(SEEDS, picks, strict=True)]
            losses = [x["choice"] for x in info]
            corr = [x["rho"] for x in info]
            print(
                policy,
                label,
                "".join(str(r[0]) for r in picks),
                "hits",
                sum(x["hit"] for x in info),
                "rho",
                round(mean(corr), 5),
                "CE",
                round(mean(losses), 6),
                "acc",
                round(mean(acc[s][r[0]] for s, r in zip(SEEDS, picks, strict=True)), 5),
                "regret",
                round(mean(x["regret"] for x in info), 6),
            )
            if label == "mean" or label in ("1", "16", "56"):
                print("rho", contrast(corr, [0.0] * len(corr)))
                for name, control in (("uniform", random), ("fixed", baseline), ("one", one)):
                    print(name, contrast(losses, control))
    for m, steps in ENDPOINTS.items():
        for h in steps:
            sub = [r for r in data if r["offset"] == str(h)]
            low = {int(r["seed"]): float(r["ce"]) for r in sub if r["layer"] == "-1"}
            diff = [
                float(r["ce"]) - low[int(r["seed"])]
                for r in sub
                if r["policy"] == m and int(r["layer"]) >= 0
            ]
            print(
                m,
                h,
                "mean CE, absolute shift from low",
                mean(low.values()) + mean(diff),
                mean(map(abs, diff)),
            )


if __name__ == "__main__":
    report(Path(sys.argv[1]))
