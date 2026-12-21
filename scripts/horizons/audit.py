"""Separate the measured causes of prior misses from the new predictive check."""

import sys
from dataclasses import dataclass
from math import isclose, isfinite, sqrt
from pathlib import Path
from statistics import mean

from forecast_check import offsets, width
from transfer.margin import cases
from transfer.ranks import read


@dataclass(frozen=True)
class Band:
    miss: bool
    warn: bool
    remaining: bool
    add: bool
    before: float
    after: float
    span: float


def band(
    pred: float, previous: float, threshold: float, estimate: float, error: float, extra: float
) -> Band:
    lo, hi = max(pred, 0.001), min(previous, 0.1)
    if (
        not all(isfinite(x) and x >= 0 for x in (pred, previous, threshold, estimate, error, extra))
        or not lo <= threshold < hi
    ):
        raise ValueError("Guard boundary outside the prediction band")
    updated = max(threshold, estimate / 0.95)
    return Band(
        error > threshold,
        estimate > threshold,
        width(pred, previous, updated, error, extra) > 0,
        updated > threshold,
        threshold - lo,
        min(updated, hi) - lo,
        hi - lo,
    )


def summary(rows: list[dict[str, float]]) -> None:
    for name in ("original", "lattice", "energy"):
        scores = [
            band(r["original"], r["previous"], r["threshold"], r[name], r["error"], r["extra"])
            for r in rows
        ]
        err = mean(abs(r[name] / r["error"] - 1) for r in rows)
        span = sum(s.span for s in scores)
        if name == "original":
            baseline = sum(
                width(r["original"], r["previous"], r["threshold"], r["error"], r["extra"])
                for r in rows
            )
            control = [
                band(
                    r["original"],
                    r["previous"],
                    r["threshold"] * 0.95 / 0.94,
                    r["original"],
                    r["error"],
                    r["extra"],
                )
                for r in rows
            ]
            print(
                "original failing fraction",
                baseline / span,
                "post hoc 94 percent remaining and guarded fraction",
                sum(s.remaining for s in control),
                sum(s.after for s in control) / span,
            )
        print(
            name,
            "mean abs relative error",
            err,
            "misses",
            sum(s.miss for s in scores),
            "detected",
            sum(s.warn and s.miss for s in scores),
            "false alarms",
            sum(s.warn and not s.miss for s in scores),
            "remain",
            sum(s.remaining for s in scores),
            "add at boundary",
            sum(s.add for s in scores),
            "guarded fraction",
            sum(s.before for s in scores) / span,
            sum(s.after for s in scores) / span,
        )


def check_identity(t: dict[str, float]) -> None:
    diagonal = t["model"] + t["left_marginal"] + t["right_marginal"] + t["mixed_marginal"]
    total = t["diagonal"] + t["left_off"] + t["right_off"] + t["mixed_off"] + t["cross"]
    pairs = (
        (diagonal, t["diagonal"]),
        (total, t["actual"]),
        (t["rms"] ** 2 * t["ref2"], t["model"]),
        (t["error"] ** 2 * t["ref2"], t["actual"]),
    )
    if not all(map(isfinite, t.values())) or not all(
        isclose(a, b, rel_tol=2e-9, abs_tol=1e-23) for a, b in pairs
    ):
        raise ValueError("Invalid squared error identity")


def explain(path: Path) -> None:
    rows = read(path / "terms.csv")
    cache = read(path / "spacing.csv")
    terms = {
        (r["case"], r["plan"], int(r["bits"])): {
            k: float(v) for k, v in r.items() if k not in ("case", "plan")
        }
        for r in rows
    }
    shifts = {
        (r["case"], r["plan"], int(r["bits"])): {
            k: float(v) for k, v in r.items() if k not in ("case", "plan")
        }
        for r in cache
    }
    expected = {(case, "joint", p) for case in cases("stress") for p in (4, 5, 6)} | {
        (case, "tile", 5) for case in cases("stress")
    }
    if len(terms) != len(rows) or shifts.keys() != expected or len(cache) != len(expected):
        raise ValueError("Missing or repeated components")
    known = read(Path(__file__).parents[1] / "transfer/results/stress_curves.csv")
    if terms.keys() != {(r["case"], "joint", int(r["bits"])) for r in known} | expected:
        raise ValueError("Wrong precision grid")
    for (case, plan, _), t in terms.items():
        check_identity(t)
        if plan == "joint" and not isclose(t["base"], terms[case, plan, 0]["rms"], rel_tol=1e-10):
            raise ValueError("Invalid base RMS")
    for r in known:
        for key in ("rms", "error"):
            if not isclose(
                float(r[key]), terms[r["case"], "joint", int(r["bits"])][key], rel_tol=1e-10
            ):
                raise ValueError("Mismatch with original product")
    failed = {
        k
        for (k, plan, p), t in terms.items()
        if plan == "joint" and p == 5 and t["error"] > t["base"] / 32 / 0.95
    }
    for plan, p, bad in (
        ("joint", 4, None),
        ("joint", 5, True),
        ("joint", 5, False),
        ("joint", 6, None),
        ("tile", 5, None),
    ):
        keys = sorted(
            key
            for key in shifts
            if key[1:] == (plan, p) and (bad is None or (key[0] in failed) == bad)
        )
        print(plan, p, "failure group", bad, len(keys))
        for name in (
            "actual",
            "diagonal",
            "right_model",
            "right_marginal",
            "left_marginal",
            "mixed_marginal",
            "left_off",
            "right_off",
            "mixed_off",
            "cross",
        ):
            print(name, round(mean(terms[k][name] / terms[k]["model"] for k in keys), 7), end=" ")
        print()
        print(
            "all weight exponents -3",
            sum(shifts[k]["single"] == 1 for k in keys),
            "mean weight ratio",
            mean(shifts[k]["ratio"] for k in keys),
        )
        if plan == "joint" and p == 5:
            for mode in ("diagonal", "no cross", "no weight excess"):
                count = 0
                for k in keys:
                    t = terms[k]
                    power = {
                        "diagonal": t["diagonal"],
                        "no cross": t["actual"] - t["cross"],
                        "no weight excess": t["actual"] - t["right_marginal"],
                    }[mode]
                    count += int(power > t["ref2"] * (t["base"] / 32 / 0.95) ** 2)
                print(mode, count)
    sample: list[dict[str, float]] = []
    for case in sorted(cases("stress")):
        key = (case, "joint", 5)
        t = terms[key]
        s = shifts[key]
        sample.append(
            dict(
                previous=terms[case, "joint", 4]["rms"],
                original=t["rms"],
                threshold=t["base"] / 32 / 0.95,
                error=t["error"],
                extra=terms[case, "joint", 6]["error"],
                lattice=sqrt((t["model"] + s["lattice"]) / t["ref2"]),
                energy=sqrt((t["model"] + s["shift"]) / t["ref2"]),
            )
        )
    summary(sample)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    explain(root)
    reserve = read(root / "reserve.csv")
    if tuple(int(r["offset"]) for r in reserve) != offsets():
        raise ValueError("Wrong reserved offsets")
    print("New windows")
    summary([{k: float(v) for k, v in r.items()} for r in reserve])
