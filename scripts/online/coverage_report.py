"""Compare prediction errors and integrate extra precision over tolerance bands."""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from itertools import groupby, product
from math import isclose, isfinite
from pathlib import Path
from statistics import mean, median

from panel import FORMATS, NATIVE, products
from transfer.ranks import Row, read


@dataclass(frozen=True)
class Segment:
    width: float
    spent: float
    failed: float


def segment(pred: float, previous: float, threshold: float, error: float, extra: float) -> Segment:
    lo, hi = max(0.001, pred), min(0.1, previous)
    if hi <= lo:
        return Segment(0.0, 0.0, 0.0)
    point = max(lo, min(hi, threshold))
    failed = max(0.0, min(error, hi) - point) + max(0.0, min(extra, point) - lo)
    return Segment(hi - lo, point - lo, failed)


def validate_curve(rows: list[Row]) -> list[dict[str, float]]:
    if [int(r["bits"]) for r in rows] != [4, 5, 6]:
        raise ValueError("Incomplete precision levels")
    out: list[dict[str, float]] = []
    for row in rows:
        data = {
            k: float(row[k])
            for k in ("bits", "base", "previous", "rms", "lattice", "energy", "error", "extra")
        }
        if not all(isfinite(x) and x > 0 for x in data.values()):
            raise ValueError("Expected finite positive measurements")
        if data["previous"] <= data["rms"] or (
            out
            and (
                out[-1]["base"] != data["base"]
                or out[-1]["extra"] != data["error"]
                or out[-1]["rms"] != data["previous"]
            )
        ):
            raise ValueError("Inconsistent adjacent levels")
        q = 4.0 ** -data["bits"]
        # Reconstruct the linear and mixed terms of the continuous curve.
        beta = (data["base"] ** 2 - data["rms"] ** 2 / q) / (1 - q)
        alpha = data["base"] ** 2 - beta
        if (
            alpha <= 0
            or beta < -1e-12 * data["base"] ** 2
            or not isclose(data["previous"] ** 2, 4 * q * (alpha + 4 * q * beta), rel_tol=1e-11)
        ):
            raise ValueError("Inconsistent base RMS")
        out.append(data)
    return out


def validate(rows: list[Row]) -> None:
    sources: dict[str, str] = {}
    shapes: dict[tuple[str, str], int] = {}
    expected = {
        (case, fmt, plan, p)
        for case, fmts in products().items()
        for fmt, plan, p in product(fmts, ("tile", "joint"), (4, 5, 6))
    }
    ordered = [(r["case"], r["format"], r["plan"], int(r["bits"])) for r in rows]
    if ordered != sorted(expected):
        raise ValueError("Unexpected replay grid or order")
    for key, block in groupby(rows, key=lambda r: (r["case"], r["format"], r["plan"])):
        group = list(block)
        validate_curve(group)
        case, fmt, _ = key
        for r in group:
            stamp = r["source"]
            if (
                len(stamp) != 64
                or any(c not in "0123456789abcdef" for c in stamp)
                or sources.setdefault(case, stamp) != stamp
            ):
                raise ValueError("Input digest mismatch")
            native = NATIVE[case.split("_")[0]] == fmt
            count = int(r["changed"])
            if (
                count < 0
                or native != (count == 0)
                or shapes.setdefault((case, fmt), count) != count
            ):
                raise ValueError("Unexpected casting changes")
    if len(set(sources.values())) != len(sources):
        raise ValueError("Repeated source digest")


def threshold(row: Row, rule: str) -> float:
    old = float(row["base"]) * 2.0 ** (-int(row["bits"]))
    if rule == "94":
        return old / 0.94
    return max(old, 0.0 if rule == "95" else float(row[rule])) / 0.95


@dataclass(frozen=True)
class Summary:
    group: str
    plan: str
    level: str
    rule: str
    n: int
    mean_error: float
    median_error: float
    better: int
    eligible: int
    failing: int
    width: float
    extra_share: float
    failed_share: float


def summarise(group: str, plan: str, level: str, rule: str, rows: list[Row]) -> Summary:
    name = "rms" if rule in ("95", "94") else rule
    errors = [abs(float(r[name]) / float(r["error"]) - 1) for r in rows]
    better = sum(
        abs(float(r[name]) - float(r["error"])) < abs(float(r["rms"]) - float(r["error"]))
        for r in rows
    )
    pieces = [
        segment(
            float(r["rms"]),
            float(r["previous"]),
            threshold(r, rule),
            float(r["error"]),
            float(r["extra"]),
        )
        for r in rows
    ]
    width = sum(x.width for x in pieces)
    spent = sum(x.spent for x in pieces)
    failed = sum(x.failed for x in pieces)
    if not (0 <= spent <= width and 0 <= failed <= width):
        raise ValueError("Invalid widths")
    return Summary(
        group,
        plan,
        level,
        rule,
        len(errors),
        mean(errors),
        median(errors),
        better,
        sum(x.width > 0 for x in pieces),
        sum(x.failed > 0 for x in pieces),
        width,
        spent / width if width else 0.0,
        failed / width if width else 0.0,
    )


def report(root: Path, dest: Path) -> None:
    rows = read(root / "panel.csv")
    validate(rows)
    native = [r for r in rows if int(r["changed"]) == 0]
    other = [r for r in native if not r["case"].startswith("neo_")]
    groups = {"native": native, "excluding_neo": other}
    for model in NATIVE:
        groups[model] = [r for r in native if r["case"].startswith(model + "_")]
    for proj in ("qkv", "out", "up", "down"):
        groups["other_" + proj] = [r for r in other if r["case"].endswith("_" + proj)]
    for fmt in FORMATS:
        groups["gpt2_" + fmt] = [
            r for r in rows if r["format"] == fmt and r["case"].startswith("gpt2_")
        ]
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow([v.name for v in fields(Summary)])
        for (label, sample), plan, level in product(
            groups.items(), ("both", "joint", "tile"), ("all", "4", "5", "6")
        ):
            selected = [
                r
                for r in sample
                if (plan == "both" or r["plan"] == plan) and (level == "all" or r["bits"] == level)
            ]
            stats = [
                summarise(label, plan, level, rule, selected)
                for rule in ("95", "94", "lattice", "energy")
            ]
            out.writerows(astuple(s) for s in stats)
            if plan == "both" and level == "5":
                print(
                    label,
                    len(selected),
                    *[round(s.mean_error * 100, 4) for s in stats if s.rule != "94"],
                )
    for rule in ("95", "94", "lattice", "energy"):
        sample = [r for r in other if r["plan"] == "joint"]
        failures = [
            r
            for r in sample
            if segment(
                float(r["rms"]),
                float(r["previous"]),
                threshold(r, rule),
                float(r["error"]),
                float(r["extra"]),
            ).failed
            > 0
        ]
        print(rule, "distinct failing joint maps", len({r["case"] for r in failures}))


if __name__ == "__main__":
    report(Path(sys.argv[1]), Path(sys.argv[2]))
