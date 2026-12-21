"""Exploratory replay with exact gradient error in the zero cell."""

import csv
import hashlib
import sys
from dataclasses import dataclass
from math import isclose, sqrt
from pathlib import Path
from statistics import mean, median

import numpy as np
from horizons.spacing import factor
from panel import NATIVE, products, spacing
from precision.probe import Float, Int, joint, limits
from transfer.ranks import Row, read


def adjust(g: Float, u: Int, p: int, t: int) -> tuple[Float, float]:
    step = np.exp2(u.astype(np.float64) - p).repeat(t, 0).repeat(t, 1)
    mask = abs(g) <= step / 2
    return np.where(mask, g * g, step**2 / 12).sum(axis=0), float(
        np.count_nonzero(mask)
    ) / mask.size


def predict(
    g: Float, w: Float, u: Int, s: Int, fmt: str, rms: float, lattice: float
) -> tuple[float, float]:
    """Recover the reference norm from rms and check the weight term before adjusting."""
    a = (g * g).sum(axis=0)
    b = (w * w).sum(axis=0)
    floor = spacing(w, fmt)
    v = (np.exp2(2.0 * (u - 5)).sum(axis=0) * (32 / 12)).repeat(32)
    scale = (s - 5).repeat(32, 0).repeat(32, 1)
    relative = scale - floor
    lo, hi = int(relative.min()), int(relative.max())
    lut = np.array([factor(2.0**i) for i in range(lo, hi + 1)])
    weights = np.exp2(2.0 * scale) / 12
    adjusted = weights * lut[relative - lo]
    adjusted[w == 0] = 0.0
    r = adjusted.sum(axis=0)
    reference = float(v @ b + (a + v) @ weights.sum(axis=0)) / rms**2
    if not isclose(
        lattice**2 * reference,
        float(v @ b + (a + v) @ r),
        rel_tol=1e-10,
    ):
        raise ValueError("Weight correction mismatch")
    new, share = adjust(g, u, 5, 32)
    result = sqrt(float(new @ b + (a + new) @ r) / reference)
    return result, share


def replay(
    base: Path, old: Path, prior: Path, table: Path, dest: Path, job: int, parts: int
) -> None:
    saved = {
        (r["case"], r["plan"]): r for r in read(table) if r["bits"] == "5" and r["changed"] == "0"
    }
    paths = sorted(products())
    if not 0 <= job < parts:
        raise ValueError("Expected a valid worker index")
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["case", "plan", "inside", "adjusted"])
        for name in paths[job::parts]:
            key = name.split("_")[0]
            if key.isdigit():
                folder = base / ("holdout" if key == "160" else "data")
            else:
                folder = (old if key in ("gpt2", "smol") else prior) / f"maps_{key}"
            path = folder / f"{name}.npz"
            with path.open("rb") as src:
                if hashlib.file_digest(src, "sha256").hexdigest() != saved[name, "joint"]["source"]:
                    raise ValueError("Capture changed")
            with np.load(path, allow_pickle=False) as data:
                x, w, g = [data[k].astype(np.float64) for k in ("x", "w", "g")]
            req = limits(x, 127, 32), limits(w, 127, 32), limits(g, 127, 32)
            for tag, (_, s, u) in (("joint", joint(req)), ("tile", req)):
                row = saved[name, tag]
                result, share = predict(
                    g, w, u, s, NATIVE[key], float(row["rms"]), float(row["lattice"])
                )
                out.writerow([name, tag, share, result])
            f.flush()


@dataclass(frozen=True)
class Errors:
    case: str
    plan: str
    continuous: float
    lattice: float
    adjusted: float
    inside: float


def paired(panel: list[Row], extra: list[Row]) -> list[Errors]:
    native = [r for r in panel if r["bits"] == "5" and r["changed"] == "0"]
    expected = [(r["case"], r["plan"]) for r in native]
    if (
        not expected
        or len(set(expected)) != len(expected)
        or expected != [(r["case"], r["plan"]) for r in extra]
    ):
        raise ValueError("Unpaired gradient captures")
    out: list[Errors] = []
    for row, test in zip(native, extra, strict=True):
        inside = float(test["inside"])
        actual = float(row["error"])
        estimates = (float(row["rms"]), float(row["lattice"]), float(test["adjusted"]))
        if not 0 <= inside <= 1 or not all(0 < v < float("inf") for v in (*estimates, actual)):
            raise ValueError("Invalid gradient data")
        first, second, third = (abs(v / actual - 1) for v in estimates)
        out.append(Errors(row["case"], row["plan"], first, second, third, inside))
    return out


def report(root: Path) -> None:
    from coverage_report import validate

    panel = read(root / "panel.csv")
    validate(panel)
    all_rows = paired(panel, read(root / "small.csv"))
    other = [r for r in all_rows if not r.case.startswith("neo_")]
    groups = {"native": all_rows, "excluding_neo": other}
    for proj in ("qkv", "out", "up", "down"):
        groups[proj] = [r for r in other if r.case.endswith("_" + proj)]
    for name, rows in groups.items():
        print(
            name,
            len(rows),
            "mean errors (%)",
            round(100 * mean(r.continuous for r in rows), 4),
            round(100 * mean(r.lattice for r in rows), 4),
            round(100 * mean(r.adjusted for r in rows), 4),
            "median adjusted (%)",
            round(100 * median(r.adjusted for r in rows), 4),
            "worse than weight only",
            sum(r.adjusted > r.lattice for r in rows),
        )
    print("largest weight-only error", max(other, key=lambda r: r.lattice))
    print("largest adjusted error", max(other, key=lambda r: r.adjusted))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        replay(
            Path(sys.argv[1]),
            Path(sys.argv[2]),
            Path(sys.argv[3]),
            Path(sys.argv[4]),
            Path(sys.argv[5]),
            int(sys.argv[6]),
            int(sys.argv[7]),
        )
