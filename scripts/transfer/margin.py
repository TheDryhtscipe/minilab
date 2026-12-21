"""Apply the frozen guard to new maps and audit the intervals between grid points."""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from itertools import pairwise, product
from math import sqrt
from pathlib import Path

import numpy as np
from allocation.forecast import TOLERANCES, guard
from precision.probe import Float, Int, joint, limits, tiles
from qkv.budget import choose_plan, estimate, measure, norm

STRESS_OFFSETS = tuple(33792 + 512 * j for j in range(64))
type Series = list[tuple[float, float]]


@dataclass(frozen=True)
class Decision:
    tolerance: float
    bits: int
    observed: int
    add: int
    error: float
    conditional: float
    full: float


@dataclass
class Risk:
    width: float = 0.0
    witness: float = 0.0


def curve(a: Float, b: Float, u: Int, v: Int, t: int) -> Series:
    """Evaluate each integer precision once with the unchanged predictor."""
    model = estimate(a, b, u, v, t)
    ref = a @ b
    denom = norm(ref)
    x = np.exp2(u.astype(np.float64))[:, None, :, None]
    y = np.exp2(v.astype(np.float64))[:, None, :, None]
    result: Series = []
    last = model.bits(min(TOLERANCES)) + 1
    for p in range(max(last, model.bits(min(TOLERANCES), True)) + 1):
        left = (np.rint(tiles(a, t) / x) * x).reshape(a.shape)
        right = (np.rint(tiles(b, t) / y) * y).reshape(b.shape)
        error = norm(left @ right - ref) / denom
        if not np.isfinite(error) or error > model.bound(p) + 1e-12:
            raise ArithmeticError("Invalid rounding error")
        result.append((model.rms(p), error))
        if p >= last and min(e for _, e in result) <= min(TOLERANCES):
            return result
        x /= 2
        y /= 2
    raise ArithmeticError("Missing precision threshold")


def score(series: Series, tol: float) -> Decision:
    p = next(i for i, (pred, _) in enumerate(series) if pred <= tol)
    observed = next(i for i, (_, err) in enumerate(series) if err <= tol)
    add = guard(series[0][0], p, tol)
    return Decision(tol, p, observed, add, series[p][1], series[p + add][1], series[p + 1][1])


def verify(a: Float, b: Float, u: Int, v: Int, t: int, d: Decision) -> None:
    """Recompute a witness from the raw map with the earlier study's measurement routine."""
    model = estimate(a, b, u, v, t)
    p = model.bits(d.tolerance)
    add = guard(model.rms(0), p, d.tolerance)
    observed, _, _ = measure(a, b, u, v, t, d.tolerance)
    _, error, _ = measure(a, b, u - p, v - p, t, d.tolerance)
    _, full, _ = measure(a, b, u - p - 1, v - p - 1, t, d.tolerance)
    actual = Decision(d.tolerance, p, observed, add, error, full if add else error, full)
    if d != actual:
        raise ArithmeticError("Recomputed witness mismatch")


def audit(series: Series) -> dict[str, Risk]:
    """Each open interval has constant decisions and pass flags. Check endpoints too."""
    lo, hi = min(TOLERANCES), max(TOLERANCES)
    cuts = {lo, hi}
    for p, (pred, err) in enumerate(series):
        for point in (pred, err, series[0][0] * 2.0 ** (-p) / 0.95):
            if lo < point < hi:
                cuts.add(point)
    result = {label: Risk() for label in ("plain", "conditional", "full")}

    def check(tol: float, width: float) -> None:
        d = score(series, tol)
        for label, value in (("plain", d.error), ("conditional", d.conditional), ("full", d.full)):
            if value > tol:
                r = result[label]
                r.width += width
                if not r.witness:
                    r.witness = tol

    for a, b in pairwise(sorted(cuts)):
        check(sqrt(a * b), b - a)
    for point in sorted(cuts):
        check(point, 0.0)
    return result


def cases(key: str) -> set[str]:
    if key == "stress":
        return {f"stress_wiki_{j}_0_down" for j in STRESS_OFFSETS}
    depth = {"neo": 12, "qwen": 24}[key]
    return {
        f"{key}_{corpus}_{off}_{i}_{proj}"
        for corpus, off, i, proj in product(
            ("play", "wiki"),
            (24576, 32768),
            (0, depth // 2, depth - 1),
            ("qkv", "out", "up", "down"),
        )
    }


def plans(key: str) -> set[tuple[str, str]]:
    if key == "stress":
        return {(case, "joint") for case in cases(key)}
    return {
        (case, plan)
        for case in cases(key)
        for plan in ("tile", "joint", "tuned")
        if plan != "tuned" or case.endswith("_qkv")
    }


def run(root: Path, key: str, dest: Path) -> None:
    selected = plans(key)
    paths = sorted((root / ("maps_" + key)).glob("*.npz"))
    if {p.stem for p in paths} != cases(key):
        raise ValueError("Unexpected projection grid")
    with (dest / f"{key}.csv").open("x") as f, (dest / f"{key}_curves.csv").open("x") as g:
        fixed = csv.writer(f, lineterminator="\n")
        curves = csv.writer(g, lineterminator="\n")
        fixed.writerow(["case", "plan", *(field.name for field in fields(Decision))])
        curves.writerow(["case", "plan", "bits", "rms", "error"])
        for path in paths:
            with np.load(path, allow_pickle=False) as data:
                x, w, grad = (data[n].astype(np.float64) for n in ("x", "w", "g"))
            req = limits(x, 127, 32), limits(w, 127, 32), limits(grad, 127, 32)
            plan = joint(req)
            choices = {"tile": req, "joint": plan}
            if path.stem.endswith("_qkv"):
                choices["tuned"] = choose_plan(req, plan, grad, w, 32, 0.01)
            for label, (_, b, c) in choices.items():
                if (path.stem, label) not in selected:
                    continue
                series = curve(grad, w.T, c, b.T, 32)
                witness = audit(series)["conditional"].witness
                if witness:
                    row = score(series, witness)
                    verify(grad, w.T, c, b.T, 32, row)
                    print("Verified", path.stem, label, row, flush=True)
                for i, (pred, err) in enumerate(series):
                    curves.writerow([path.stem, label, i, pred, err])
                for tol in TOLERANCES:
                    fixed.writerow([path.stem, label, *astuple(score(series, tol))])
            f.flush()
            g.flush()
            print(path.stem, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
