"""Prospective replay with the unchanged precision model from the first training study."""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from itertools import product
from pathlib import Path

import numpy as np
from precision.probe import Float, Int, joint, limits, tiles
from qkv.budget import choose_plan, estimate, norm

TOLERANCES = (0.001, 0.0025, 0.005, 0.01, 0.02, 0.05, 0.1)


@dataclass(frozen=True)
class Score:
    tolerance: float
    predicted: int
    observed: int
    sufficient: int
    first_error: float
    at_prediction: float
    with_guard: float
    cancellation: float
    base_rms: float
    base_error: float


def forecasts(a: Float, b: Float, u: Int, v: Int, t: int) -> list[Score]:
    """Scan once for all thresholds, including the predicted and guard settings."""
    model = estimate(a, b, u, v, t)
    ref = a @ b
    denom = norm(ref)
    x = np.exp2(u.astype(np.float64))[:, None, :, None]
    y = np.exp2(v.astype(np.float64))[:, None, :, None]
    errors: list[float] = []
    last = model.bits(min(TOLERANCES)) + 1
    # The triangle envelope is a stopping limit, not an observed error.
    for p in range(max(last, model.bits(min(TOLERANCES), True)) + 1):
        left = (np.rint(tiles(a, t) / x) * x).reshape(a.shape)
        right = (np.rint(tiles(b, t) / y) * y).reshape(b.shape)
        value = norm(left @ right - ref) / denom
        if not np.isfinite(value) or value > model.bound(p) + 1e-12:
            raise ArithmeticError("Rounding envelope violation")
        errors.append(value)
        if p >= last and min(errors) <= min(TOLERANCES):
            break
        x /= 2
        y /= 2
    scores: list[Score] = []
    for tol in TOLERANCES:
        pred = model.bits(tol)
        observed = next(i for i, z in enumerate(errors) if z <= tol)
        scores.append(
            Score(
                tol,
                pred,
                observed,
                model.bits(tol, True),
                errors[observed],
                errors[pred],
                errors[pred + 1],
                model.cancellation,
                model.rms(0),
                errors[0],
            )
        )
    return scores


def guard(base_rms: float, predicted: int, tol: float) -> int:
    return int(base_rms * 2.0 ** (-predicted) > 0.95 * tol)


def grid(key: str, extra: bool = False) -> set[str]:
    blocks = {"gpt2": (0, 6, 11), "smol": (0, 15, 29)}[key]
    return {
        f"{key}_{c}_{offset}_{i}_{op}"
        for c, offset, i, op in product(
            ("play", "wiki"),
            (40960,) if extra else (24576, 32768),
            blocks,
            ("out", "up", "down", "qkv"),
        )
    }


def run(root: Path, key: str, dest: Path, extra: bool = False) -> None:
    paths = sorted((root / (("extra_" if extra else "maps_") + key)).glob("*.npz"))
    if {p.stem for p in paths} != grid(key, extra):
        raise ValueError("Incomplete capture grid")
    with dest.open("x") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["case", "plan", *(field.name for field in fields(Score))])
        for path in paths:
            with np.load(path, allow_pickle=False) as data:
                x, w, g = (data[name].astype(np.float64) for name in ("x", "w", "g"))
            req = limits(x, 127, 32), limits(w, 127, 32), limits(g, 127, 32)
            plan = joint(req)
            choices = {"tile": req, "joint": plan}
            if path.stem.endswith("_qkv"):
                choices["tuned"] = choose_plan(req, plan, g, w, 32, 0.01)
            for name, (_, b, c) in choices.items():
                for row in forecasts(g, w.T, c, b.T, 32):
                    writer.writerow([path.stem, name, *astuple(row)])
            f.flush()
            print(path.stem, flush=True)


if __name__ == "__main__":
    if sys.argv[4:] not in ([], ["extra"]):
        raise ValueError("Expected extra or no fourth argument")
    run(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]), bool(sys.argv[4:]))
