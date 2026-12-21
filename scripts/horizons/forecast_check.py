"""Evaluate corrections only on the frozen predictor's five bit region."""

import csv
import sys
from math import sqrt
from pathlib import Path

import numpy as np
from decompose import quantise, square
from precision.probe import joint, limits
from qkv.budget import estimate
from spacing import correction, interval


def offsets() -> tuple[int, ...]:
    return tuple(68096 + 512 * i for i in range(32))


def width(pred: float, previous: float, threshold: float, error: float, extra: float) -> float:
    direct = interval(pred, previous, threshold, error)
    guarded = max(0.0, min(previous, threshold, 0.1, extra) - max(0.001, pred))
    return direct + guarded


def evaluate(folder: Path, dest: Path) -> None:
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            ["offset", "previous", "original", "lattice", "energy", "threshold", "error", "extra"]
        )
        for j in offsets():
            with np.load(folder / f"{j}.npz", allow_pickle=False) as data:
                x, w, a = [data[k].astype(np.float64) for k in ("x", "w", "g")]
            _, s, u = joint((limits(x, 127, 32), limits(w, 127, 32), limits(a, 127, 32)))
            b, v = w.T, s.T
            model = estimate(a, b, u, v, 32)
            ref = a @ b
            ref2 = square(ref)
            change = correction(a, b, u, v, 5, 32)
            original = model.rms(5)
            lattice = sqrt(original**2 + change.lattice / ref2)
            energy = sqrt(original**2 + change.shift / ref2)
            errors: list[float] = []
            for p in (5, 6):
                e, _ = quantise(a, u, p, 32)
                g, _ = quantise(b, v, p, 32)
                errors.append(sqrt(square((a + e) @ (b + g) - ref) / ref2))
            out.writerow(
                [j, model.rms(4), original, lattice, energy, model.rms(0) / 32 / 0.95, *errors]
            )
            f.flush()


if __name__ == "__main__":
    evaluate(Path(sys.argv[1]), Path(sys.argv[2]))
