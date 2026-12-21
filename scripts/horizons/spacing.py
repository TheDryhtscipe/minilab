"""Compare finite lattice and exact weight second moments with continuous rounding."""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from pathlib import Path

import numpy as np
from precision.probe import Float, Int, joint, limits
from transfer.margin import cases


def factor(n: float) -> float:
    """Second moment relative to step squared over twelve on a nested dyadic grid."""
    return 0.0 if n <= 1 else 1.0 + 2.0 / n**2


def interval(pred: float, previous: float, threshold: float, error: float) -> float:
    """Width of the failing region where the guard leaves the precision alone."""
    return max(0.0, min(0.1, previous, error) - max(0.001, pred, threshold))


@dataclass(frozen=True)
class Shift:
    shift: float
    lattice: float
    zero: float
    tie: float
    single: float
    ratio: float


def correction(a: Float, b: Float, u: Int, v: Int, p: int, t: int) -> Shift:
    """Correct the weight term and its product with modelled gradient variance."""
    mantissa, h = np.frexp(b)
    if not np.all(mantissa * 256 == np.rint(mantissa * 256)):
        raise ValueError("Weight outside the assumed nested grid")
    # Magnitudes in [2**(h-1), 2**h) have grid spacing 2**(h-8).
    step = np.exp2(v.astype(np.float64) - p).repeat(t, 0).repeat(t, 1)
    q = b / step
    distance = np.abs(q - np.rint(q))
    second = (step**2) / 12
    powers = (v - p).repeat(t, 0).repeat(t, 1) - (h - 8)
    low, high = int(powers.min()), int(powers.max())
    lookup = np.array([factor(2.0**k) for k in range(low, high + 1)])
    relative = lookup[powers - low]
    relative[b == 0] = 0
    row_energy = (a * a).sum(axis=0) + (np.exp2(2.0 * (u - p)).sum(axis=0) * (t / 12)).repeat(t)
    shift = float(row_energy @ ((distance**2 * 12 - 1) * second).sum(axis=1))
    lattice = float(row_energy @ ((relative - 1) * second).sum(axis=1))
    return Shift(
        shift,
        lattice,
        float(np.count_nonzero(distance == 0)) / distance.size,
        float(np.count_nonzero(distance == 0.5)) / distance.size,
        float(np.count_nonzero(v == -3)) / v.size,
        float(np.mean(distance**2) * 12),
    )


def run(prior: Path, dest: Path) -> None:
    paths = sorted((prior / "maps_stress").glob("*.npz"))
    if {p.stem for p in paths} != cases("stress"):
        raise ValueError("Unexpected maps")
    weights: Float | None = None
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["case", "plan", "bits", *(field.name for field in fields(Shift))])
        for path in paths:
            with np.load(path, allow_pickle=False) as data:
                x, w, a = [data[k].astype(np.float64) for k in ("x", "w", "g")]
            if weights is not None and not np.array_equal(weights, w):
                raise ValueError("Changing weights within one projection")
            weights = w
            req = limits(x, 127, 32), limits(w, 127, 32), limits(a, 127, 32)
            for plan, (_, s, u) in (("joint", joint(req)), ("tile", req)):
                for p in (4, 5, 6) if plan == "joint" else (5,):
                    record = correction(a, w.T, u, s.T, p, 32)
                    out.writerow([path.stem, plan, p, *astuple(record)])
            f.flush()
            print(path.stem, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]))
