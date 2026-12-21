"""Decompose squared product error into marginal, off diagonal, and cross terms."""

import csv
import sys
from dataclasses import astuple, dataclass, fields
from math import isclose, sqrt
from pathlib import Path

import numpy as np
from precision.probe import Float, Int, joint, limits
from qkv.budget import estimate
from transfer.margin import cases


def quantise(x: Float, scale: Int, p: int, t: int) -> tuple[Float, Float]:
    steps = np.exp2(scale.astype(np.float64) - p).repeat(t, 0).repeat(t, 1)
    if steps.shape != x.shape:
        raise ValueError("Unexpected tile shape")
    return np.rint(x / steps) * steps - x, steps**2 / 12


@dataclass(frozen=True)
class Account:
    model: float
    actual: float
    diagonal: float
    left_marginal: float
    right_marginal: float
    mixed_marginal: float
    left_off: float
    right_off: float
    mixed_off: float
    cross: float
    left_model: float
    right_model: float

    def total(self) -> float:
        return (
            self.model
            + self.left_marginal
            + self.right_marginal
            + self.mixed_marginal
            + self.left_off
            + self.right_off
            + self.mixed_off
            + self.cross
        )


def square(mixed: Float) -> float:
    return float(np.sum(mixed * mixed))


def account(a: Float, b: Float, e: Float, f: Float, va: Float, vb: Float) -> Account:
    """All contributions use squared Frobenius units before normalisation."""
    x, y, z = e @ b, a @ f, e @ f
    a2, b2 = (a * a).sum(axis=0), (b * b).sum(axis=1)
    e2, f2 = (e * e).sum(axis=0), (f * f).sum(axis=1)
    u, v = va.sum(axis=0), vb.sum(axis=1)
    left, right, mixed = float(u @ b2), float(a2 @ v), float(u @ v)
    dl, dr, dm = float(e2 @ b2), float(a2 @ f2), float(e2 @ f2)
    actual = square((a + e) @ (b + f) - a @ b)
    cross = 2 * float(np.sum(x * y + x * z + y * z))
    acc = Account(
        left + right + mixed,
        actual,
        dl + dr + dm,
        dl - left,
        dr - right,
        dm - mixed,
        square(x) - dl,
        square(y) - dr,
        square(z) - dm,
        cross,
        left,
        right,
    )
    if not isclose(actual, acc.total(), rel_tol=2e-9, abs_tol=1e-23):
        raise ArithmeticError("Failed product error identity")
    return acc


def replay(prior: Path, dest: Path, part: int, parts: int) -> None:
    with (Path(__file__).parents[1] / "transfer/results/stress_curves.csv").open() as src:
        curves = {
            (row["case"], int(row["bits"])): (float(row["rms"]), float(row["error"]))
            for row in csv.DictReader(src)
        }
    maps = sorted((prior / "maps_stress").glob("*.npz"))
    if {p.stem for p in maps} != cases("stress") or not 0 <= part < parts:
        raise ValueError("Unexpected stress grid or partition")
    with dest.open("x") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(
            [
                "case",
                "plan",
                "bits",
                "ref2",
                "base",
                "rms",
                "error",
                *(v.name for v in fields(Account)),
            ]
        )
        for path in maps[part::parts]:
            with np.load(path, allow_pickle=False) as data:
                x, w, a = [data[k].astype(np.float64) for k in ("x", "w", "g")]
            b = w.T
            ref2 = square(a @ b)
            req = limits(x, 127, 32), limits(w, 127, 32), limits(a, 127, 32)
            for plan, (_, s, u) in (("joint", joint(req)), ("tile", req)):
                v = s.T
                model = estimate(a, b, u, v, 32)
                levels = [p for name, p in curves if name == path.stem] if plan == "joint" else [5]
                for p in sorted(levels):
                    e, va = quantise(a, u, p, 32)
                    f, vb = quantise(b, v, p, 32)
                    acc = account(a, b, e, f, va, vb)
                    rms, error = sqrt(acc.model / ref2), sqrt(acc.actual / ref2)
                    if not isclose(rms, model.rms(p), rel_tol=1e-11):
                        raise ArithmeticError("Independent model mismatch")
                    if plan == "joint":
                        expected = curves[path.stem, p]
                        if not all(
                            isclose(x1, x2, rel_tol=1e-10)
                            for x1, x2 in zip((rms, error), expected, strict=True)
                        ):
                            raise ArithmeticError("Saved curve mismatch")
                    writer.writerow(
                        [path.stem, plan, p, ref2, model.rms(0), rms, error, *astuple(acc)]
                    )
            stream.flush()
            print(path.stem, flush=True)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
