"""Explore precision at a fixed three-modulus budget, with exact input-only range bounds."""

import csv
import math
import sys
from pathlib import Path

import numpy as np
from probe import PRIMES, Float, centre, joint, limits
from replay import encode, rel, units


def bound(x: Float, y: Float) -> int:
    # The integer sums of squares fit exactly in binary64 for these dimensions.
    row = int(np.square(x).sum(axis=1).max())
    col = int(np.square(y).sum(axis=0).max())
    return math.isqrt(row * col)


def sample(z: Float, mod: Float) -> tuple[int, int]:
    """Count ambiguous outputs and report the largest squared alias error."""
    delta = z - mod
    return int(np.count_nonzero(delta)), int(np.max(np.abs(delta))) ** 2


def run(folder: Path, dest: Path, t: int) -> None:
    m = math.prod(PRIMES[:3])
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "model",
                "corpus",
                "offset",
                "layer",
                "proj",
                "product",
                "tile",
                "bits",
                "maxbound",
                "peak",
                "wrap",
                "error",
                "crt",
                "outputs",
            ]
        )
        for path in sorted(folder.glob("*.npz")):
            with np.load(path, allow_pickle=False) as file:
                x, w, g = (file[key].astype(np.float64) for key in ("x", "w", "g"))
            refs = (x @ w, g @ w.T, x.T @ g)
            for bits in range(8, 14):
                cap = 2 ** (bits - 1) - 1
                a, b, c = joint((limits(x, cap, t), limits(w, cap, t), limits(g, cap, t)))
                q = encode(x, a, t, cap)
                r = encode(w, b, t, cap)
                s = encode(g, c, t, cap)
                for name, u, v, e, ref in [
                    ("Y", q, r, units(a, b, t), refs[0]),
                    ("dX", s, r.T, units(c, b.T, t), refs[1]),
                    ("dW", q.T, s, units(a.T, c, t), refs[2]),
                ]:
                    z = u @ v
                    mod = centre(z, m)
                    peak = int(np.max(np.abs(z)))
                    upper = bound(u, v)
                    assert peak <= upper
                    out.writerow(
                        [
                            *path.stem.split("_"),
                            name,
                            t,
                            bits,
                            upper,
                            peak,
                            sample(z, mod)[0],
                            rel(np.ldexp(z, e) - ref, ref),
                            rel(np.ldexp(mod, e) - ref, ref),
                            z.size,
                        ]
                    )
            print(path.stem, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
