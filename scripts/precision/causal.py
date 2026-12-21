"""Exploratory replay with forward-only exponents and a carry at the INT8 boundary."""

import csv
import sys
from pathlib import Path

import numpy as np
from probe import Float, Int, choose, limits, score
from replay import Record, expand, rel, units


def forward(a: Int, b: Int, cap: int | None = None) -> tuple[Int, Int]:
    r = a.max(axis=1, keepdims=True)
    s = b.max(axis=0, keepdims=True)
    if cap is not None:
        r = np.maximum(r, r.max() - cap)
        s = np.maximum(s, s.max() - cap)
    return np.broadcast_to(r, a.shape), np.broadcast_to(s, b.shape)


def backward(x: Int, w: Int, c: Int) -> Int:
    y = x[:, :1] + w[:1, :]
    return (c + y).max() - y


def split(z: Float) -> tuple[Float, Float]:
    """Keep the nearest high digit unless its sum with the low digit would overflow."""
    hi = np.rint(z)
    lo = np.rint(32 * z) - 32 * hi
    carry = np.where(hi + lo > 127, 1.0, np.where(hi + lo < -128, -1.0, 0.0))
    hi = hi + carry
    lo = lo - 32 * carry
    for operand in (hi, lo, hi + lo):
        assert operand.min() >= -128 and operand.max() <= 127
    return hi, lo


def evaluate(a: Float, b: Float, ea: Int, eb: Int, t: int) -> Record:
    ref = a @ b
    unit = units(ea, eb, t)
    ax, by = expand(ea, t), expand(eb, t)
    xa, yb = np.ldexp(a, -ax), np.ldexp(b, -by)
    h, low = split(xa)
    u, v = split(yb)
    hh = h @ u
    ll = low @ v
    z = 1024 * hh + 32 * ((h + low) @ (u + v) - hh - ll) + ll
    np.testing.assert_array_equal(z, np.rint(32 * xa) @ np.rint(32 * yb))
    fine = np.ldexp(z, unit - 10)
    base = np.ldexp(np.rint(xa) @ np.rint(yb), unit)
    coarse = np.ldexp(hh, unit)
    pred = score(np.ldexp(h, ax), np.ldexp(low, ax - 5), np.ldexp(u, by), np.ldexp(v, by - 5), t)
    row: Record = {
        "baseline": rel(base - ref, ref),
        "coarse": rel(coarse - ref, ref),
        "fine": rel(fine - ref, ref),
        "carries": int((h != np.rint(xa)).sum() + (u != np.rint(yb)).sum()),
        "entries": a.size + b.size,
    }
    for fraction in (5, 25):
        for key, val in choose(ref, coarse, fine, pred, t, fraction / 100).items():
            row[f"{key}{fraction}"] = val
    return row


def run(folder: Path, dest: Path, t: int) -> None:
    with dest.open("x") as f:
        writer = None
        for path in sorted(folder.glob("*.npz")):
            with np.load(path, allow_pickle=False) as file:
                x, w, g = (file[key].astype(np.float64) for key in ("x", "w", "g"))
            req_x, req_w, req_g = (limits(z, 127, t) for z in (x, w, g))
            for plan, cap in [("tensor", 0), ("capped", 1), ("outer", None)]:
                a, b = forward(req_x, req_w, cap)
                c = backward(a, b, req_g)
                for name, lhs, rhs, ea, eb in [
                    ("Y", x, w, a, b),
                    ("dX", g, w.T, c, b.T),
                    ("dW", x.T, g, a.T, c),
                ]:
                    row = evaluate(lhs, rhs, ea, eb, t)
                    if writer is None:
                        writer = csv.writer(f, lineterminator="\n")
                        writer.writerow(
                            [
                                "model",
                                "corpus",
                                "offset",
                                "layer",
                                "proj",
                                "product",
                                "tile",
                                "plan",
                                *row,
                            ]
                        )
                    writer.writerow([*path.stem.split("_"), name, t, plan, *row.values()])
            print(path.stem, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
