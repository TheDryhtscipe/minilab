"""Replay dense products. Each CSV row is a single product, without model feedback."""

import csv
import math
import sys
from pathlib import Path

import numpy as np
from probe import (
    PRIMES,
    Float,
    Int,
    Scales,
    aligned,
    centre,
    choose,
    crt,
    digits,
    joint,
    karatsuba,
    limits,
    score,
    slack,
)

type Record = dict[str, float]


def expand(e: Int, t: int) -> Int:
    return e.repeat(t, axis=0).repeat(t, axis=1)


def encode(x: Float, e: Int, t: int, bound: int) -> Float:
    q = np.rint(np.ldexp(x, -expand(e, t)))
    assert np.max(np.abs(q)) <= bound
    return q


def units(a: Int, b: Int, t: int) -> Int:
    assert aligned(a, b)
    return expand(a[:, :1] + b[:1, :], t)


def rel(delta: Float, ref: Float) -> float:
    return float(np.linalg.norm(delta) / np.linalg.norm(ref))


def describe(x: Float, y: Float, ref: Float) -> Record:
    mass = np.abs(x) @ np.abs(y)
    magnitude = np.abs(ref)
    # Fraction of the unsigned dot retained. Zero-mass structural zeros are excluded.
    retention = magnitude[mass > 0] / mass[mass > 0]
    rms = float(np.sqrt(np.mean(ref**2)))
    assert rms > 0
    return {
        "m": x.shape[0],
        "k": x.shape[1],
        "n": y.shape[1],
        "retention": float(np.median(retention)),
        "near_cancel": float(np.mean(retention < 0.01)),
        "p99_rms": float(np.quantile(magnitude, 0.99) / rms),
        "peak_rms": float(magnitude.max() / rms),
    }


def refine(
    row: Record, ref: Float, x: Float, y: Float, ea: Int, eb: Int, t: int, radix: int, prefix: str
) -> Float:
    output = units(ea, eb, t)
    integer = karatsuba(x, y, radix)
    np.testing.assert_array_equal(integer, x @ y)
    fine = np.ldexp(integer, output)
    h, lo = digits(x, radix)
    u, v = digits(y, radix)
    ax, by = expand(ea, t), expand(eb, t)
    # Coarse and the ranking see the operands only. Replay computes the fine reference
    # everywhere in order to measure the attainable ceiling and the predictor's misses.
    coarse = np.ldexp((h @ u) * radix**2, output)
    pred = score(
        np.ldexp(h * radix, ax), np.ldexp(lo, ax), np.ldexp(u * radix, by), np.ldexp(v, by), t
    )
    row[prefix + "coarse"] = rel(coarse - ref, ref)
    row[prefix + "fine"] = rel(fine - ref, ref)
    row[prefix + "correction"] = rel(coarse - fine, ref)
    for budget in (5, 10, 25, 50):
        for key, value in choose(ref, coarse, fine, pred, t, budget / 100).items():
            row[f"{prefix}{key}{budget}"] = value
    return integer


def residues(row: Record, x: Float, y: Float, z: Float, e: Int, ref: Float, bits: int) -> None:
    # Compute one reconstruction from channel GEMMs, and reduce to nested sub-bases.
    last = 3 if bits == 8 else 5
    recovered = crt(x, y, last)
    np.testing.assert_array_equal(recovered, centre(z, math.prod(PRIMES[:last])))
    for k in range(2 if bits == 8 else 3, last + 1):
        dec = centre(recovered, math.prod(PRIMES[:k]))
        row[f"wrap{k}_{bits}"] = int(np.count_nonzero(dec != z))
        row[f"crt{k}_{bits}"] = rel(np.ldexp(dec, e) - ref, ref)
    row[f"peak_integer{bits}"] = float(np.max(np.abs(z)))


def measure(x: Float, w: Float, g: Float, t: int) -> dict[str, Record]:
    inputs = (x, w, g)
    names = ("Y", "dX", "dW")

    def pairs[T: (Float, Int)](a: T, b: T, c: T) -> tuple[tuple[T, T], ...]:
        return ((a, b), (c, b.T), (a.T, c))

    rows: dict[str, Record] = {}
    refs: list[Float] = []
    for name, (a, b) in zip(names, pairs(*inputs), strict=True):
        refs.append(a @ b)
        rows[name] = describe(a, b, refs[-1])
    for bits, bound in [(4, 7), (6, 31), (8, 127), (10, 511), (12, 2047), (13, 4095), (13, 3584)]:
        req: Scales = (limits(x, bound, t), limits(w, bound, t), limits(g, bound, t))
        scales = joint(req)
        mean, peak = slack(req, scales)
        for name, (a, b), ref, (ea, eb), (ra, rb) in zip(
            names, pairs(*inputs), refs, pairs(*scales), pairs(*req), strict=True
        ):
            row = rows[name]
            qa = encode(a, ea, t, bound)
            qb = encode(b, eb, t, bound)
            unit = units(ea, eb, t)
            if bits == 13:
                alt = bound == 3584
                z = refine(row, ref, qa, qb, ea, eb, t, 32 if alt else 64, "alt_" if alt else "")
                if not alt:
                    residues(row, qa, qb, z, unit, ref, bits)
                    row["mean_slack"] = mean
                    row["peak_slack"] = peak
                continue
            z = qa @ qb
            row[f"joint{bits}"] = rel(np.ldexp(z, unit) - ref, ref)
            if bits == 8:
                residues(row, qa, qb, z, unit, ref, bits)
                for method, da, db in [
                    ("tile8", ra, rb),
                    ("tensor8", np.full_like(ra, ra.max()), np.full_like(rb, rb.max())),
                    (
                        "outer8",
                        np.broadcast_to(ra.max(axis=1, keepdims=True), ra.shape),
                        np.broadcast_to(rb.max(axis=0, keepdims=True), rb.shape),
                    ),
                ]:
                    left = np.ldexp(encode(a, da, t, bound), expand(da, t))
                    right = np.ldexp(encode(b, db, t, bound), expand(db, t))
                    row[method] = rel(left @ right - ref, ref)
    return rows


def run(source: Path, dest: Path, t: int) -> None:
    with dest.open("x") as f:
        writer = None
        for path in sorted(source.glob("*.npz")):
            model, corpus, offset, layer, proj = path.stem.split("_")
            with np.load(path, allow_pickle=False) as file:
                x, w, g = (file[key].astype(np.float64) for key in ("x", "w", "g"))
            for product, row in measure(x, w, g, t).items():
                if not all(math.isfinite(v) for v in row.values()):
                    raise ValueError(path)
                if writer is None:
                    writer = csv.writer(f, lineterminator="\n")
                    writer.writerow(
                        ["model", "corpus", "offset", "layer", "proj", "product", "tile", *row]
                    )
                writer.writerow([model, corpus, offset, layer, proj, product, t, *row.values()])
            print(path.stem, flush=True)
            f.flush()


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
