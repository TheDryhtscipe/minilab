"""Exploratory input substitutions and cancellation diagnostic for fused QKV dX."""

import csv
import sys
from pathlib import Path

import numpy as np
from probe import Float, joint, karatsuba, limits
from replay import encode, expand, rel


def bf16(x: Float) -> Float:
    """Round finite float32 inputs to nearest, ties to even, before a wide dot."""
    words = x.astype(np.float32).view(np.uint32)
    rounded = (words + 0x7FFF + ((words >> 16) & 1)) & 0xFFFF0000
    return rounded.view(np.float32).astype(np.float64)


def cancellation(g: Float, wt: Float) -> float:
    """RMS Frobenius norm under independent random inner signs divided by true norm."""
    energy = np.square(g).sum(axis=0) @ np.square(wt).sum(axis=1)
    return float(np.sqrt(energy) / np.linalg.norm(g @ wt))


def tiled_product(x: Float, y: Float, t: int) -> Float:
    """Pay for scale alignment after every contracting tile of the split product."""
    a, b = limits(x, 4095, t), limits(y, 4095, t)
    q, p = encode(x, a, t, 4095), encode(y, b, t, 4095)
    result = np.zeros((x.shape[0], y.shape[1]))
    for i in range(a.shape[1]):
        strip = slice(i * t, (i + 1) * t)
        partial = karatsuba(q[:, strip], p[strip, :], 64)
        result += np.ldexp(partial, expand(a[:, i : i + 1] + b[i : i + 1, :], t))
    direct = np.ldexp(q, expand(a, t)) @ np.ldexp(p, expand(b, t))
    np.testing.assert_allclose(result, direct, rtol=1e-11, atol=1e-15)
    return result


def run(root: Path, dest: Path, t: int) -> None:
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "model",
                "corpus",
                "offset",
                "layer",
                "scheme",
                "g_only",
                "w_only",
                "both",
                "bf16",
                "signed_ratio",
                "ref_norm",
                "absolute_error",
                "tile13",
            ]
        )
        for data in ("data", "holdout"):
            for path in sorted((root / data).glob("*_qkv.npz")):
                with np.load(path, allow_pickle=False) as file:
                    x, w, g = (file[key].astype(np.float64) for key in ("x", "w", "g"))
                ref = g @ w.T
                reduced = bf16(g) @ bf16(w.T)
                local = tiled_product(g, w.T, t)
                a, b, c = (limits(z, 127, t) for z in (x, w, g))
                _, p, q = joint((a, b, c))
                ratio = cancellation(g, w.T)
                for scheme, ew, eg in [("tile", b, c), ("joint", p, q)]:
                    qw = np.ldexp(encode(w, ew, t, 127), expand(ew, t))
                    qg = np.ldexp(encode(g, eg, t, 127), expand(eg, t))
                    delta = qg @ qw.T - ref
                    out.writerow(
                        [
                            *path.stem.split("_")[:4],
                            scheme,
                            rel(qg @ w.T - ref, ref),
                            rel(g @ qw.T - ref, ref),
                            rel(delta, ref),
                            rel(reduced - ref, ref),
                            ratio,
                            np.linalg.norm(ref),
                            np.linalg.norm(delta),
                            rel(local - ref, ref),
                        ]
                    )


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
