"""Check the retrospectively selected final QKV input gradient on an additional model."""

import csv
import sys
from itertools import product
from pathlib import Path

import numpy as np
from probe import Float, joint, karatsuba, limits
from replay import Record, encode, expand, rel, units


def compare(x: Float, w: Float, g: Float, t: int) -> dict[str, Record]:
    a, b, c = limits(x, 127, t), limits(w, 127, t), limits(g, 127, t)
    aa, bb, cc = joint((a, b, c))
    f, h, j = joint((limits(x, 4095, t), limits(w, 4095, t), limits(g, 4095, t)))
    rows: dict[str, Record] = {}
    for name, u, v, r, s, e, k, lhs, rhs in [
        ("Y", x, w, a, b, aa, bb, f, h),
        ("dX", g, w.T, c, b.T, cc, bb.T, j, h.T),
        ("dW", x.T, g, a.T, c, aa.T, cc, f.T, j),
    ]:
        ref = u @ v
        tile = np.ldexp(encode(u, r, t, 127), expand(r, t)) @ np.ldexp(
            encode(v, s, t, 127), expand(s, t)
        )
        reuse = np.ldexp(encode(u, e, t, 127) @ encode(v, k, t, 127), units(e, k, t))
        row: Record = {"joint8": rel(reuse - ref, ref), "tile8": rel(tile - ref, ref)}
        if name == "dX":
            q, p = encode(u, lhs, t, 4095), encode(v, rhs, t, 4095)
            z = karatsuba(q, p, 64)
            np.testing.assert_array_equal(z, q @ p)
            row["fine"] = rel(np.ldexp(z, units(lhs, rhs, t)) - ref, ref)
        rows[name] = row
    return rows


def run(folder: Path, dest: Path, t: int) -> None:
    paths = sorted(folder.glob("160_*.npz"))
    expected = {
        f"160_{corpus}_{offset}_{block}_{proj}"
        for corpus, offset, block, proj in product(
            ["play", "wiki"], [12288, 16384], [0, 5, 11], ["out", "up", "down", "qkv"]
        )
    }
    found = {p.stem for p in paths}
    if found != expected:
        raise ValueError(
            f"Holdout missing {sorted(expected - found)}, extra {sorted(found - expected)}"
        )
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
                "joint8",
                "tile8",
                "fine",
                "routed_joint",
                "routed_tile",
            ]
        )
        for path in paths:
            key = path.stem.split("_")
            with np.load(path, allow_pickle=False) as data:
                x, w, g = (data[n].astype(np.float64) for n in ("x", "w", "g"))
            for name, row in compare(x, w, g, t).items():
                target = key[3:] == ["11", "qkv"] and name == "dX"
                out.writerow(
                    [
                        *key,
                        name,
                        t,
                        row["joint8"],
                        row["tile8"],
                        row.get("fine", ""),
                        row["fine"] if target else row["joint8"],
                        row["fine"] if target else row["tile8"],
                    ]
                )
            print(path.stem, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
