"""Replay input gradient products on verified native and explicitly cast weight grids."""

import csv
import hashlib
import sys
from dataclasses import astuple, dataclass, fields
from itertools import product
from math import isfinite, sqrt
from pathlib import Path

import numpy as np
from allocation.forecast import grid
from horizons.spacing import factor
from precision.probe import Float, Int, joint, limits
from transfer.margin import cases

# Significand width including the leading bit, minimum step exponent, largest value.
FORMATS = {
    "fp32": (24, -149, float.fromhex("0x1.fffffep127")),
    "fp16": (11, -24, 65504.0),
    "bf16": (8, -133, float.fromhex("0x1.fep127")),
    "e4m3": (4, -9, 448.0),
}
NATIVE = {
    "14": "fp16",
    "70": "fp16",
    "160": "fp16",
    "gpt2": "fp32",
    "smol": "bf16",
    "qwen": "bf16",
    "neo": "bf16",
}


def products() -> dict[str, tuple[str, ...]]:
    entries: dict[str, tuple[str, ...]] = {}
    for key, fmt in NATIVE.items():
        if key.isdigit():
            offsets = (12288, 16384) if key == "160" else (0, 8192)
            layers = (0, 5, 11) if key == "160" else (0, 2, 5)
            names = {
                f"{key}_{c}_{s}_{i}_{op}"
                for c, s, i, op in product(
                    ("wiki", "play"), offsets, layers, ("up", "down", "qkv", "out")
                )
            }
        elif key in ("gpt2", "smol"):
            names = grid(key)
        else:
            names = cases(key)
        for name in sorted(names):
            entries[name] = tuple(FORMATS) if key == "gpt2" else (fmt,)
    return entries


def spacing(w: Float, fmt: str) -> Int:
    bits, floor, _ = FORMATS[fmt]
    exponents = np.maximum(np.frexp(w)[1].astype(np.int64) - bits, floor)
    exponents[w == 0] = floor
    return exponents


def cast_grid(w: Float, fmt: str) -> Float:
    if not np.all(np.isfinite(w)) or np.max(abs(w)) > FORMATS[fmt][2]:
        raise ValueError("Weight outside finite range")
    step = np.exp2(spacing(w, fmt).astype(np.float64))
    return np.rint(w / step) * step


@dataclass(frozen=True)
class Row:
    bits: int
    base: float
    previous: float
    rms: float
    lattice: float
    energy: float
    error: float
    extra: float


def measure(a: Float, b: Float, u: Int, v: Int, fmt: str, t: int) -> list[Row]:
    ref = a @ b
    norm2 = float(np.sum(ref * ref))
    if not 0 < norm2 < float("inf"):
        raise ValueError("Invalid reference norm")
    left = (a * a).sum(axis=0)
    right = (b * b).sum(axis=1)
    va = (np.exp2(2.0 * u).sum(axis=0) * (t / 12)).repeat(t)
    vb = (np.exp2(2.0 * v).sum(axis=1) * (t / 12)).repeat(t)
    alpha = float(va @ right + left @ vb)
    beta = float(va @ vb)

    def rms(p: int) -> float:
        q = 4.0 ** (-p)
        return sqrt(q * (alpha + q * beta) / norm2)

    exps = v.repeat(t, 0).repeat(t, 1)
    shift = exps - spacing(b, fmt)
    zero = b == 0
    # Precompute only the powers of two present across the three candidate levels.
    low, high = int(shift.min()) - 6, int(shift.max()) - 4
    table = np.array([factor(2.0**j) for j in range(low, high + 1)])
    x = np.exp2(u.astype(np.float64) - 4).repeat(t, 0).repeat(t, 1)
    y = np.exp2(exps.astype(np.float64) - 4)
    errors: list[float] = []
    corrected: list[tuple[float, float]] = []
    for p in range(4, 8):
        aq = np.rint(a / x) * x
        bq = np.rint(b / y) * y
        diff = aq @ bq - ref
        errors.append(sqrt(float(np.sum(diff * diff)) / norm2))
        if p <= 6:
            relative = table[shift - p - low]
            relative[zero] = 0.0
            grid_sum = (relative * (y * y / 12)).sum(axis=1)
            weight_sum = ((bq - b) ** 2).sum(axis=1)
            grad = va * (4.0 ** (-p))
            gradient_part = float(grad @ right)
            scale = left + grad
            corrected.append(
                (
                    sqrt((gradient_part + float(scale @ grid_sum)) / norm2),
                    sqrt((gradient_part + float(scale @ weight_sum)) / norm2),
                )
            )
            del relative
        x /= 2
        y /= 2
    if not all(isfinite(e) and e > 0 for e in errors):
        raise ValueError("Invalid measured error")
    return [
        Row(p, rms(0), rms(p - 1), rms(p), *corrected[p - 4], errors[p - 4], errors[p - 3])
        for p in (4, 5, 6)
    ]


def run(base: Path, old: Path, prior: Path, dest: Path, job: int, parts: int) -> None:
    if not 0 <= job < parts:
        raise ValueError("Unknown partition")
    # Spread each model and projection across workers.
    ordered = sorted(products().items(), key=lambda item: hashlib.sha256(item[0].encode()).digest())
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            ["case", "source", "format", "changed", "plan", *(field.name for field in fields(Row))]
        )
        for name, formats in ordered[job::parts]:
            key = name.split("_")[0]
            if key.isdigit():
                folder = base / ("holdout" if key == "160" else "data")
            else:
                folder = (old if key in ("gpt2", "smol") else prior) / f"maps_{key}"
            path = folder / f"{name}.npz"
            with path.open("rb") as src:
                stamp = hashlib.file_digest(src, "sha256").hexdigest()
            with np.load(path, allow_pickle=False) as data:
                x, w, g = [data[k].astype(np.float64) for k in ("x", "w", "g")]
            if g.shape[0] != 256 or (x.shape[1], g.shape[1]) != w.shape:
                raise ValueError(f"Unexpected shape for {name}")
            lx, lg = limits(x, 127, 32), limits(g, 127, 32)
            for fmt in formats:
                b = cast_grid(w.T, fmt)
                changed = int(np.count_nonzero(w.T != b))
                if fmt == NATIVE[key] and changed:
                    raise ValueError(f"Unexpected native precision {name}, {changed} values")
                req = lx, limits(b.T, 127, 32), lg
                for plan, (_, s, u) in (("joint", joint(req)), ("tile", req)):
                    for row in measure(g, b, u, s.T, fmt, 32):
                        out.writerow([name, stamp, fmt, changed, plan, *astuple(row)])
            f.flush()
            print(name, flush=True)


if __name__ == "__main__":
    run(
        Path(sys.argv[1]),
        Path(sys.argv[2]),
        Path(sys.argv[3]),
        Path(sys.argv[4]),
        int(sys.argv[5]),
        int(sys.argv[6]),
    )
