"""Local precision for dX, with independent or compatible dyadic scales."""

import csv
import sys
from dataclasses import dataclass
from importlib import import_module
from itertools import product
from math import sqrt
from pathlib import Path
from typing import Protocol, cast

import numpy as np
from precision.probe import Float, Int, Scales, joint, limits, tiles


@dataclass(frozen=True)
class Estimate:
    cancellation: float
    alpha: float
    beta: float
    linear: float
    quadratic: float
    overlap: float

    def rms(self, p: int) -> float:
        q = 4.0 ** (-p)
        return sqrt(q * (self.alpha + q * self.beta))

    def bound(self, p: int) -> float:
        q = 2.0 ** (-p)
        return q * sqrt(self.linear**2 + q * (2 * self.overlap + q * self.quadratic**2))

    def bits(self, tol: float, robust: bool = False) -> int:
        evaluate = self.bound if robust else self.rms
        return next(p for p in range(54) if evaluate(p) <= tol)


def norm(a: Float) -> float:
    return float(np.linalg.norm(a))


def estimate(a: Float, b: Float, u: Int, v: Int, t: int) -> Estimate:
    """The model is exact for independent zero mean errors of variance step²/12."""
    denom = norm(a @ b)
    if denom == 0:
        raise ValueError("Relative error is undefined for a zero product")
    f, h = np.exp2(u.astype(np.float64)), np.exp2(v.astype(np.float64))
    left, right = (a * a).sum(axis=0), (b * b).sum(axis=1)
    cancellation = sqrt(float(left @ right)) / denom
    alpha = (
        t
        / 12
        * float(
            (f * f).sum(axis=0) @ right.reshape(-1, t).sum(axis=1)
            + (h * h).sum(axis=1) @ left.reshape(-1, t).sum(axis=1)
        )
    )
    beta = t**3 / 144 * float((f * f).sum(axis=0) @ (h * h).sum(axis=1))
    # Absolute per-entry envelopes. Repeat across each tile only after contraction.
    x = np.abs(tiles(a, t)).sum(axis=3).reshape(a.shape[0], -1)
    y = np.abs(tiles(b, t)).sum(axis=1).reshape(-1, b.shape[1])
    linear = ((x @ h).repeat(t, axis=1) + (f @ y).repeat(t, axis=0)) / 2
    quadratic = (t * (f @ h) / 4).repeat(t, axis=0).repeat(t, axis=1)
    return Estimate(
        cancellation,
        alpha / denom**2,
        beta / denom**2,
        norm(linear) / denom,
        norm(quadratic) / denom,
        float((linear * quadratic).sum()) / denom**2,
    )


def measure(a: Float, b: Float, u: Int, v: Int, t: int, tol: float) -> tuple[int, float, float]:
    """Scan from zero. Realised error need not decrease at each refinement."""
    ref = a @ b
    denom = norm(ref)
    if denom == 0:
        raise ValueError("Relative error is undefined for a zero product")
    x = np.exp2(u.astype(np.float64))[:, None, :, None]
    y = np.exp2(v.astype(np.float64))[:, None, :, None]
    first = 0.0
    for p in range(25):
        aq = (np.rint(tiles(a, t) / x) * x).reshape(a.shape)
        bq = (np.rint(tiles(b, t) / y) * y).reshape(b.shape)
        err = norm(aq @ bq - ref) / denom
        if p == 0:
            first = err
        if err <= tol:
            return p, first, err
        x /= 2
        y /= 2
    raise ValueError("Precision search exceeded 24 extra bits")


class Solution(Protocol):
    success: bool
    x: Float
    fun: float


class Optimise(Protocol):
    def linprog(
        self,
        c: Float,
        *,
        A_ub: object,
        b_ub: Float,
        bounds: list[tuple[float | None, float | None]],
        method: str,
    ) -> Solution: ...


class Sparse(Protocol):
    def coo_matrix(
        self, data: tuple[list[float], tuple[list[int], list[int]]], shape: tuple[int, int]
    ) -> object: ...


def best(req: Scales, plan: Scales, g: Float, w: Float, t: int, p: int) -> Scales:
    """Minimise predicted dX variance at fixed compatible total via convex edge costs."""
    a, b, c = req
    ni, nk = a.shape
    nj = b.shape[1]
    total = sum(int(e[0, 0]) for e in plan)
    # Each edge has value offset + potential[head] - potential[tail].
    # Under compatibility, the product of the noise variances depends only on X's edge.
    slack = total - a[:, :, None] - b[None, :, :] - c[:, None, :]
    if slack.min() < 0:
        raise ValueError("Infeasible triangle")
    ca = t**3 * nj / 144 * np.exp2(2.0 * (total - a - 2 * p))
    cb = t / 12 * np.exp2(2.0 * (b - p)) * (g * g).reshape(-1, nj, t).sum(axis=(0, 2))
    cc = t / 12 * np.exp2(2.0 * (c - p)) * (w * w).reshape(-1, nj, t).sum(axis=(0, 2))
    n = ni + nk + nj
    weights: list[float] = []
    rhs: list[float] = []
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []

    def constrain(r: float, terms: list[tuple[int, float]]) -> None:
        for col, val in terms:
            rows.append(len(rhs))
            cols.append(col)
            vals.append(val)
        rhs.append(r)

    def edge(tail: int, head: int, lower: int, width: int, weight: float, base: float) -> None:
        # Enforce the exponent lower bound. Triangle sums imply the upper bound.
        constrain(-lower, [(tail, 1.0), (head, -1.0)])
        idx = n + len(weights)
        weights.append(weight)
        # Epigraph of the linear interpolation of base**(edge - minimum).
        for h in range(max(1, width)):
            z = base**h
            slope = z * (base - 1)
            constrain(slope * (h + lower) - z, [(head, slope), (tail, -slope), (idx, -1.0)])

    for i, k in np.ndindex(a.shape):
        edge(i, ni + k, int(a[i, k]), int(slack[i, k, :].min()), float(ca[i, k]), 0.25)
    for k, j in np.ndindex(b.shape):
        edge(ni + k, ni + nk + j, int(b[k, j]), int(slack[:, k, j].min()), float(cb[k, j]), 4.0)
    for i, j in np.ndindex(c.shape):
        edge(ni + nk + j, i, int(c[i, j]) - total, int(slack[i, :, j].min()), float(cc[i, j]), 4.0)
    objective = np.concatenate([np.zeros(n), np.array(weights) / sum(weights)])
    matrix = cast(Sparse, import_module("scipy.sparse")).coo_matrix(
        (vals, (rows, cols)), shape=(len(rhs), objective.size)
    )
    bounds: list[tuple[float | None, float | None]] = (
        [(0.0, 0.0)] + [(None, None)] * (n - 1) + [(0.0, None)] * len(weights)
    )
    result = cast(Optimise, import_module("scipy.optimize")).linprog(
        objective, A_ub=matrix, b_ub=np.array(rhs), bounds=bounds, method="highs-ds"
    )
    if not result.success:
        raise ArithmeticError("Scale optimisation failed")
    potentials = np.rint(result.x[:n]).astype(np.int64)
    u, v, r = potentials[:ni], potentials[ni : ni + nk], potentials[ni + nk :]
    x, y, z = v[None, :] - u[:, None], r[None, :] - v[:, None], total + u[:, None] - r[None, :]
    if (x < a).any() or (y < b).any() or (z < c).any():
        raise ArithmeticError("Rounded potentials would clip")
    actual = float(
        (ca * np.exp2(2.0 * (a - x))).sum()
        + (cb * np.exp2(2.0 * (y - b))).sum()
        + (cc * np.exp2(2.0 * (z - c))).sum()
    ) / sum(weights)
    if not np.isclose(result.fun, actual, atol=1e-8, rtol=1e-7):
        raise ArithmeticError("Rounded plan missed the LP objective")
    return x, y, z


def choose_plan(req: Scales, plan: Scales, g: Float, w: Float, t: int, tol: float) -> Scales:
    # Independent tile units give a lower bound for every feasible plan.
    lower = estimate(g, w.T, req[2], req[1].T, t).bits(tol)
    upper = estimate(g, w.T, plan[2], plan[1].T, t).bits(tol)
    for p in range(lower, upper + 1):
        scales = best(req, plan, g, w, t, p)
        s = estimate(g, w.T, scales[2], scales[1].T, t)
        if s.rms(p) <= tol:
            return scales
    raise ArithmeticError("Optimised planner failed to match initial schedule")


def other_errors(x: Float, w: Float, g: Float, scales: Scales, t: int) -> tuple[float, float]:
    """Cost of retuning the common plan for dX, measured at base precision."""

    def rounded(mat: Float, expo: Int) -> Float:
        f = np.exp2(expo.astype(np.float64))[:, None, :, None]
        return (np.rint(tiles(mat, t) / f) * f).reshape(mat.shape)

    a, b, c = scales
    u, v, r = rounded(x, a), rounded(w, b), rounded(g, c)
    y, dw = x @ w, x.T @ g
    return norm(u @ v - y) / norm(y), norm(u.T @ r - dw) / norm(dw)


def run(folder: Path, dest: Path, small: bool) -> None:
    t, tol = 32, 0.01
    sizes = (14, 70) if small else (160,)
    offsets = (0, 8192) if small else (12288, 16384)
    blocks = (0, 2, 5) if small else (0, 5, 11)
    expected = {
        f"{n}_{corpus}_{off}_{block}_{proj}"
        for n, corpus, off, block, proj in product(
            sizes, ("wiki", "play"), offsets, blocks, ("qkv", "out", "up", "down")
        )
    }
    cases = sorted(
        p for n in sizes for p in folder.glob(f"{n}_*.npz") if p.stem != f"{n}_wiki_1024_2_out"
    )
    if {case.stem for case in cases} != expected:
        raise ValueError("Unexpected trace grid")
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "case",
                "plan",
                "cancellation",
                "alpha",
                "beta",
                "rms0",
                "bound0",
                "predicted",
                "sufficient",
                "observed",
                "err0",
                "err_p",
                "y0",
                "dw0",
            ]
        )
        for case in cases:
            with np.load(case, allow_pickle=False) as data:
                x, w, g = (data[n].astype(np.float64) for n in ("x", "w", "g"))
            req = limits(x, 127, t), limits(w, 127, t), limits(g, 127, t)
            plan = joint(req)
            choices = {"tile": req, "joint": plan}
            if case.stem.endswith("qkv"):
                choices["optimal"] = choose_plan(req, plan, g, w, t, tol)
            for name, (a, b, c) in choices.items():
                est = estimate(g, w.T, c, b.T, t)
                bits, first, err = measure(g, w.T, c, b.T, t, tol)
                if bits > est.bits(tol, True) or first > est.bound(0) or err > est.bound(bits):
                    raise ArithmeticError("Envelope violation")
                out.writerow(
                    [
                        case.stem,
                        name,
                        est.cancellation,
                        est.alpha,
                        est.beta,
                        est.rms(0),
                        est.bound(0),
                        est.bits(tol),
                        est.bits(tol, True),
                        bits,
                        first,
                        err,
                        *(
                            other_errors(x, w, g, (a, b, c), t)
                            if case.stem.endswith("qkv")
                            else ("", "")
                        ),
                    ]
                )
            print(case.stem, flush=True)


if __name__ == "__main__":
    if sys.argv[3:] not in ([], ["small"]):
        raise ValueError("Expected small or no third argument")
    run(Path(sys.argv[1]), Path(sys.argv[2]), bool(sys.argv[3:]))
