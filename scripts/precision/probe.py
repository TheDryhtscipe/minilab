"""Small exact scale planner and arithmetic controls for dense, equally sized tiles."""

import numpy as np
from numpy.typing import NDArray

type Float = NDArray[np.float64]
type Int = NDArray[np.int64]
type Scales = tuple[Int, Int, Int]
PRIMES = (251, 241, 239, 233, 229)


def tiles(x: Float, t: int) -> Float:
    m, n = x.shape
    return x.reshape(m // t, t, n // t, t)


def limits(x: Float, bound: int, t: int) -> Int:
    maxima = np.abs(tiles(x, t)).max(axis=(1, 3))
    nz = maxima[maxima > 0]
    floor = float(nz.min()) if nz.size else 1.0
    return np.ceil(np.log2(np.maximum(maxima, floor) / bound)).astype(np.int64)


def aligned(x: Int, y: Int) -> bool:
    return bool(
        np.all(x - x[:, :1] == -(y - y[:1, :]).T[:1, :])
        and np.all(y - y[:1, :] == (y - y[:1, :])[:, :1])
    )


def slack(required: Scales, scales: Scales) -> tuple[float, int]:
    d = [q - p for p, q in zip(required, scales, strict=True)]
    assert all(v.min() >= 0 for v in d)
    return sum(float(v.mean()) for v in d) / 3, max(int(v.max()) for v in d)


def _plan(req: Scales, total: int, cap: int | None) -> Scales | None:
    # Vertex potentials U,V,W. Edges enforce lower bounds on V-U, W-V, U-W+C.
    a, b, c = req
    i, k = a.shape
    j = b.shape[1]
    u, v, w = np.zeros(i, dtype=np.int64), np.zeros(k, dtype=np.int64), np.zeros(j, dtype=np.int64)
    for _ in range(i + j + k):
        vv = np.maximum(v, (a + u[:, None]).max(axis=0))
        ww = np.maximum(w, (b + v[:, None]).max(axis=0))
        uu = np.maximum(u, (c - total + w[None, :]).max(axis=1))
        if cap is not None:
            uu = np.maximum(uu, (v[None, :] - a).max(axis=1) - cap)
            vv = np.maximum(vv, (w[None, :] - b).max(axis=1) - cap)
            ww = np.maximum(ww, (u[:, None] - c + total).max(axis=0) - cap)
        if np.array_equal(u, uu) and np.array_equal(v, vv) and np.array_equal(w, ww):
            return v[None, :] - u[:, None], w[None, :] - v[:, None], total + u[:, None] - w[None, :]
        u, v, w = uu, vv, ww
    return None  # A further strict increase implies a positive-weight cycle.


def joint(req: Scales) -> Scales:
    """Minimise mean excess exponent (equal tensor weights), then worst excess."""
    low = sum(int(x.min()) for x in req)
    high = sum(int(x.max()) for x in req)
    while low < high:
        mid = (low + high) // 2
        if _plan(req, mid, None) is None:
            low = mid + 1
        else:
            high = mid
    total = low
    scales = _plan(req, total, None)
    assert scales is not None
    low, high = 0, slack(req, scales)[1]
    while low < high:
        mid = (low + high) // 2
        candidate = _plan(req, total, mid)
        if candidate is None:
            low = mid + 1
        else:
            high = mid
            scales = candidate
    return scales


def digits(q: Float, radix: int) -> tuple[Float, Float]:
    hi = np.floor((q + radix // 2) / radix)
    lo = q - radix * hi
    return hi, lo


def karatsuba(x: Float, y: Float, radix: int) -> Float:
    # Binary64 is an exact integer simulator here. Bounds keep all results below 2**53.
    h, lo = digits(x, radix)
    u, v = digits(y, radix)
    for z in (h, lo, h + lo, u, v, u + v):
        if z.min() < -128 or z.max() > 127:
            raise ValueError("Operand exceeds signed INT8")
    if x.shape[1] > 131071 or radix not in (32, 64):
        raise ValueError("Outside the validated accumulation range")
    hh = h @ u
    ll = lo @ v
    return radix**2 * hh + radix * ((h + lo) @ (u + v) - hh - ll) + ll


def centre(x: Float, m: int) -> Float:
    return x - m * np.floor((x + m // 2) / m)


def crt(x: Float, y: Float, count: int) -> Float:
    """Reconstruct actual centred residue products incrementally, with small intermediates."""
    if not 1 <= count <= len(PRIMES) or x.shape[1] > 137438:
        raise ValueError("Outside the validated range")
    result = np.zeros((x.shape[0], y.shape[1]))
    m = 1
    for p in PRIMES[:count]:
        raw = centre(x, p) @ centre(y, p)
        digit = centre(centre(raw - result, p) * pow(m, -1, p), p)
        result += m * digit
        m *= p
    return centre(result, m)


def energy(x: Float, t: int) -> Float:
    return np.square(tiles(x, t)).sum(axis=(1, 3))


def score(h: Float, lo: Float, u: Float, v: Float, t: int) -> Float:
    """Predict omitted energy from operand tile norms alone, in physical units."""
    el = energy(lo, t)
    ev = energy(v, t)
    return (energy(h, t) @ ev + el @ (energy(u, t) + ev)) / t


def choose(
    ref: Float, coarse: Float, fine: Float, pred: Float, t: int, fraction: float
) -> dict[str, float]:
    correction = energy(fine - coarse, t).ravel()
    cost = energy(coarse - ref, t).ravel()
    gain = cost - energy(fine - ref, t).ravel()
    n = max(1, round(fraction * correction.size))
    idx = np.argsort(-pred.ravel(), kind="stable")[:n]
    top = np.argsort(-gain)[:n]
    total = float(correction.sum())
    den = float(np.square(ref).sum())
    return {
        "capture": float(correction[idx].sum() / total) if total else 0.0,
        "oracle": float(np.sort(correction)[-n:].sum() / total) if total else 0.0,
        "random": n / correction.size if total else 0.0,
        "error": float(np.sqrt(max(0.0, float(cost.sum() - gain[idx].sum())) / den)),
        "ideal_error": float(np.sqrt(max(0.0, float(cost.sum() - gain[top].sum())) / den)),
    }
