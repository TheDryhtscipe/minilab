"""Exact small cases, including an exhaustive check over compatible schedules."""

from itertools import product

import numpy as np
import pytest
from budget import best, estimate, measure
from precision.probe import joint


def test_variance_matches_discrete_noise_and_bound_covers_corners() -> None:
    a, b = np.array([[2.0, 3.0]]), np.array([[1.0], [-0.5]])
    u, v = np.array([[1, -1]]), np.array([[0], [-2]])
    s = estimate(a, b, u, v, 1)
    # Equal probability signs at +/- step/sqrt(12) reproduce the two moments exactly.
    for p in (0, 3):
        sq: list[float] = []
        for signs in product([-1.0, 1.0], repeat=4):
            da = np.ldexp(np.array([signs[:2]]), u - p)
            db = np.ldexp(np.array([signs[2:]]).T, v - p)
            for d in (2.0, 12**0.5):
                err = float(np.abs(((a + da / d) @ (b + db / d) - a @ b) / (a @ b)).item())
                if d == 2.0:
                    assert err <= s.bound(p) + 1e-12
                else:
                    sq.append(err**2)
        assert s.rms(p) ** 2 == pytest.approx(sum(sq) / len(sq))
    flipped = estimate(a, np.abs(b).astype(np.float64), u, v, 1)
    assert s.cancellation == pytest.approx(7 * flipped.cancellation)
    assert s.rms(2) == pytest.approx(7 * flipped.rms(2))


def test_exact_rounded_product_can_beat_model() -> None:
    a, b = np.array([[1.0, 1.0]]), np.array([[1.0], [-0.75]])
    u, v = np.zeros_like(a, dtype=np.int64), np.zeros_like(b, dtype=np.int64)
    s = estimate(a, b, u, v, 1)
    assert measure(a, b, u, v, 1, 0.01)[0] == 2
    assert s.bits(0.01) > 2
    with pytest.raises(ValueError, match="zero product"):
        estimate(a, np.array([[1.0], [-1.0]]), u, v, 1)


def test_optimum_matches_enumeration() -> None:
    # One token block, two input columns and two QKV columns. Pin U=0.
    a = np.array([[0, 0]])
    b = np.array([[0, 1], [2, 0]])
    c = np.array([[0, 0]])
    g = np.array([[50.0, 2.0]])
    w = np.array([[66.0, 230.0], [450.0, 12.0]])
    req = a, b, c
    for p in (0, 3):
        values: list[float] = []
        for v0, v1, w0, w1 in product(range(3), repeat=4):
            v, r = np.array([[v0, v1]]), np.array([[w0, w1]])
            q, s = r - v.T, 2 - r
            if np.all(q >= b) and np.all(s >= c):
                values.append(estimate(g, w.T, s, q.T, 1).rms(p))
        x, y, z = best(req, joint(req), g, w, 1, p)
        assert np.all(x[:, :, None] + y[None, :, :] + z[:, None, :] == 2)
        assert all(np.all(t >= lower) for t, lower in zip((x, y, z), req, strict=True))
        assert estimate(g, w.T, z, y.T, 1).rms(p) == pytest.approx(min(values))
        assert max(values) > min(values)


def test_nonunit_tiles_and_cost_on_other_products() -> None:
    from budget import other_errors

    a = np.arange(8, dtype=np.float64).reshape(2, 4) + 0.4
    b = np.arange(16, dtype=np.float64).reshape(4, 4) + 0.25
    g = a.copy()
    u = np.array([[0, 1]])
    v = np.array([[1, 0], [0, 1]])
    x = estimate(a, b, u, v, 2)
    f, h = (np.exp2(e.repeat(2, 0).repeat(2, 1)) for e in (u, v))
    denom = float(np.linalg.norm(a @ b))
    variance = ((f * f) @ (b * b) + (a * a) @ (h * h)) / 12 + ((f * f) @ (h * h)) / 144
    assert x.rms(0) == pytest.approx(float(variance.sum()) ** 0.5 / denom)
    bound = (np.abs(a) @ h + f @ np.abs(b)) / 2 + f @ h / 4
    assert x.bound(0) == pytest.approx(float(np.linalg.norm(bound)) / denom)
    y, dw = other_errors(a, b, g, (u, v, u), 2)
    aq, bq = np.rint(a / f) * f, np.rint(b / h) * h
    assert y == pytest.approx(float(np.linalg.norm(aq @ bq - a @ b)) / denom)
    assert dw == pytest.approx(float(np.linalg.norm(aq.T @ aq - a.T @ a) / np.linalg.norm(a.T @ a)))
