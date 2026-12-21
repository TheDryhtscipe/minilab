"""Check the algebra against direct multiplication and sign enumeration."""

from itertools import product

import numpy as np
import pytest
from decompose import account, quantise, square


def test_exact_identity_and_independent_signs() -> None:
    a = np.array([[1.23, -0.4], [0.41, 1.0]])
    b = np.array([[0.2, 1.2], [0.35, 0.7]])
    ea, va = quantise(a, np.array([[0]]), 0, 2)
    eb, vb = quantise(b, np.array([[-1]]), 0, 2)
    np.testing.assert_allclose(ea, np.rint(a) - a)
    np.testing.assert_allclose(vb, np.ones((2, 2)) / 48)
    result = account(a, b, ea, eb, va, vb)
    ref = a @ b
    direct = np.sum(((a + ea) @ (b + eb) - ref) ** 2)
    assert result.actual == pytest.approx(float(direct))
    assert result.total() == pytest.approx(float(direct))
    total = 0.0
    for signs in product((-1.0, 1.0), repeat=8):
        s = np.array(signs).reshape(2, 2, 2)
        total += square((a + s[0] * ea) @ (b + s[1] * eb) - ref)
    assert result.diagonal == pytest.approx(total / 256)
    assert result.model == pytest.approx(float(np.sum(va @ (b * b) + (a * a) @ vb + va @ vb)))


def test_correlated_columns_and_cancellation() -> None:
    one = np.ones((2, 2))
    zero = np.zeros_like(one)
    v = one / 12
    r = account(one, one, one, zero, v, v)
    assert r.left_off == 8 and r.right_off == 0
    q = account(one, one, np.array([[1.0, -1.0], [1.0, -1.0]]), zero, v, v)
    assert q.left_off == -8 and q.actual == 0
    both = account(one, one, one, one, v, v)
    assert both.cross == 96 and both.actual == 144
