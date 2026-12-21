"""Verify the finite grid variance, exact residual correction, and guard intervals."""

import numpy as np
import pytest
from spacing import correction, factor, interval


def test_finite_grid_including_ties_and_exact_levels() -> None:
    for n in (1, 2, 4, 8, 16, 256):
        d = np.arange(n, dtype=np.float64) / n
        assert factor(float(n)) == pytest.approx(12 * np.mean((d - np.rint(d)) ** 2))
    assert factor(0.5) == 0.0
    assert factor(2.0) == 1.5


def test_cached_weight_error_and_mixed_term() -> None:
    a = np.array([[1.0, 2.0], [0.5, 0.25]])
    b = np.array([[0.5, 1.0], [2.5, 3.0]])
    u = np.array([[0]])
    result = correction(a, b, u, u, 0, 2)
    # Each row has one tie, one integer and predicted variance 2/12.
    expected = ((a * a).sum() + 4 / 12) * (0.25 - 2 / 12)
    assert result.shift == pytest.approx(float(expected))
    assert result.zero == 0.5 and result.tie == 0.5


def test_interval_excludes_prediction_switch() -> None:
    assert interval(0.01, 0.02, 0.012, 0.015) == pytest.approx(0.003)
    assert interval(0.01, 0.02, 0.012, 0.024) == pytest.approx(0.008)
    assert interval(0.01, 0.02, 0.012, 0.011) == 0.0


def test_eight_bit_significand_support_and_observed_frequency() -> None:
    from bins import finite, profile

    for n in (1, 2, 4, 128, 256, 512, 2048):
        values = np.arange(128, 256, dtype=np.float64) / n
        assert finite(float(n)) == pytest.approx(12 * np.mean((values - np.rint(values)) ** 2))
    assert abs(finite(512.0) - factor(512.0)) > 0.7
    w = np.array([[0.25, 129.0 / 512], [130.0 / 512, 131.0 / 512]])
    record = profile(w)[0]
    assert record.count == 4 and record.observed == 1.5 and record.ratio == 2
