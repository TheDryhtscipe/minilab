"""Check the interval audit and the fixed grid against independent scoring."""

from dataclasses import replace

import numpy as np
import pytest
from allocation.forecast import forecasts, guard
from margin import audit, curve, score


def test_same_recommendations_as_original_replay() -> None:
    rng = np.random.default_rng(41)
    a, b = rng.normal(size=(4, 6)), rng.normal(size=(6, 8))
    u = np.array([[-2, -1, -3], [-3, -4, -5]])
    v = np.array([[-3, -2, -1, -4], [0, -1, -3, -2], [0, -2, -3, -4]])
    series = curve(a, b, u, v, 2)
    for expected in forecasts(a, b, u, v, 2):
        p = expected.predicted
        row = score(series, expected.tolerance)
        assert (row.bits, row.observed) == (p, expected.observed)
        assert row.error == expected.at_prediction
        assert row.full == expected.with_guard
        assert row.add == guard(expected.base_rms, p, expected.tolerance)


def test_guard_can_fail_between_published_thresholds() -> None:
    # At p=0, a target just above .010/.95 selects no guard but misses.
    # At p=1 or higher the realised errors are below the model.
    series = [
        (0.010, 0.0107),
        (0.005, 0.004),
        (0.0025, 0.002),
        (0.00125, 0.001),
        (0.000625, 0.0005),
        (0.0003125, 0.00025),
    ]
    rows = audit(series)
    assert rows["conditional"].width > 0
    assert rows["conditional"].width < rows["plain"].width
    assert rows["full"].width == 0
    witness = rows["conditional"].witness
    assert 0.010 / 0.95 < witness < 0.0107
    assert score(series, witness).conditional > witness


def test_universal_extra_bit_is_checked_separately() -> None:
    series = [(0.004, 0.003), (0.002, 0.011), (0.001, 0.0009), (0.0005, 0.0003)]
    risks = audit(series)
    assert risks["full"].width > 0 and risks["conditional"].width > 0


def test_stress_cases_are_separate() -> None:
    from margin import cases, plans

    expected = {f"stress_wiki_{33792 + j * 512}_0_down" for j in range(64)}
    assert cases("stress") == expected
    assert plans("stress") == {(name, "joint") for name in expected}
    assert len(plans("neo")) == len(plans("qwen")) == 108
    assert ("neo_play_24576_0_qkv", "tuned") in plans("neo")


def test_replay_with_fresh_product() -> None:
    from margin import verify

    # The two rounded factors give a nonzero discrepancy at the chosen precision.
    a = np.ones((2, 2)) * 0.99
    b = np.ones((2, 2)) * 0.99
    u = np.array([[-3]])
    series = curve(a, b, u, u, 2)
    row = score(series, 0.02)
    verify(a, b, u, u, 2, row)
    with pytest.raises(ArithmeticError, match="mismatch"):
        verify(a, b, u, u, 2, replace(row, conditional=0.0))
