"""Test replay checks and distinguish guard costs from failures."""

from dataclasses import replace

import pytest
from guard_report import replay
from margin import score


def test_reconcile_decisions_and_cost() -> None:
    series = [
        (0.010, 0.0107),
        (0.005, 0.004),
        (0.0025, 0.002),
        (0.00125, 0.001),
        (0.000625, 0.0005),
        (0.0003125, 0.00025),
    ]
    grid = [score(series, t) for t in (0.010, 0.0106, 0.020)]
    counts = replay(series, grid)
    assert (counts.misses, counts.added, counts.remaining, counts.full) == (2, 1, 1, 0)
    assert (counts.exact, counts.under, counts.over) == (1, 2, 0)
    with pytest.raises(ValueError, match="mismatch"):
        replay(series, [replace(grid[0], conditional=0.015)])
    with pytest.raises(ValueError, match="curve"):
        replay([(float("nan"), 0.01), *series[1:]], grid)


def test_disjoint_guard_regimes() -> None:
    from guard_report import ratios

    direct, extra = ratios([(0.04, 0.04), (0.019, 0.023), (0.009, 0.008)])
    assert direct[1] == 1 and abs(direct[0] - 0.95 * 0.023 / 0.02) < 1e-12
    assert extra == (0.023 / 0.04, 0)
