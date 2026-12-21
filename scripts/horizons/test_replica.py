"""Check reserved windows and the two branches of the decision rule."""

import pytest
from forecast_check import offsets, width


def test_reserve_is_disjoint() -> None:
    assert len(offsets()) == 32
    assert min(offsets()) > 66048 + 256 and max(offsets()) == 83968
    assert min(b - a for a, b in zip(offsets()[:-1], offsets()[1:], strict=True)) >= 257


def test_new_bits_can_create_or_remove_a_failure() -> None:
    assert width(0.004, 0.008, 0.005, 0.006, 0.002) == pytest.approx(0.001)
    assert width(0.004, 0.008, 0.007, 0.006, 0.002) == 0.0
    assert width(0.004, 0.008, 0.007, 0.006, 0.0065) == pytest.approx(0.0025)


def test_cost_in_the_predicted_band_and_failures() -> None:
    from audit import band

    # An extra bit can cost precision even when there was no miss.
    r = band(0.004, 0.008, 0.005, 0.006, 0.0052, 0.003)
    assert r.miss and r.warn and not r.remaining and r.add
    assert r.before == pytest.approx(0.001)
    assert r.after == pytest.approx(0.006 / 0.95 - 0.004)
    s = band(0.004, 0.008, 0.005, 0.0049, 0.0046, 0.003)
    assert not s.miss and not s.warn and s.add and not s.remaining
    with pytest.raises(ValueError, match="band"):
        band(0.005, 0.004, 0.005, 0.006, 0.006, 0.003)
