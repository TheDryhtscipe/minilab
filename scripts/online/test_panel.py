"""Test native grids, subnormals, ties and matched local references."""

import numpy as np
import pytest
from horizons.spacing import correction
from panel import FORMATS, cast_grid, measure, products, spacing
from qkv.budget import estimate


def test_floating_grids() -> None:
    samples = np.array([[0.0, 2.0**-25, 2.0**-24, 1.0625, 1.1875, 0.002, 0.23456, -0.23]])
    half = cast_grid(samples, "fp16")
    np.testing.assert_array_equal(half, samples.astype(np.float16).astype(np.float64))
    np.testing.assert_array_equal(
        cast_grid(samples, "e4m3")[0, :6], [0.0, 0.0, 0.0, 1.0, 1.25, 2.0**-9]
    )
    assert spacing(samples, "bf16")[0, 3] == -7
    assert spacing(samples, "fp16")[0, 1] == -24
    assert cast_grid(np.array([[448.0]]), "e4m3")[0, 0] == 448.0
    with pytest.raises(ValueError, match="range"):
        cast_grid(np.array([[449.0]]), "e4m3")


def test_old_eight_bit_correction_and_prediction() -> None:
    rng = np.random.default_rng(110)
    a = rng.normal(size=(8, 8))
    b = cast_grid(rng.normal(size=(8, 8)), "bf16")
    u = rng.integers(-6, -2, size=(4, 4))
    v = rng.integers(-5, -1, size=(4, 4))
    forecasts = measure(a, b, u, v, "bf16", 2)
    base = estimate(a, b, u, v, 2)
    for row in forecasts:
        p = row.bits
        change = correction(a, b, u, v, p, 2)
        ref2 = np.linalg.norm(a @ b) ** 2
        assert row.rms == pytest.approx(base.rms(p))
        assert row.lattice**2 == pytest.approx(base.rms(p) ** 2 + change.lattice / ref2)
        assert row.energy**2 == pytest.approx(base.rms(p) ** 2 + change.shift / ref2)
        assert row.previous == pytest.approx(base.rms(p - 1))
    assert [r.bits for r in forecasts] == [4, 5, 6]
    assert forecasts[0].extra == forecasts[1].error


def test_declared_panel() -> None:
    assert len(products()) == 336 and len(FORMATS) == 4
    assert len({k.split("_")[0] for k in products()}) == 7
    assert sum(len(v) for v in products().values()) == 480


def test_spacing_at_signed_zero() -> None:
    for name, (_, floor, _) in FORMATS.items():
        np.testing.assert_array_equal(spacing(np.array([[-0.0, 0.0]]), name), [[floor, floor]])
