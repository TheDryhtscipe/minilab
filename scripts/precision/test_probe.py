"""Numerical controls for the training replay. No model, data, or network required."""

from itertools import product
from pathlib import Path

import numpy as np
import pytest
from probe import (
    aligned,
    choose,
    crt,
    digits,
    joint,
    karatsuba,
    limits,
    score,
    slack,
)


def test_joint_resolves_conflicting_token_scales_without_hidden_clipping() -> None:
    # Each token has matching input and gradient requirements. They must move oppositely.
    a = np.array([[4], [0]])
    b = np.array([[0]])
    c = np.array([[4], [0]])
    bounds = a, b, c
    scales = joint(bounds)
    assert slack(bounds, scales) == ((2 + 0 + 2) / 3, 4)
    assert scales[0].tolist() == scales[2].tolist() == [[4], [4]]


def test_joint_matches_exhaustive_integer_optimum() -> None:
    # Six directed edges of weight one form a cycle. No triangle has weight three.
    a = np.eye(2, dtype=np.int64)
    b = a.copy()
    c = 1 - a
    bounds = a, b, c
    feasible: list[tuple[float, int]] = []
    for bits in product(range(2), repeat=6):
        aa, bb, cc = (m.copy() for m in bounds)
        aa[aa == 0], bb[bb == 0], cc[cc == 0] = bits[:2], bits[2:4], bits[4:]
        if np.ptp(aa[:, :, None] + bb[None, :, :] + cc[:, None, :]) == 0:
            feasible.append((sum(bits) / 12, max(bits)))
    assert slack(bounds, joint(bounds)) == min(feasible) == (0.5, 1)


def test_reuse_scales_survive_both_transposes() -> None:
    a = np.array([[4, 2], [1, -1]])
    b = np.array([[0, 1], [2, 3]])
    c = np.array([[-2, -3], [1, 0]])
    for x, y in [(a, b), (c, b.T), (a.T, c)]:
        assert aligned(x, y)
    assert not aligned(a.T, c + np.array([[1], [0]]))
    assert slack((a, b, c), joint((a, b, c))) == (0.0, 0)


def test_zero_blocks_do_not_set_the_scale_of_nonzero_blocks() -> None:
    x = np.zeros((4, 4))
    x[0, 0] = 127
    x[3, 1] = -128
    x[0, 3] = 0.25
    e = limits(x, 127, 2)
    assert e[0, 0] == 0 and e[1, 0] == 1 and e[0, 1] == -8
    assert e[1, 1] <= -8


def test_karatsuba_signed_digits_and_wide_recombination() -> None:
    q = np.arange(-4096, 4096, dtype=np.float64).reshape(2, -1)
    h, lo = digits(q, 64)
    assert (64 * h + lo == q).all()
    assert (lo.min(), lo.max()) == (-32, 31)
    assert ((h + 2 * lo).min(), (h + 2 * lo).max()) == (-127, 125)
    x = np.full((1, 4096), -4096.0)
    assert karatsuba(x, x.T, 64)[0, 0] == 68_719_476_736
    np.testing.assert_array_equal(karatsuba(q, q.T, 64), q @ q.T)
    with pytest.raises(ValueError):
        karatsuba(q, q.T, 32)


def test_crt_loses_a_nonzero_squared_norm_and_can_change_sign() -> None:
    x = np.array([[125.0] * 925 + [64, 8, 8] + [0] * 3168, [50.0] * 4096])
    obs = crt(x, x.T, 3)
    assert obs[0, 0] == 0 and obs[1, 1] == -4217349
    np.testing.assert_array_equal(crt(x, x.T, 4), x @ x.T)


def test_energy_selector_targets_large_correctable_tile() -> None:
    a = np.diag([1.0, 8.0])
    b = np.eye(2)
    z = np.zeros_like(a)
    pred = score(a, z, b, b, 1)
    assert pred[1, 1] > pred[0, 0]
    coarse = np.zeros_like(a)
    fine = np.array([[1.0, 0.0], [0.0, 8.0]])
    row = choose(fine, coarse, fine, pred, 1, 0.25)
    assert row["oracle"] == row["capture"] == 64 / 65
    assert row["random"] == 0.25
    assert row["error"] == pytest.approx(1 / np.sqrt(65))


def test_three_products_preserve_physical_units_and_report_actual_wraps() -> None:
    from replay import measure

    x = np.array([[64.0, -64.0], [32.0, 32.0]])
    w = np.array([[128.0, 64.0], [-128.0, 64.0]])
    g = np.array([[1.0, 1.0], [1.0, 1.0]])
    data = measure(x, w, g, 1)
    assert list(data) == ["Y", "dX", "dW"]
    for row in data.values():
        assert row["fine"] == row["joint8"] == row["tile8"] == row["crt5_13"] == 0.0
        assert row["wrap3_8"] == 0.0
    assert data["Y"]["wrap3_13"] == 1
    assert data["Y"]["crt3_13"] > 0.5


def test_future_gradients_do_not_change_causal_forward_scales() -> None:
    from causal import backward, forward

    a = np.array([[0, 2], [0, 1]])
    b = np.array([[0, 4], [0, 0]])
    x, w = forward(a, b)
    assert x.tolist() == [[2, 2], [1, 1]]
    assert w.tolist() == [[0, 4], [0, 4]]
    for c in [np.array([[1, 0], [0, -1]]), np.array([[4, 0], [0, 12]])]:
        g = backward(x, w, c)
        assert (g >= c).all() and (g == c).any()
        assert aligned(x, w) and aligned(x.T, g) and aligned(g, w.T)


def test_carry_preserves_dense_grid_at_signed_byte_boundaries() -> None:
    from causal import split

    # Values within a quarter of one fine step of every integer code.
    q = np.arange(-4064.0, 4065.0)[None, :]
    hi, lo = split((q - 0.25 * np.sign(q)) / 32)
    assert (hi * 32 + lo == q).all()
    for z in (hi, lo, hi + lo):
        assert z.min() >= -128 and z.max() <= 127
    # Without carrying, q=4047 would give (126,15), outside range when added.
    assert (hi[0, -18], lo[0, -18]) == (127, -17)


def test_safe_range_depends_on_alignment_not_accumulator_capacity() -> None:
    from frontier import bound, sample
    from probe import centre

    a = np.full((1, 4096), 50.0)
    b = np.tile([50.0, -50.0], 2048)[:, None]
    p = 251 * 241 * 239
    assert bound(a, b) == 10_240_000
    assert sample(a @ b, centre(a @ b, p)) == (0, 0)
    assert sample(a @ a.T, centre(a @ a.T, p)) == (1, 14_457_349**2)


def test_zero_correction_has_no_capturable_energy_even_at_random() -> None:
    x = np.eye(2)
    r = choose(x, x, x, x, 1, 0.25)
    assert r["random"] == r["capture"] == r["oracle"] == 0.0
    assert r["error"] == 0.0


def test_holdout_uses_same_scales_and_refines_only_named_product() -> None:
    from holdout import compare

    x = np.array([[1.0, 0.0], [0.0, 1.0]])
    w = np.array([[1.0, 0.0], [0.0, 1.0]])
    g = np.array([[1.0, 0.0], [0.0, 1.00390625]])
    data = compare(x, w, g, 2)
    assert data["dX"]["joint8"] > 0
    assert data["dX"]["fine"] == 0
    assert data["dW"]["joint8"] == data["dX"]["joint8"]
    assert data["Y"]["joint8"] == 0


def test_bfloat_rounding_and_cancellation_control() -> None:
    from sensitivity import bf16, cancellation

    x = np.array([[1.0, 1.0 + 1 / 256, 1.0 + 3 / 256, -2.0 - 3 / 256]])
    assert bf16(x).tolist() == [[1.0, 1.0, 1.0 + 1 / 64, -2.0 - 1 / 64]]
    # Two terms +2 and -1 have energy five before cross terms and square one after.
    assert cancellation(np.array([[2.0, -1.0]]), np.ones((2, 1))) == pytest.approx(np.sqrt(5))


def test_locally_scaled_split_aligns_partial_products_with_different_exponents() -> None:
    from sensitivity import tiled_product

    x = np.array([[1.0, 1.0 / 4096.0], [0.0, 1.0]])
    y = np.diag([0.25, 32.0])
    np.testing.assert_array_equal(tiled_product(x, y, 1), [[0.25, 1.0 / 128], [0.0, 32.0]])


def test_holdout_rejects_a_missing_target_even_with_48_files(tmp_path: Path) -> None:
    from holdout import run

    for corpus, offset, block, proj in product(
        ["play", "wiki"], [12288, 16384], [0, 5, 11], ["qkv", "up", "down", "out"]
    ):
        name = f"160_{corpus}_{offset}_{block}_{proj}"
        if name == "160_wiki_16384_11_qkv":
            name = "160_wiki_16384_10_qkv"
        (tmp_path / f"{name}.npz").touch()
    with pytest.raises(ValueError, match="missing.*160_wiki_16384_11_qkv"):
        run(tmp_path, tmp_path / "unused.csv", 32)
