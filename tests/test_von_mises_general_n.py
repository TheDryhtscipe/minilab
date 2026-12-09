"""Tests for the General-n Clump-Marching checker and 80-digit search (minilab-6b6d72)."""

from __future__ import annotations

import math
import sys
from pathlib import Path

from flint import arb, ctx

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent / "scripts")
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from prove_or_kill import von_mises_general_n_checks as gnc  # noqa: E402


def test_kappa_high_and_analytic_tail_constants() -> None:
    """kappa_high(n) and the all-n >= 3 analytic tail constants satisfy strict Arb bounds."""
    ctx.prec = gnc.PRECISION_BITS
    assert float(gnc.kappa_high(3)) > 12.0
    assert float(gnc.kappa_high(3)) < 13.0
    for n in (3, 4, 10, 60):
        assert bool(gnc.kappa_high(n) >= arb(n * n))
    assert gnc.verify_analytic_tail_constants()


def test_clump_marching_bounds_hold_n3_to_n60() -> None:
    """All four Clump-Marching inequalities hold with strict Arb margin for n = 3..60."""
    report = gnc.verify_clump_marching_bounds(n_max=60)
    assert report.all_passed
    assert len(report.rows) == 58
    for row in report.rows:
        assert row.t0_lt_pi_over_n
        assert row.march_ratio_lt_one
        assert row.clump_diam_lt_t0
        assert row.clump_force_lt_three_quarters
    # Non-vacuous check: below kappa_high at n = 10 (kappa = 1.0), marching ratio fails.
    small_row = gnc.check_clump_marching_at(10, arb(1))
    assert not small_row.march_ratio_lt_one


def test_clump_marching_sharp_bounds_hold_n3_to_n60() -> None:
    """Sharpened bidirectional Clump-Marching bounds hold for all n >= 3 with analytic tail."""
    report = gnc.verify_clump_marching_sharp_bounds(n_max=60)
    assert report.all_passed
    assert report.analytic_tail_ok
    assert len(report.rows) == 58
    for row in report.rows:
        assert row.t0_lt_pi_over_n
        assert row.march_ratio_lt_one
        assert row.clump_diam_lt_t0
        assert row.clump_force_lt_three_quarters
    assert float(gnc.kappa_high_sharp(7)) < 70.0
    assert float(gnc.kappa_high_sharp(7)) < float(gnc.kappa_high(7)) / 2.5
    # Non-vacuous check: below threshold at n = 10 (kappa = 1.0), marching ratio fails.
    small_row = gnc.check_clump_marching_sharp_at(10, arb(1))
    assert not small_row.march_ratio_lt_one


def test_equispaced_polygon_criticality_and_hessian_psd() -> None:
    """Regular n-gon has zero Arb gradient and strictly positive reduced Hessian."""
    ctx.prec = gnc.PRECISION_BITS
    for n, kappa_val in ((17, "0.05"), (20, "0.5")):
        sites = [2 * arb.pi() * j / n for j in range(1, n)]
        multiplicities = [1] * n
        res = gnc.evaluate_reduced_critical_point(
            n=n,
            kappa=arb(kappa_val),
            multiplicities=multiplicities,
            nonfirst_sites=sites,
        )
        assert float(res.max_abs_grad) < 1e-70
        assert res.min_reduced_hessian_eig_sign == 1
        assert bool(res.reduced_hessian_pd)


def test_gap_search_small_kappa_clustered_and_distinct() -> None:
    """80-digit search converges on adversarial patterns with negative cluster curvatures."""
    summary = gnc.run_small_kappa_gap_search(
        n_values=(17, 20),
        kappa_strings=("0.2", "0.5"),
        random_trials_per_pair=2,
        seed=42,
    )
    assert summary.total_critical_points >= 4
    assert summary.equispaced_count >= 1
    assert summary.non_equispaced_psd_count == 0
    assert summary.conjecture_c_failures == 0
    assert summary.weighted_sum_failures == 0
    assert summary.clustered_checked >= 4
    # Regular n-gon baseline is also equispaced and PSD; verify reduced gradient tolerance holds.
    assert math.isfinite(summary.worst_gradient_norm)
    assert summary.worst_gradient_norm < 1e-65
