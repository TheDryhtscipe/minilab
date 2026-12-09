"""Tests for the n = 6 small-kappa Arb certificate (minilab-6b6d72)."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent / "scripts")
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from prove_or_kill import von_mises_p2_n6_small_kappa_certificate as cert  # noqa: E402


def test_dual_arb_special_functions_accurate() -> None:
    """DualArb.sinc, psi_expm1, psi2, and psi2_divdiff match exact limits and values."""
    cert.use_working_precision()
    z0 = cert.DualArb.var(arb(0), 0, 1)
    assert abs(float(z0.sinc().val.mid()) - 1.0) < 1e-15
    assert abs(float(z0.psi_expm1().val.mid()) - 1.0) < 1e-15
    assert abs(float(z0.psi2().val.mid()) - 0.5) < 1e-15
    assert abs(float(z0.psi2().d[0].mid()) - (1.0 / 6.0)) < 1e-15

    za = cert.DualArb.var(arb("0.2"), 0, 2)
    zb = cert.DualArb.var(arb("0.5"), 1, 2)
    dd = cert.psi2_divdiff(za, zb)
    exact = (zb.psi2().val - za.psi2().val) / (zb.val - za.val)
    assert abs(float((dd.val - exact).mid())) < 1e-12

    # Diagonal limit zb = za gives psi2'(za)
    dd_diag = cert.psi2_divdiff(za, za)
    assert abs(float((dd_diag.val - za.psi2().d[0]).mid())) < 1e-12


def test_hexagon_system_vanishes_at_regular_hexagon() -> None:
    """Desingularised hexagon system E vanishes identically at theta^* for kappa >= 0."""
    cert.use_working_precision()
    pi = arb.pi()
    th_star = [cert.DualArb.const(arb(0), 5)] + [
        cert.DualArb.var(pi * i / 3, i - 1, 5) for i in range(1, 6)
    ]
    for k_str in ("0", "0.25", "0.67"):
        vals = cert.eval_hexagon_system(th_star, cert.DualArb.const(arb(k_str), 5))
        for v in vals:
            assert bool(abs(v.val) < arb("1e-15"))


def test_degenerate_kappa_zero_pruners_fire_at_singularities() -> None:
    """Check W_anti at (3,3) antipodal, F3 on two triangles, and W_tri at (2,2,2)."""
    cert.use_working_precision()
    pi = arb.pi()
    k0 = cert.DualArb.const(arb(0), 0)

    # 1. (3, 3) antipodal: (0, 0, 0, pi, pi, pi) at kappa = 0 -> W_anti = +12 > 0, a1 = a2 = +1 > 0
    th_33 = [
        cert.DualArb.const(x, 0) for x in (arb(0), arb(0), arb(0), pi, pi, pi)
    ]
    c01, s01, st01 = cert.pair_div_s1(th_33, k0, 0, 1)
    c34, s34, st34 = cert.pair_div_s1(th_33, k0, 3, 4)
    a1 = -c34 * th_33[2].cos() - s34 * th_33[2].sin()
    a2 = c01 * th_33[2].cos() + s01 * th_33[2].sin()
    assert abs(float(a1.val.mid()) - 1.0) < 1e-12
    assert abs(float(a2.val.mid()) - 1.0) < 1e-12
    assert abs(float((a1 * st01 + a2 * st34).val.mid()) - 12.0) < 1e-12

    # 2. Two equilateral triangles shifted by phi = pi/6 at kappa = 0 -> F3 != 0
    phi = pi / 6
    th_2tri = [
        cert.DualArb.const(x, 0)
        for x in (arb(0), phi, 2 * pi / 3, 2 * pi / 3 + phi, 4 * pi / 3, 4 * pi / 3 + phi)
    ]
    c1 = [t.cos() for t in th_2tri]
    s1 = [t.sin() for t in th_2tri]
    c2 = [(t * 2).cos() for t in th_2tri]
    s2 = [(t * 2).sin() for t in th_2tri]
    r2: list[cert.DualArb] = []
    for a in range(6):
        ra = cert.DualArb.const(arb(0), 0)
        for b in range(6):
            if a != b:
                d = th_2tri[a] - th_2tri[b]
                cd = d.cos()
                ra = ra + d.sin() * cd * cd * (k0 * cd).psi2()
        r2.append(ra)
    f3 = cert.det6_last_row(c1, s1, c2, s2, r2)
    assert abs(float(f3.val.mid())) > 1.0

    # 3. Coincident triangles (2, 2, 2) at kappa = 0 -> betas > 0 and W_tri / sum(betas) = 9/4
    th_222 = [
        cert.DualArb.const(x, 0)
        for x in (arb(0), arb(0), 2 * pi / 3, 2 * pi / 3, 4 * pi / 3, 4 * pi / 3)
    ]
    r2_222 = [cert.DualArb.const(arb(0), 0) for _ in range(6)]
    betas, w_tri = cert.eval_w_tri(th_222, k0, r2_222)
    assert all(bool(b.val > 0) for b in betas) or all(bool(b.val < 0) for b in betas)
    ratio = w_tri.val / (betas[0].val + betas[1].val + betas[2].val)
    assert abs(float(ratio.mid()) - 2.25) < 1e-12


def test_part_a_hexagon_uniqueness() -> None:
    """Part A certifies uniqueness of the regular hexagon in B_{1/80} for kappa in [0, 0.67]."""
    pa = cert.certify_hexagon_neighbourhood(
        delta=Fraction(1, 80), kappa_max=Fraction(67, 100), theta_splits=2
    )
    assert pa.proved
    assert pa.max_row_norm < 1.0


def test_non_vacuous_hexagon_box_not_pruned() -> None:
    """A tiny box around the regular hexagon is NOT pruned when B_delta is disabled (delta=0)."""
    ctx.prec = cert.PRECISION_BITS
    pi_f = float(arb.pi().mid())
    eps = 1e-4
    hex_box = cert.Box6(
        pi_f / 3 - eps,
        pi_f / 3 + eps,
        2 * pi_f / 3 - eps,
        2 * pi_f / 3 + eps,
        pi_f - eps,
        pi_f + eps,
        4 * pi_f / 3 - eps,
        4 * pi_f / 3 + eps,
        5 * pi_f / 3 - eps,
        5 * pi_f / 3 + eps,
        0.2,
        0.21,
    )
    res = cert.certify_box((hex_box, Fraction(0), 20))
    assert not res.proved
    assert res.stuck is not None


def test_psi2_derivative_enclosure_contains_true_value() -> None:
    """psi2 derivative ball contains the exact psi2'(z) at z = 0.67 (remainder bound regression)."""
    cert.use_working_precision()
    old_prec = ctx.prec
    try:
        ctx.prec = 200
        z_hi = arb("0.67")
        exact = (z_hi * z_hi.exp() - 2 * z_hi.exp() + 2 + z_hi) / (z_hi * z_hi * z_hi)
    finally:
        ctx.prec = old_prec
    got = cert.DualArb.var(arb("0.67"), 0, 1).psi2().d[0]
    assert bool(got.overlaps(exact)), f"psi2'(0.67) enclosure {got} misses {exact}"
