"""Tests for the Arb small-kappa certificate for n = 5 (bead minilab-6b6d72)."""

from __future__ import annotations

import math
import random
import sys
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent / "scripts")
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from prove_or_kill import von_mises_p2_n5_small_kappa_certificate as cert  # noqa: E402


def _arb_sinc(t: arb) -> arb:
    return arb(1) if t == 0 else t.sin() / t


def _arb_psi_expm1(t: arb) -> arb:
    return arb(1) if t == 0 else (t.exp() - 1) / t


def test_dual_arb_operations_and_taylor_tails() -> None:
    """DualArb values and derivatives match 256-bit Arb finite differences."""
    ctx.prec = 256
    rng = random.Random(101)
    ops: list[tuple[str, Callable[[cert.DualArb], cert.DualArb], Callable[[arb], arb]]] = [
        ("sin", lambda x: x.sin(), lambda t: t.sin()),
        ("cos", lambda x: x.cos(), lambda t: t.cos()),
        ("exp", lambda x: x.exp(), lambda t: t.exp()),
        ("sinc", lambda x: x.sinc(), _arb_sinc),
        ("psi_expm1", lambda x: x.psi_expm1(), _arb_psi_expm1),
    ]
    zero_derivs = {
        "sin": arb(1),
        "cos": arb(0),
        "exp": arb(1),
        "sinc": arb(0),
        "psi_expm1": arb("0.5"),
    }
    for z_val in [0.0, 1e-12, -1e-12, 0.345, -0.345, 0.7, -0.7, 1.8]:
        d = cert.DualArb.var(arb(z_val), 0, 1)
        z_hi = arb(z_val)
        h = arb("1e-18")
        for name, fn, ref_fn in ops:
            if name in ("sinc", "psi_expm1") and abs(z_val) > 1.0:
                continue
            res = fn(d)
            val_ref = ref_fn(z_hi)
            if z_val != 0.0:
                deriv_ref = (ref_fn(z_hi + h) - ref_fn(z_hi - h)) / (2 * h)
            else:
                deriv_ref = zero_derivs[name]
            assert abs(float(res.val.mid()) - float(val_ref.mid())) < 1e-14, (name, z_val)
            assert abs(float(res.d[0].mid()) - float(deriv_ref.mid())) < 1e-11, (name, z_val)

    # Interval containment check on wide intervals crossing 0.
    for _ in range(50):
        lo = rng.uniform(-0.8, 0.8)
        hi = lo + rng.uniform(0.01, 0.4)
        iv = arb((lo + hi) / 2, (hi - lo) / 2 + 1e-15)
        d_iv = cert.DualArb.var(iv, 0, 1)
        p_iv = d_iv.psi_expm1()
        s_iv = d_iv.sinc()
        h = arb("1e-18")
        for _ in range(10):
            z = rng.uniform(lo, hi)
            z_a = arb(z)
            pv = _arb_psi_expm1(z_a)
            pd = (_arb_psi_expm1(z_a + h) - _arb_psi_expm1(z_a - h)) / (2 * h)
            sv = _arb_sinc(z_a)
            sd = (_arb_sinc(z_a + h) - _arb_sinc(z_a - h)) / (2 * h)
            assert p_iv.val.overlaps(pv)
            p_lo, p_hi = float(p_iv.val.lower()), float(p_iv.val.upper())
            pd_lo, pd_hi = float(p_iv.d[0].lower()), float(p_iv.d[0].upper())
            s_lo, s_hi = float(s_iv.val.lower()), float(s_iv.val.upper())
            sd_lo, sd_hi = float(s_iv.d[0].lower()), float(s_iv.d[0].upper())
            assert p_lo - 1e-15 <= float(pv.mid()) <= p_hi + 1e-15
            assert pd_lo - 1e-12 <= float(pd.mid()) <= pd_hi + 1e-12
            assert s_lo - 1e-15 <= float(sv.mid()) <= s_hi + 1e-15
            assert sd_lo - 1e-12 <= float(sd.mid()) <= sd_hi + 1e-12


def test_canonical_domain_d5_covers_random_configurations() -> None:
    """Every configuration in [0, 2pi)^5 reduces into D5 without being marked outside."""
    ctx.prec = 80
    rng = random.Random(202)
    for _ in range(1000):
        pts = sorted(rng.uniform(0.0, 2 * math.pi) for _ in range(5))
        if rng.random() < 0.2:
            pts[1] = pts[0]
        if rng.random() < 0.1:
            pts[2] = pts[0]
        gaps = [pts[i + 1] - pts[i] for i in range(4)] + [pts[0] + 2 * math.pi - pts[4]]
        min_idx = min(range(5), key=lambda i: gaps[i])
        gaps = gaps[min_idx:] + gaps[:min_idx]
        if gaps[1] > gaps[4]:
            gaps = [gaps[0], gaps[4], gaps[3], gaps[2], gaps[1]]
        th = [
            gaps[0],
            gaps[0] + gaps[1],
            gaps[0] + gaps[1] + gaps[2],
            gaps[0] + gaps[1] + gaps[2] + gaps[3],
        ]
        eps = 1e-12
        box = cert.Box5(
            th[0] - eps,
            th[0] + eps,
            th[1] - eps,
            th[1] + eps,
            th[2] - eps,
            th[2] + eps,
            th[3] - eps,
            th[3] + eps,
            0.0,
            0.345,
        )
        assert not cert.is_outside_d5(box), (gaps, th)


def test_w2_cramer_identity_at_clustered_critical_points() -> None:
    """At exact clustered critical points (2,1,1,1), W2/det equals -U''(0)/k^2."""
    ctx.prec = 128
    for kappa_val in [0.05, 0.23, 0.345]:
        k_a = arb(kappa_val)
        pi = arb.pi()

        # Solve 1D critical equation for pattern (2, 1, 1, 1): [0, 0, x, pi, 2pi - x] via Newton.
        x = 2 * pi / 3
        for _ in range(20):
            angles = [arb(0), arb(0), x, pi, 2 * pi - x]
            f_val = sum((x - b).sin() * (k_a * (x - b).cos()).exp() for b in angles)
            # Numerical derivative via DualArb
            xd = cert.DualArb.var(x, 0, 1)
            kd = cert.DualArb.const(k_a, 1)
            angles_d = [
                cert.DualArb.const(arb(0), 1),
                cert.DualArb.const(arb(0), 1),
                xd,
                cert.DualArb.const(pi, 1),
                cert.DualArb.const(2 * pi, 1) - xd,
            ]
            fd = sum(
                ((xd - b).sin() * (kd * (xd - b).cos()).exp() for b in angles_d),
                cert.DualArb.const(arb(0), 1),
            )
            x = arb((x - f_val / fd.d[0]).mid())

        th_arb = [arb(0), arb(0), x, pi, 2 * pi - x]
        d_th = [cert.DualArb.const(t, 5) for t in th_arb]
        d_k = cert.DualArb.const(k_a, 5)
        _, _, _, w2_list, det_list = cert.eval_stage_w2(d_th, d_k)

        upp0 = sum(
            k_a * (k_a * b.cos()).exp() * (k_a * b.sin() * b.sin() - b.cos())
            for b in th_arb
        )
        expected = -upp0 / (k_a * k_a)
        matched = False
        for w2_d, det_d in zip(w2_list, det_list, strict=True):
            if abs(float(det_d.val.mid())) > 0.1:
                ratio = float(w2_d.val.mid()) / float(det_d.val.mid())
                assert abs(ratio - float(expected.mid())) < 1e-11
                assert ratio > 0.5
                matched = True
        assert matched


def test_pentagon_neighbourhood_uniqueness_and_non_vacuity() -> None:
    """Part A certifies uniqueness on B_delta x [0, 0.345] and fails if delta is too wide."""
    out = cert.certify_pentagon_neighbourhood(
        delta=Fraction(1, 64), kappa_max=Fraction(69, 200)
    )
    assert out.proved, out
    assert out.subintervals >= 1

    bad = cert.certify_pentagon_neighbourhood(
        delta=Fraction(3, 2), kappa_max=Fraction(69, 200), max_subintervals=64
    )
    assert not bad.proved


def test_controls_fail_without_excision_or_hessian() -> None:
    """Disabling pentagon excision or Hessian rules makes the certificate fail cleanly."""
    no_pent = cert.certify_complement(
        delta=Fraction(0),
        kappa_max=Fraction(69, 200),
        max_boxes=500,
    )
    assert not no_pent.proved

    no_hessian = cert.certify_complement(
        delta=Fraction(1, 64),
        kappa_max=Fraction(69, 200),
        use_hessian=False,
        max_boxes=800,
    )
    assert not no_hessian.proved


def test_centered_enclosures_contain_sampled_points() -> None:
    """Centered-form enclosures for F1, H1, F2, W2, and det contain sampled interior points."""
    ctx.prec = 80
    rng = random.Random(303)
    for _ in range(80):
        t1_lo = rng.uniform(0.0, 1.1)
        t2_lo = rng.uniform(0.0, 4.2)
        t3_lo = rng.uniform(0.0, 6.1)
        t4_lo = rng.uniform(0.0, 6.1)
        k_lo = rng.uniform(0.0, 0.30)
        w = rng.uniform(0.005, 0.12)
        wk = rng.uniform(0.002, 0.04)
        box = cert.Box5(
            t1_lo,
            t1_lo + w,
            t2_lo,
            t2_lo + w,
            t3_lo,
            t3_lo + w,
            t4_lo,
            t4_lo + w,
            k_lo,
            min(0.345, k_lo + wk),
        )
        th_mid, k_mid, th_iv, k_iv, rads = cert.make_dual_inputs(box)
        f1_m = cert.eval_f1(th_mid, k_mid)
        f1_iv = cert.eval_f1(th_iv, k_iv)
        h1_m = cert.eval_h1(th_mid, k_mid)
        h1_iv = cert.eval_h1(th_iv, k_iv)
        _, f2_m, _, w2_m, det_m = cert.eval_stage_w2(th_mid, k_mid)
        _, f2_iv, _, w2_iv, det_iv = cert.eval_stage_w2(th_iv, k_iv)

        def bounds(
            mid_list: list[cert.DualArb],
            iv_list: list[cert.DualArb],
            box_rads: tuple[arb, ...] = rads,
        ) -> list[tuple[float, float]]:
            out: list[tuple[float, float]] = []
            for m, iv in zip(mid_list, iv_list, strict=True):
                rad = sum((abs(g) * r for g, r in zip(iv.d, box_rads, strict=True)), arb(0))
                out.append((float((m.val - rad).lower()), float((m.val + rad).upper())))
            return out

        f1_b = bounds(f1_m, f1_iv)
        h1_b = bounds(h1_m, h1_iv)
        f2_b = bounds(f2_m, f2_iv)
        w2_b = bounds(w2_m, w2_iv)
        det_b = bounds(det_m, det_iv)

        for _ in range(10):
            pt_th = [cert.DualArb.const(arb(0), 5)] + [
                cert.DualArb.const(arb(rng.uniform(lo, hi)), 5)
                for lo, hi in [
                    (box.t1_lo, box.t1_hi),
                    (box.t2_lo, box.t2_hi),
                    (box.t3_lo, box.t3_hi),
                    (box.t4_lo, box.t4_hi),
                ]
            ]
            pt_k = cert.DualArb.const(arb(rng.uniform(box.k_lo, box.k_hi)), 5)
            for p_item, (lo_b, hi_b) in zip(cert.eval_f1(pt_th, pt_k), f1_b, strict=True):
                assert lo_b - 1e-13 <= float(p_item.val.mid()) <= hi_b + 1e-13
            for p_item, (lo_b, hi_b) in zip(cert.eval_h1(pt_th, pt_k), h1_b, strict=True):
                assert lo_b - 1e-13 <= float(p_item.val.mid()) <= hi_b + 1e-13
            _, pt_f2, _, pt_w2, pt_det = cert.eval_stage_w2(pt_th, pt_k)
            for p_item, (lo_b, hi_b) in zip(pt_f2, f2_b, strict=True):
                assert lo_b - 1e-13 <= float(p_item.val.mid()) <= hi_b + 1e-13
            for p_item, (lo_b, hi_b) in zip(pt_w2, w2_b, strict=True):
                assert lo_b - 1e-13 <= float(p_item.val.mid()) <= hi_b + 1e-13
            for p_item, (lo_b, hi_b) in zip(pt_det, det_b, strict=True):
                assert lo_b - 1e-13 <= float(p_item.val.mid()) <= hi_b + 1e-13


def test_full_n5_small_kappa_certificate_proves() -> None:
    """Full n = 5 certificate passes for all kappa in [0, 0.345]."""
    res = cert.certify_n5_small_kappa(
        delta=Fraction(1, 64), kappa_max=Fraction(69, 200), max_boxes=500_000
    )
    assert res.part_a.proved
    assert res.part_b.proved
    assert res.part_b.boxes < 500_000
    assert res.part_b.stuck is None
