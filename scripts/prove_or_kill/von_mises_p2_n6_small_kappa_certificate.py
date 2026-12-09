"""Ball-arithmetic certificate for P2 of the von Mises circle energy at n = 6, 0 < kappa <= 0.67.

Bead: minilab-6b6d72 (child of minilab-55285a). Combined with PR #52 (which proves (W_6)
and Conjecture C, hence P2, for n = 6 and all kappa >= 0.67), this settles Property P2
(and thus parts (a) and (c) of the conjecture) for n = 6 across every kappa > 0.

Run:

    uv run python scripts/prove_or_kill/von_mises_p2_n6_small_kappa_certificate.py
"""

from __future__ import annotations

import argparse
import itertools
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from flint import arb, ctx

PRECISION_BITS = 64
DEFAULT_DELTA = Fraction(1, 48)
DEFAULT_KAPPA_MAX = Fraction(67, 100)  # 0.67, matching PR #52's lower end
MIN_WIDTH = 2.0**-24
MAX_BOXES_PER_SLICE = 2_000_000

ZERO = arb(0)
ONE = arb(1)
TWO = arb(2)

_SINC_ORDER = 12
_PSI_ORDER = 16
_PSI2_DD_ORDER = 12


def use_working_precision() -> None:
    """Raise the Arb working precision to at least PRECISION_BITS. Any precision is sound."""
    ctx.prec = max(ctx.prec, PRECISION_BITS)


def to_arb(value: Fraction) -> arb:
    """Convert an exact rational to an enclosing Arb ball."""
    return arb(value.numerator) / arb(value.denominator)


def _interval_from_floats(lo: float, hi: float) -> tuple[arb, arb, arb]:
    """Return (ball, mid, rad) covering [lo, hi] for exact binary floats lo <= hi."""
    a_lo = arb(lo)
    a_hi = arb(hi)
    mid = (a_lo + a_hi) / 2
    rad = (a_hi - a_lo) / 2
    ball = mid + arb(0, rad.upper())
    return ball, mid, rad


def _ball_above_zero(x: arb) -> bool:
    return bool(x > 0)


def _ball_nonzero(x: arb) -> bool:
    return bool(x > 0 or x < 0)


class DualArb:
    """First-order forward-mode automatic differentiation over Arb balls."""

    __slots__ = ("val", "d")

    def __init__(self, val: arb, d: tuple[arb, ...]) -> None:
        self.val = val
        self.d = d

    @staticmethod
    def const(val: arb, n_vars: int) -> DualArb:
        return DualArb(val, (ZERO,) * n_vars)

    @staticmethod
    def var(val: arb, idx: int, n_vars: int) -> DualArb:
        derivs = [ZERO] * n_vars
        derivs[idx] = ONE
        return DualArb(val, tuple(derivs))

    def __add__(self, other: DualArb | arb | int) -> DualArb:
        if isinstance(other, DualArb):
            return DualArb(
                self.val + other.val,
                tuple(a + b for a, b in zip(self.d, other.d, strict=True)),
            )
        return DualArb(self.val + other, self.d)

    def __radd__(self, other: arb | int) -> DualArb:
        return self + other

    def __sub__(self, other: DualArb | arb | int) -> DualArb:
        if isinstance(other, DualArb):
            return DualArb(
                self.val - other.val,
                tuple(a - b for a, b in zip(self.d, other.d, strict=True)),
            )
        return DualArb(self.val - other, self.d)

    def __rsub__(self, other: arb | int) -> DualArb:
        return DualArb(other - self.val, tuple(-a for a in self.d))

    def __neg__(self) -> DualArb:
        return DualArb(-self.val, tuple(-a for a in self.d))

    def __mul__(self, other: DualArb | arb | int | float) -> DualArb:
        if isinstance(other, DualArb):
            return DualArb(
                self.val * other.val,
                tuple(
                    self.val * b + a * other.val
                    for a, b in zip(self.d, other.d, strict=True)
                ),
            )
        c = arb(other) if isinstance(other, (int, float)) else other
        return DualArb(self.val * c, tuple(a * c for a in self.d))

    def __rmul__(self, other: arb | int | float) -> DualArb:
        return self * other

    def sin(self) -> DualArb:
        s = self.val.sin()
        c = self.val.cos()
        return DualArb(s, tuple(c * a for a in self.d))

    def cos(self) -> DualArb:
        c = self.val.cos()
        ns = -self.val.sin()
        return DualArb(c, tuple(ns * a for a in self.d))

    def exp(self) -> DualArb:
        e = self.val.exp()
        return DualArb(e, tuple(e * a for a in self.d))

    def sinc(self) -> DualArb:
        """Compute sin(z)/z and its derivative smoothly across z = 0."""
        z = self.val
        if bool(abs(z) < arb("1.5")):
            z2 = z * z
            val_sum = ZERO
            deriv_sum = ZERO
            pow_even = ONE
            pow_odd = z
            fact = ONE
            sign = ONE
            for m in range(_SINC_ORDER):
                if m > 0:
                    fact = fact * (2 * m) * (2 * m + 1)
                    sign = -sign
                    pow_even = pow_even * z2
                    deriv_sum = deriv_sum + (sign * (2 * m) / fact) * pow_odd
                    pow_odd = pow_odd * z2
                val_sum = val_sum + (sign / fact) * pow_even
            fact_next = fact * (2 * _SINC_ORDER) * (2 * _SINC_ORDER + 1)
            z_abs = arb(abs(z).upper())
            rem_val = 2 * (z_abs ** (2 * _SINC_ORDER)) / fact_next
            rem_der = (2 * _SINC_ORDER + 1) * (z_abs ** (2 * _SINC_ORDER - 1)) / fact_next
            val = val_sum + arb(0, rem_val.upper())
            dz = deriv_sum + arb(0, rem_der.upper())
            return DualArb(val, tuple(dz * a for a in self.d))
        if _ball_nonzero(z):
            s = z.sin()
            c = z.cos()
            val = s / z
            dz = (z * c - s) / (z * z)
            return DualArb(val, tuple(dz * a for a in self.d))
        raise ValueError("DualArb.sinc cannot enclose an interval crossing 0 with |z| >= 1.5")

    def psi_expm1(self) -> DualArb:
        """Compute (exp(z) - 1)/z and its derivative smoothly across z = 0."""
        z = self.val
        if bool(abs(z) < arb("2.5")):
            val_sum = ZERO
            deriv_sum = ZERO
            z_pow = ONE
            z_prev = ONE
            fact = ONE
            for m in range(_PSI_ORDER):
                fact = fact * (m + 1)
                val_sum = val_sum + z_pow / fact
                if m >= 1:
                    deriv_sum = deriv_sum + (m / fact) * z_prev
                    z_prev = z_prev * z
                z_pow = z_pow * z
            z_abs = arb(abs(z).upper())
            ez = z_abs.exp()
            rem_val = (z_abs**_PSI_ORDER) * ez / (fact * (_PSI_ORDER + 1))
            rem_der = (z_abs ** (_PSI_ORDER - 1)) * ez / fact
            val = val_sum + arb(0, rem_val.upper())
            dz = deriv_sum + arb(0, rem_der.upper())
            return DualArb(val, tuple(dz * a for a in self.d))
        if _ball_nonzero(z):
            e = z.exp()
            val = (e - ONE) / z
            dz = (z * e - e + ONE) / (z * z)
            return DualArb(val, tuple(dz * a for a in self.d))
        raise ValueError("DualArb.psi_expm1 cannot enclose an interval crossing 0 with |z| >= 2.5")

    def psi2(self) -> DualArb:
        """Compute (exp(z) - 1 - z)/z^2 = sum_{m>=0} z^m / (m+2)! smoothly across z = 0."""
        z = self.val
        if bool(abs(z) < arb("2.5")):
            val_sum = ZERO
            deriv_sum = ZERO
            z_pow = ONE
            z_prev = ONE
            fact = ONE
            for m in range(_PSI_ORDER):
                fact = fact * (m + 2)
                val_sum = val_sum + z_pow / fact
                if m >= 1:
                    deriv_sum = deriv_sum + (m / fact) * z_prev
                    z_prev = z_prev * z
                z_pow = z_pow * z
            z_abs = arb(abs(z).upper())
            ez = z_abs.exp()
            rem_val = (z_abs**_PSI_ORDER) * ez / (fact * (_PSI_ORDER + 2))
            # Tail of sum_{m>=16} m z^(m-1)/(m+2)! is at most |z|^15 e^|z| / 17!.
            rem_der = (z_abs ** (_PSI_ORDER - 1)) * ez / fact
            val = val_sum + arb(0, rem_val.upper())
            dz = deriv_sum + arb(0, rem_der.upper())
            return DualArb(val, tuple(dz * a for a in self.d))
        if _ball_nonzero(z):
            e = z.exp()
            z2 = z * z
            val = (e - ONE - z) / z2
            dz = (z2 * e - 2 * z * e + 2 * e - 2 - z) / (z2 * z)
            return DualArb(val, tuple(dz * a for a in self.d))
        raise ValueError("DualArb.psi2 cannot enclose an interval crossing 0 with |z| >= 2.5")


def psi2_divdiff(za: DualArb, zb: DualArb) -> DualArb:
    """Compute (psi2(zb) - psi2(za)) / (zb - za) smoothly across zb = za."""
    n_vars = len(za.d)
    total = DualArb.const(ZERO, n_vars)
    fact = TWO
    pa = [DualArb.const(ONE, n_vars)]
    pb = [DualArb.const(ONE, n_vars)]
    for _ in range(_PSI2_DD_ORDER):
        pa.append(pa[-1] * za)
        pb.append(pb[-1] * zb)
    for m in range(1, _PSI2_DD_ORDER + 1):
        fact = fact * (m + 2)
        s = DualArb.const(ZERO, n_vars)
        for r in range(m):
            s = s + pb[r] * pa[m - 1 - r]
        total = total + s * (ONE / fact)
    ma = arb(abs(za.val).upper())
    mb = arb(abs(zb.val).upper())
    bound = ma if bool(ma >= mb) else mb
    eb = bound.exp()
    fact_n1 = fact / (_PSI2_DD_ORDER + 2)
    fact_n = fact_n1 / (_PSI2_DD_ORDER + 1)
    rem_val = (bound**_PSI2_DD_ORDER) * eb / fact_n1
    rem_der = (bound ** (_PSI2_DD_ORDER - 1)) * eb / fact_n
    rad_d = tuple(
        arb(0, (rem_der * (abs(da) + abs(db))).upper())
        for da, db in zip(za.d, zb.d, strict=True)
    )
    return DualArb(
        total.val + arb(0, rem_val.upper()),
        tuple(d + rd for d, rd in zip(total.d, rad_d, strict=True)),
    )


def _phi1(cos_t: DualArb, kappa: DualArb) -> DualArb:
    return cos_t * (kappa * cos_t).psi_expm1()


@dataclass(frozen=True)
class Box6:
    """6D axis-aligned box in (theta_1, theta_2, theta_3, theta_4, theta_5, kappa)."""

    t1_lo: float
    t1_hi: float
    t2_lo: float
    t2_hi: float
    t3_lo: float
    t3_hi: float
    t4_lo: float
    t4_hi: float
    t5_lo: float
    t5_hi: float
    k_lo: float
    k_hi: float

    def width(self) -> float:
        return max(
            self.t1_hi - self.t1_lo,
            self.t2_hi - self.t2_lo,
            self.t3_hi - self.t3_lo,
            self.t4_hi - self.t4_lo,
            self.t5_hi - self.t5_lo,
            2.5 * (self.k_hi - self.k_lo),
        )

    def split(self) -> tuple[Box6, Box6]:
        """Halve along the widest weighted coordinate."""
        coords = [
            (self.t1_lo, self.t1_hi, 1.0),
            (self.t2_lo, self.t2_hi, 1.0),
            (self.t3_lo, self.t3_hi, 1.0),
            (self.t4_lo, self.t4_hi, 1.0),
            (self.t5_lo, self.t5_hi, 1.0),
            (self.k_lo, self.k_hi, 2.5),
        ]
        idx = max(range(6), key=lambda i: coords[i][2] * (coords[i][1] - coords[i][0]))
        lo, hi, _ = coords[idx]
        mid = 0.5 * (lo + hi)
        vals = [
            self.t1_lo,
            self.t1_hi,
            self.t2_lo,
            self.t2_hi,
            self.t3_lo,
            self.t3_hi,
            self.t4_lo,
            self.t4_hi,
            self.t5_lo,
            self.t5_hi,
            self.k_lo,
            self.k_hi,
        ]
        left = list(vals)
        right = list(vals)
        left[2 * idx + 1] = mid
        right[2 * idx] = mid
        return Box6(*left), Box6(*right)


@dataclass(frozen=True)
class PartAOutcome:
    """Result of certifying uniqueness in the regular hexagon neighbourhood B_delta."""

    proved: bool
    delta: Fraction
    kappa_max: Fraction
    k_subintervals: int
    theta_subboxes: int
    max_row_norm: float
    seconds: float


@dataclass(frozen=True)
class PartBOutcome:
    """Result of the 6D branch-and-bound certificate on D6 \\ B_delta x [0, kappa_max]."""

    proved: bool
    boxes: int
    outside: int
    in_hexagon: int
    by_f1_direct: int
    by_h1_direct: int
    by_f1: int
    by_h1: int
    by_f2: int
    by_w2: int
    by_anti: int
    by_f3: int
    by_tri: int
    smallest_width: float
    stuck: Box6 | None
    seconds: float


@dataclass(frozen=True)
class CertificateOutcome:
    """Combined outcome of Part A and Part B."""

    part_a: PartAOutcome
    part_b: PartBOutcome


def is_outside_d6(box: Box6) -> bool:
    """Check whether box is strictly outside the symmetry-reduced simplex D6."""
    pi = arb.pi()
    t1_lo, t1_hi = arb(box.t1_lo), arb(box.t1_hi)
    t2_lo, t2_hi = arb(box.t2_lo), arb(box.t2_hi)
    t3_lo, t3_hi = arb(box.t3_lo), arb(box.t3_hi)
    t4_lo, t4_hi = arb(box.t4_lo), arb(box.t4_hi)
    t5_lo, t5_hi = arb(box.t5_lo), arb(box.t5_hi)
    if bool(t1_lo > pi / 3):
        return True
    if bool(t2_hi < 2 * t1_lo):
        return True
    if bool(t3_hi < 3 * t1_lo) or bool(t3_hi - t2_lo < t1_lo):
        return True
    if bool(t4_hi < 4 * t1_lo) or bool(t4_hi - t3_lo < t1_lo):
        return True
    if bool(t5_hi < 5 * t1_lo) or bool(t5_hi - t4_lo < t1_lo):
        return True
    if bool(2 * pi - t5_lo < t1_lo):
        return True
    if bool(2 * pi - t4_lo < 2 * t1_lo):
        return True
    if bool(2 * pi - t3_lo < 3 * t1_lo):
        return True
    if bool(t2_lo + t5_lo - t1_hi > 2 * pi):
        return True
    return False


def is_inside_hexagon_ball(box: Box6, delta: arb) -> bool:
    """Check whether all of (theta_1, ..., theta_5) lie inside B_delta(theta^*)."""
    if not bool(delta > 0):
        return False
    pi = arb.pi()
    bounds = [
        (arb(box.t1_lo), arb(box.t1_hi), pi / 3),
        (arb(box.t2_lo), arb(box.t2_hi), 2 * pi / 3),
        (arb(box.t3_lo), arb(box.t3_hi), pi),
        (arb(box.t4_lo), arb(box.t4_hi), 4 * pi / 3),
        (arb(box.t5_lo), arb(box.t5_hi), 5 * pi / 3),
    ]
    return all(
        bool(abs(lo - center) <= delta) and bool(abs(hi - center) <= delta)
        for lo, hi, center in bounds
    )


def det6_last_row(
    c1: list[DualArb],
    s1: list[DualArb],
    c2: list[DualArb],
    s2: list[DualArb],
    row6: list[DualArb],
) -> DualArb:
    """Exact 6x6 determinant of [1; c1; s1; c2; s2; row6] via Laplace expansion."""
    n_vars = len(row6[0].d)
    m01: dict[tuple[int, int], DualArb] = {}
    for a in range(6):
        for b in range(a + 1, 6):
            m01[(a, b)] = c1[b] - c1[a]
    m234: dict[tuple[int, int, int], DualArb] = {}
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                m234[(a, b, c)] = (
                    s1[a] * (c2[b] * s2[c] - c2[c] * s2[b])
                    - s1[b] * (c2[a] * s2[c] - c2[c] * s2[a])
                    + s1[c] * (c2[a] * s2[b] - c2[b] * s2[a])
                )
    total = DualArb.const(ZERO, n_vars)
    for j in range(6):
        cols = [c for c in range(6) if c != j]
        cof = DualArb.const(ZERO, n_vars)
        for p in range(5):
            for q in range(p + 1, 5):
                rest = [cols[idx] for idx in range(5) if idx != p and idx != q]
                sign = 1 if ((p + q - 1) % 2 == 0) else -1
                term = m01[(cols[p], cols[q])] * m234[(rest[0], rest[1], rest[2])]
                cof = cof + term if sign == 1 else cof - term
        total = total + row6[j] * cof if (5 + j) % 2 == 0 else total - row6[j] * cof
    return total


def eval_hexagon_system(th: list[DualArb], kappa: DualArb) -> list[DualArb]:
    """Evaluate desingularised E = (E_1..E_5) at (th, kappa), vanishing at all critical points."""
    pi = arb.pi()
    n_vars = len(th[0].d)
    c1 = [t.cos() for t in th]
    s1 = [t.sin() for t in th]
    c2 = [(t * 2).cos() for t in th]
    s2 = [(t * 2).sin() for t in th]

    f1: list[DualArb] = []
    r1: list[DualArb] = []
    r2: list[DualArb] = []
    for a in range(6):
        fa = DualArb.const(ZERO, n_vars)
        r1a = DualArb.const(ZERO, n_vars)
        r2a = DualArb.const(ZERO, n_vars)
        for b in range(6):
            if a == b:
                continue
            diff = th[a] - th[b]
            cd = diff.cos()
            sd = diff.sin()
            kc = kappa * cd
            fa = fa + sd * kc.exp()
            r1a = r1a + sd * cd * kc.psi_expm1()
            r2a = r2a + sd * cd * cd * kc.psi2()
        f1.append(fa)
        r1.append(r1a)
        r2.append(r2a)

    u1 = [(pi * a / 3).cos() for a in range(6)]
    u2 = [(pi * a / 3).sin() for a in range(6)]
    u3 = [(2 * pi * a / 3).cos() for a in range(6)]
    u4 = [(2 * pi * a / 3).sin() for a in range(6)]

    e1 = DualArb.const(ZERO, n_vars)
    e2 = DualArb.const(ZERO, n_vars)
    for a in range(6):
        e1 = e1 + u1[a] * f1[a]
        e2 = e2 + u2[a] * f1[a]

    cc = DualArb.const(ZERO, n_vars)
    ss = DualArb.const(ZERO, n_vars)
    cs = DualArb.const(ZERO, n_vars)
    for a in range(6):
        cc = cc + c1[a] * c1[a]
        ss = ss + s1[a] * s1[a]
        cs = cs + c1[a] * s1[a]
    gram = cc * ss - cs * cs

    out = [e1, e2]
    for u in (u3, u4):
        uc = DualArb.const(ZERO, n_vars)
        us = DualArb.const(ZERO, n_vars)
        for a in range(6):
            uc = uc + u[a] * c1[a]
            us = us + u[a] * s1[a]
        alpha = ss * uc - cs * us
        beta = cc * us - cs * uc
        val = DualArb.const(ZERO, n_vars)
        for a in range(6):
            w_a = gram * u[a] - alpha * c1[a] - beta * s1[a]
            val = val + w_a * r1[a]
        out.append(val)

    e5 = det6_last_row(c1, s1, c2, s2, r2)
    out.append(e5)
    return out


def certify_hexagon_neighbourhood(
    delta: Fraction = DEFAULT_DELTA,
    kappa_max: Fraction = DEFAULT_KAPPA_MAX,
    theta_splits: int = 3,
    max_k_subintervals: int = 1024,
) -> PartAOutcome:
    """Certify by interval MVT that theta^* is the unique zero of E(., kappa) in B_delta."""
    use_working_precision()
    start = time.perf_counter()
    if delta <= 0 or kappa_max <= 0 or theta_splits < 1:
        return PartAOutcome(
            False, delta, kappa_max, 0, 0, math.inf, time.perf_counter() - start
        )

    pi = arb.pi()
    delta_arb = to_arb(delta)
    step = (2 * delta_arb) / theta_splits
    half_step = step / 2
    sub_centers: list[list[arb]] = []
    for i in range(1, 6):
        base = pi * i / 3 - delta_arb
        sub_centers.append([base + (2 * s + 1) * half_step for s in range(theta_splits)])

    theta_boxes: list[list[DualArb]] = []
    for idx_tuple in itertools.product(range(theta_splits), repeat=5):
        box_th = [DualArb.const(ZERO, 5)] + [
            DualArb.var(sub_centers[i][idx_tuple[i]] + arb(0, half_step.upper()), i, 5)
            for i in range(5)
        ]
        theta_boxes.append(box_th)

    th_mid = [DualArb.const(ZERO, 5)] + [DualArb.var(pi * i / 3, i - 1, 5) for i in range(1, 6)]

    k_top = float(kappa_max)
    while not bool(arb(k_top) >= to_arb(kappa_max)):
        k_top = math.nextafter(k_top, math.inf)

    stack: list[tuple[float, float]] = [(0.0, k_top)]
    k_sub = 0
    worst_norm = 0.0
    while stack:
        k_lo, k_hi = stack.pop()
        k_sub += 1
        k_iv, k_mid, _ = _interval_from_floats(k_lo, k_hi)
        jac_mid_arb = eval_hexagon_system(th_mid, DualArb.const(k_mid, 5))
        j_mid = np.array(
            [[float(jac_mid_arb[r].d[c].mid()) for c in range(5)] for r in range(5)],
            dtype=np.float64,
        )
        try:
            a_np = np.linalg.inv(j_mid)
        except np.linalg.LinAlgError:
            return PartAOutcome(
                False,
                delta,
                kappa_max,
                k_sub,
                len(theta_boxes),
                math.inf,
                time.perf_counter() - start,
            )

        slice_ok = True
        slice_worst = 0.0
        for th_box in theta_boxes:
            jac_iv = eval_hexagon_system(th_box, DualArb.const(k_iv, 5))
            for r in range(5):
                row_sum = ZERO
                for c in range(5):
                    prod = ZERO
                    for ell in range(5):
                        prod = prod + arb(float(a_np[r, ell])) * jac_iv[ell].d[c]
                    entry = (ONE - prod) if r == c else (-prod)
                    row_sum = row_sum + abs(entry)
                if not bool(row_sum < ONE):
                    slice_ok = False
                    break
                slice_worst = max(slice_worst, float(row_sum.upper()))
            if not slice_ok:
                break

        if slice_ok:
            worst_norm = max(worst_norm, slice_worst)
            continue

        if k_sub >= max_k_subintervals or k_hi - k_lo < MIN_WIDTH:
            return PartAOutcome(
                False,
                delta,
                kappa_max,
                k_sub,
                len(theta_boxes),
                math.inf,
                time.perf_counter() - start,
            )
        mid = 0.5 * (k_lo + k_hi)
        stack.append((k_lo, mid))
        stack.append((mid, k_hi))

    return PartAOutcome(
        True,
        delta,
        kappa_max,
        k_sub,
        len(theta_boxes),
        worst_norm,
        time.perf_counter() - start,
    )


def _centered_nonzero(mid_val: arb, grad: tuple[arb, ...], rads: tuple[arb, ...]) -> bool:
    radius = ZERO
    for g, r in zip(grad, rads, strict=True):
        radius = radius + abs(g) * r
    return _ball_nonzero(mid_val + arb(0, radius.upper()))


def _centered_positive(mid_val: arb, grad: tuple[arb, ...], rads: tuple[arb, ...]) -> bool:
    radius = ZERO
    for g, r in zip(grad, rads, strict=True):
        radius = radius + abs(g) * r
    return _ball_above_zero(mid_val - radius)


def _centered_negative(mid_val: arb, grad: tuple[arb, ...], rads: tuple[arb, ...]) -> bool:
    radius = ZERO
    for g, r in zip(grad, rads, strict=True):
        radius = radius + abs(g) * r
    return _ball_above_zero(-(mid_val + radius))


def _direct_f1_h1(box: Box6) -> str | None:
    """Fast non-dual Arb check for F1 nonzero or H1 positive."""
    th = [ZERO] + [
        _interval_from_floats(lo, hi)[0]
        for lo, hi in [
            (box.t1_lo, box.t1_hi),
            (box.t2_lo, box.t2_hi),
            (box.t3_lo, box.t3_hi),
            (box.t4_lo, box.t4_hi),
            (box.t5_lo, box.t5_hi),
        ]
    ]
    k_iv = _interval_from_floats(box.k_lo, box.k_hi)[0]
    cd = [[ONE] * 6 for _ in range(6)]
    sd = [[ZERO] * 6 for _ in range(6)]
    ek = [[ZERO] * 6 for _ in range(6)]
    ek0 = k_iv.exp()
    for a in range(6):
        ek[a][a] = ek0
        for b in range(a + 1, 6):
            d = th[a] - th[b]
            c = d.cos()
            s = d.sin()
            e = (k_iv * c).exp()
            cd[a][b] = c
            cd[b][a] = c
            sd[a][b] = s
            sd[b][a] = -s
            ek[a][b] = e
            ek[b][a] = e
    for a in range(6):
        fa = ZERO
        for b in range(6):
            if a != b:
                fa = fa + sd[a][b] * ek[a][b]
        if _ball_nonzero(fa):
            return "f1d"
    k2_0 = -ek0
    k2 = [[ZERO] * 6 for _ in range(6)]
    upp = [ZERO] * 6
    for a in range(6):
        k2[a][a] = k2_0
        ua = k2_0
        for b in range(6):
            if b != a:
                if b > a:
                    v = (k_iv * sd[a][b] * sd[a][b] - cd[a][b]) * ek[a][b]
                    k2[a][b] = v
                    k2[b][a] = v
                ua = ua + k2[a][b]
        upp[a] = ua
    for a in range(6):
        for b in range(a + 1, 6):
            if _ball_above_zero(-(upp[a] + upp[b] - TWO * k2_0 + TWO * k2[a][b])):
                return "h1d"
    return None


_TRIPLES = tuple(
    (i, j, ell) for i in range(6) for j in range(i + 1, 6) for ell in range(j + 1, 6)
)
_PAIRS = tuple((a, c) for a in range(6) for c in range(a + 1, 6))


def _eval_f1_h1_dual(
    th: list[DualArb], kappa: DualArb
) -> tuple[list[DualArb], list[DualArb], list[list[DualArb]], list[list[DualArb]]]:
    n_vars = len(th[0].d)
    cd = [[DualArb.const(ONE, n_vars)] * 6 for _ in range(6)]
    sd = [[DualArb.const(ZERO, n_vars)] * 6 for _ in range(6)]
    ek = [[DualArb.const(ZERO, n_vars)] * 6 for _ in range(6)]
    ek0 = kappa.exp()
    for a in range(6):
        ek[a][a] = ek0
        for b in range(a + 1, 6):
            d = th[a] - th[b]
            c = d.cos()
            s = d.sin()
            e = (kappa * c).exp()
            cd[a][b] = c
            cd[b][a] = c
            sd[a][b] = s
            sd[b][a] = -s
            ek[a][b] = e
            ek[b][a] = e
    f1: list[DualArb] = []
    for a in range(6):
        fa = DualArb.const(ZERO, n_vars)
        for b in range(6):
            if a != b:
                fa = fa + sd[a][b] * ek[a][b]
        f1.append(fa)
    k2_0 = -ek0
    k2 = [[DualArb.const(ZERO, n_vars)] * 6 for _ in range(6)]
    upp: list[DualArb] = []
    for a in range(6):
        k2[a][a] = k2_0
        ua = k2_0
        for b in range(6):
            if b != a:
                if b > a:
                    v = (kappa * sd[a][b] * sd[a][b] - cd[a][b]) * ek[a][b]
                    k2[a][b] = v
                    k2[b][a] = v
                ua = ua + k2[a][b]
        upp.append(ua)
    h1: list[DualArb] = []
    for a in range(6):
        for b in range(a + 1, 6):
            h1.append(-(upp[a] + upp[b] - TWO * k2_0 + TWO * k2[a][b]))
    return f1, h1, cd, sd


def pair_div_s1(
    th: list[DualArb], kappa: DualArb, a: int, b: int
) -> tuple[DualArb, DualArb, DualArb]:
    """Divided difference D_{ab} = c_mid Re(rho_1) + s_mid Im(rho_1) + kappa s_tail."""
    sigma = th[b] - th[a]
    half_s = sigma * 0.5
    mid_ab = (th[a] + th[b]) * 0.5
    sinc_s = sigma.sinc()
    sinc_h = half_s.sinc()
    c_mid = mid_ab.cos() * sinc_h
    s_mid = mid_ab.sin() * sinc_h
    s_tail = TWO * sinc_s * _phi1(sigma.cos(), kappa)
    for j in range(6):
        if j == a or j == b:
            continue
        tj = th[j] - th[a]
        mid_ang = tj - half_s
        sin_m = mid_ang.sin()
        cos_m = mid_ang.cos()
        t_minus = tj - sigma
        phi_tj = _phi1(tj.cos(), kappa)
        d_cos = -(sigma * sin_m * sinc_h)
        d_j = (
            cos_m * sinc_h * phi_tj
            - t_minus.sin()
            * (kappa * t_minus.cos()).exp()
            * sin_m
            * sinc_h
            * (kappa * d_cos).psi_expm1()
        )
        s_tail = s_tail + d_j
    return c_mid, s_mid, s_tail


def _pair_div_s2(
    th: list[DualArb], kappa: DualArb, a: int, b: int
) -> tuple[DualArb, DualArb, DualArb, DualArb, DualArb]:
    """Divided difference D_{ab} = c1 X1 + s1 Y1 + kappa(c2 X2 + s2 Y2) + kappa^2 s2_tail."""
    sigma = th[b] - th[a]
    half_s = sigma * 0.5
    mid_ab = (th[a] + th[b]) * 0.5
    sinc_s = sigma.sinc()
    sinc_h = half_s.sinc()
    sinc_3h = (sigma * 1.5).sinc()
    c1 = mid_ab.cos() * sinc_h
    s1 = mid_ab.sin() * sinc_h
    c2 = (mid_ab * 2).cos() * sinc_s
    s2 = (mid_ab * 2).sin() * sinc_s
    cs = sigma.cos()
    s2_tail = TWO * sinc_s * cs * cs * (kappa * cs).psi2()
    for j in range(6):
        if j == a or j == b:
            continue
        ta = th[a] - th[j]
        tb = th[b] - th[j]
        tm = (ta + tb) * 0.5
        dh = (tm * 3).cos() * sinc_3h * 0.75 + tm.cos() * sinc_h * 0.25
        ca = ta.cos()
        cb = tb.cos()
        za = kappa * ca
        zb = kappa * cb
        hb = tb.sin() * cb * cb
        d_psi2 = psi2_divdiff(za, zb) * kappa * (-(tm.sin() * sinc_h))
        s2_tail = s2_tail + dh * za.psi2() + hb * d_psi2
    return c1, s1, c2, s2, s2_tail


def _det4(m: list[list[DualArb]]) -> DualArb:
    def det3(
        r1: list[DualArb], r2: list[DualArb], r3: list[DualArb], c0: int, c1: int, c2: int
    ) -> DualArb:
        return (
            r1[c0] * (r2[c1] * r3[c2] - r2[c2] * r3[c1])
            - r1[c1] * (r2[c0] * r3[c2] - r2[c2] * r3[c0])
            + r1[c2] * (r2[c0] * r3[c1] - r2[c1] * r3[c0])
        )

    return (
        m[0][0] * det3(m[1], m[2], m[3], 1, 2, 3)
        - m[0][1] * det3(m[1], m[2], m[3], 0, 2, 3)
        + m[0][2] * det3(m[1], m[2], m[3], 0, 1, 3)
        - m[0][3] * det3(m[1], m[2], m[3], 0, 1, 2)
    )


def eval_w_tri(
    th: list[DualArb], kappa: DualArb, r2: list[DualArb]
) -> tuple[list[DualArb], DualArb]:
    """5x5 elimination of (X1, Y1, kappa X2, kappa Y2) from D01, D23, D45, F1_0, F1_2."""
    c1_01, s1_01, c2_01, s2_01, st_01 = _pair_div_s2(th, kappa, 0, 1)
    c1_23, s1_23, c2_23, s2_23, st_23 = _pair_div_s2(th, kappa, 2, 3)
    c1_45, s1_45, c2_45, s2_45, st_45 = _pair_div_s2(th, kappa, 4, 5)
    rows = [
        [c1_01, s1_01, c2_01, s2_01],
        [c1_23, s1_23, c2_23, s2_23],
        [c1_45, s1_45, c2_45, s2_45],
        [th[0].sin(), -th[0].cos(), (th[0] * 2).sin() * 0.5, -(th[0] * 2).cos() * 0.5],
        [th[2].sin(), -th[2].cos(), (th[2] * 2).sin() * 0.5, -(th[2] * 2).cos() * 0.5],
    ]
    tails = [st_01, st_23, st_45, r2[0], r2[2]]
    betas: list[DualArb] = []
    for i in range(5):
        sub = [rows[r] for r in range(5) if r != i]
        d = _det4(sub)
        betas.append(d if i % 2 == 0 else -d)
    w_tri = (
        betas[0] * tails[0]
        + betas[1] * tails[1]
        + betas[2] * tails[2]
        + betas[3] * tails[3]
        + betas[4] * tails[4]
    )
    return betas[:3], w_tri


def certify_box(
    args: tuple[Box6, Fraction, int],
) -> PartBOutcome:
    """Certify a single 6D sub-box using DFS branch-and-bound."""
    root_box, delta, max_boxes = args
    use_working_precision()
    start = time.perf_counter()
    delta_arb = to_arb(delta)

    stack: list[Box6] = [root_box]
    boxes = outside = in_hex = f1d = h1d = f1 = h1 = f2 = w2 = anti = f3 = tri = 0
    smallest = math.inf

    while stack:
        box = stack.pop()
        boxes += 1
        w = box.width()
        if is_outside_d6(box):
            outside += 1
            continue
        if is_inside_hexagon_ball(box, delta_arb):
            in_hex += 1
            continue
        direct = _direct_f1_h1(box)
        if direct == "f1d":
            f1d += 1
            continue
        if direct == "h1d":
            h1d += 1
            continue

        if w < 0.65:
            bnds = [
                _interval_from_floats(box.t1_lo, box.t1_hi),
                _interval_from_floats(box.t2_lo, box.t2_hi),
                _interval_from_floats(box.t3_lo, box.t3_hi),
                _interval_from_floats(box.t4_lo, box.t4_hi),
                _interval_from_floats(box.t5_lo, box.t5_hi),
                _interval_from_floats(box.k_lo, box.k_hi),
            ]
            rads = tuple(r for _, _, r in bnds)
            # 0-var DualArb for midpoint: zero derivative work, exact same formulas.
            th_m = [DualArb.const(ZERO, 0)] + [DualArb.const(bnds[i][1], 0) for i in range(5)]
            k_m = DualArb.const(bnds[5][1], 0)
            th_iv = [DualArb.const(ZERO, 6)] + [DualArb.var(bnds[i][0], i, 6) for i in range(5)]
            k_iv = DualArb.var(bnds[5][0], 5, 6)

            f1_m, h1_m, cd_m, sd_m = _eval_f1_h1_dual(th_m, k_m)
            f1_iv, h1_iv, cd_iv, sd_iv = _eval_f1_h1_dual(th_iv, k_iv)
            if any(_centered_nonzero(m.val, iv.d, rads) for m, iv in zip(f1_m, f1_iv, strict=True)):
                f1 += 1
                continue
            if any(bool(m.val > 0) for m in h1_m) and any(
                _centered_positive(m.val, iv.d, rads) for m, iv in zip(h1_m, h1_iv, strict=True)
            ):
                h1 += 1
                continue

            if w < 0.45:
                # 0-var midpoint r1 first
                r1_m: list[DualArb] = []
                for a in range(6):
                    rm = DualArb.const(ZERO, 0)
                    for b in range(6):
                        if a != b:
                            rm = rm + sd_m[a][b] * _phi1(cd_m[a][b], k_m)
                    r1_m.append(rm)

                # Rank triples by midpoint |F2| so we only build 6-var DualArb for top candidates
                f2_m_vals = [
                    (
                        abs(
                            float(
                                (
                                    sd_m[j][ell] * r1_m[i]
                                    + sd_m[ell][i] * r1_m[j]
                                    + sd_m[i][j] * r1_m[ell]
                                ).val.mid()
                            )
                        ),
                        idx,
                    )
                    for idx, (i, j, ell) in enumerate(_TRIPLES)
                ]
                f2_m_vals.sort(reverse=True)

                r1_iv: list[DualArb] = []
                for a in range(6):
                    riv = DualArb.const(ZERO, 6)
                    for b in range(6):
                        if a != b:
                            riv = riv + sd_iv[a][b] * _phi1(cd_iv[a][b], k_iv)
                    r1_iv.append(riv)

                f2_pruned = False
                for mag, idx in f2_m_vals[:3]:
                    if mag == 0.0:
                        break
                    i, j, ell = _TRIPLES[idx]
                    vm = sd_m[j][ell] * r1_m[i] + sd_m[ell][i] * r1_m[j] + sd_m[i][j] * r1_m[ell]
                    viv = (
                        sd_iv[j][ell] * r1_iv[i]
                        + sd_iv[ell][i] * r1_iv[j]
                        + sd_iv[i][j] * r1_iv[ell]
                    )
                    if _centered_nonzero(vm.val, viv.d, rads):
                        f2_pruned = True
                        break
                if f2_pruned:
                    f2 += 1
                    continue

                c1_m = [t.cos() for t in th_m]
                s1_m = [t.sin() for t in th_m]
                c01_m, s01_m, st01_m = pair_div_s1(th_m, k_m, 0, 1)

                # Select W2 candidate pairs whose midpoint has det and W2 of the same strict sign
                w2_cands: list[tuple[float, int, int, DualArb, DualArb, bool]] = []
                for a, c in _PAIRS:
                    dm = sd_m[c][a]
                    if not _ball_nonzero(dm.val):
                        continue
                    wm = (
                        c01_m * (c1_m[c] * r1_m[a] - c1_m[a] * r1_m[c])
                        + s01_m * (s1_m[c] * r1_m[a] - s1_m[a] * r1_m[c])
                        + dm * st01_m
                    )
                    pos_d = bool(dm.val > 0)
                    if (pos_d and bool(wm.val > 0)) or ((not pos_d) and bool(wm.val < 0)):
                        w2_cands.append((abs(float(wm.val.mid())), a, c, dm, wm, pos_d))

                c1_iv: list[DualArb] | None = None
                s1_iv: list[DualArb] | None = None
                c01_iv: DualArb | None = None
                s01_iv: DualArb | None = None
                st01_iv: DualArb | None = None

                if w2_cands:
                    w2_cands.sort(key=lambda x: x[0], reverse=True)
                    c1_iv = [t.cos() for t in th_iv]
                    s1_iv = [t.sin() for t in th_iv]
                    c01_iv, s01_iv, st01_iv = pair_div_s1(th_iv, k_iv, 0, 1)
                    w2_pruned = False
                    for _, a, c, dm, wm, pos_d in w2_cands[:3]:
                        div = sd_iv[c][a]
                        if pos_d and not _centered_positive(dm.val, div.d, rads):
                            continue
                        if (not pos_d) and not _centered_negative(dm.val, div.d, rads):
                            continue
                        wiv = (
                            c01_iv * (c1_iv[c] * r1_iv[a] - c1_iv[a] * r1_iv[c])
                            + s01_iv * (s1_iv[c] * r1_iv[a] - s1_iv[a] * r1_iv[c])
                            + div * st01_iv
                        )
                        if (pos_d and _centered_positive(wm.val, wiv.d, rads)) or (
                            (not pos_d) and _centered_negative(wm.val, wiv.d, rads)
                        ):
                            w2_pruned = True
                            break
                    if w2_pruned:
                        w2 += 1
                        continue

                if bool(abs(th_iv[4].val - th_iv[3].val) < arb("0.5")):
                    c34_m, s34_m, st34_m = pair_div_s1(th_m, k_m, 3, 4)
                    e = 2
                    a1m = -c34_m * c1_m[e] - s34_m * s1_m[e]
                    a2m = c01_m * c1_m[e] + s01_m * s1_m[e]
                    a3m = c01_m * s34_m - s01_m * c34_m
                    wam = a1m * st01_m + a2m * st34_m + a3m * r1_m[e]
                    pos_anti = bool(a1m.val > 0) and bool(a2m.val > 0) and bool(wam.val > 0)
                    neg_anti = bool(a1m.val < 0) and bool(a2m.val < 0) and bool(wam.val < 0)
                    if pos_anti or neg_anti:
                        if c1_iv is None:
                            c1_iv = [t.cos() for t in th_iv]
                            s1_iv = [t.sin() for t in th_iv]
                            c01_iv, s01_iv, st01_iv = pair_div_s1(th_iv, k_iv, 0, 1)
                        assert s1_iv is not None and c01_iv is not None
                        assert s01_iv is not None and st01_iv is not None
                        c34_iv, s34_iv, st34_iv = pair_div_s1(th_iv, k_iv, 3, 4)
                        a1i = -c34_iv * c1_iv[e] - s34_iv * s1_iv[e]
                        a2i = c01_iv * c1_iv[e] + s01_iv * s1_iv[e]
                        a3i = c01_iv * s34_iv - s01_iv * c34_iv
                        wai = a1i * st01_iv + a2i * st34_iv + a3i * r1_iv[e]
                        if (
                            pos_anti
                            and _centered_positive(a1m.val, a1i.d, rads)
                            and _centered_positive(a2m.val, a2i.d, rads)
                            and _centered_positive(wam.val, wai.d, rads)
                        ) or (
                            neg_anti
                            and _centered_negative(a1m.val, a1i.d, rads)
                            and _centered_negative(a2m.val, a2i.d, rads)
                            and _centered_negative(wam.val, wai.d, rads)
                        ):
                            anti += 1
                            continue

                if w < 0.25:
                    r2_m: list[DualArb] = []
                    for a in range(6):
                        rm = DualArb.const(ZERO, 0)
                        for b in range(6):
                            if a != b:
                                rm = rm + (
                                    sd_m[a][b]
                                    * cd_m[a][b]
                                    * cd_m[a][b]
                                    * (k_m * cd_m[a][b]).psi2()
                                )
                        r2_m.append(rm)
                    c2_m = [(t * 2).cos() for t in th_m]
                    s2_m = [(t * 2).sin() for t in th_m]
                    f3_m = det6_last_row(c1_m, s1_m, c2_m, s2_m, r2_m)

                    r2_iv: list[DualArb] | None = None
                    if _ball_nonzero(f3_m.val):
                        if c1_iv is None:
                            c1_iv = [t.cos() for t in th_iv]
                            s1_iv = [t.sin() for t in th_iv]
                        assert s1_iv is not None
                        r2_iv = []
                        for a in range(6):
                            riv = DualArb.const(ZERO, 6)
                            for b in range(6):
                                if a != b:
                                    riv = riv + (
                                        sd_iv[a][b]
                                        * cd_iv[a][b]
                                        * cd_iv[a][b]
                                        * (k_iv * cd_iv[a][b]).psi2()
                                    )
                            r2_iv.append(riv)
                        c2_iv = [(t * 2).cos() for t in th_iv]
                        s2_iv = [(t * 2).sin() for t in th_iv]
                        f3_iv = det6_last_row(c1_iv, s1_iv, c2_iv, s2_iv, r2_iv)
                        if _centered_nonzero(f3_m.val, f3_iv.d, rads):
                            f3 += 1
                            continue

                    if (
                        bool(abs(th_iv[3].val - th_iv[2].val) < arb("0.4"))
                        and bool(abs(th_iv[5].val - th_iv[4].val) < arb("0.4"))
                    ):
                        bm, wtm = eval_w_tri(th_m, k_m, r2_m)
                        pos_tri = all(bool(b.val > 0) for b in bm) and bool(wtm.val > 0)
                        neg_tri = all(bool(b.val < 0) for b in bm) and bool(wtm.val < 0)
                        if pos_tri or neg_tri:
                            if r2_iv is None:
                                r2_iv = []
                                for a in range(6):
                                    riv = DualArb.const(ZERO, 6)
                                    for b in range(6):
                                        if a != b:
                                            riv = riv + (
                                                sd_iv[a][b]
                                                * cd_iv[a][b]
                                                * cd_iv[a][b]
                                                * (k_iv * cd_iv[a][b]).psi2()
                                            )
                                    r2_iv.append(riv)
                            bi, wti = eval_w_tri(th_iv, k_iv, r2_iv)
                            if (
                                pos_tri
                                and all(
                                    _centered_positive(b1.val, b2.d, rads)
                                    for b1, b2 in zip(bm, bi, strict=True)
                                )
                                and _centered_positive(wtm.val, wti.d, rads)
                            ) or (
                                neg_tri
                                and all(
                                    _centered_negative(b1.val, b2.d, rads)
                                    for b1, b2 in zip(bm, bi, strict=True)
                                )
                                and _centered_negative(wtm.val, wti.d, rads)
                            ):
                                tri += 1
                                continue

        smallest = min(smallest, w)
        if w < MIN_WIDTH or boxes >= max_boxes:
            return PartBOutcome(
                False,
                boxes,
                outside,
                in_hex,
                f1d,
                h1d,
                f1,
                h1,
                f2,
                w2,
                anti,
                f3,
                tri,
                smallest,
                box,
                time.perf_counter() - start,
            )
        left, right = box.split()
        stack.append(right)
        stack.append(left)

    return PartBOutcome(
        True,
        boxes,
        outside,
        in_hex,
        f1d,
        h1d,
        f1,
        h1,
        f2,
        w2,
        anti,
        f3,
        tri,
        smallest,
        None,
        time.perf_counter() - start,
    )


def certify_complement(
    delta: Fraction = DEFAULT_DELTA,
    kappa_max: Fraction = DEFAULT_KAPPA_MAX,
    split_depth: int = 14,
    workers: int | None = None,
    max_boxes_per_task: int = MAX_BOXES_PER_SLICE,
    verbose: bool = False,
) -> PartBOutcome:
    """Certify D6 \\ B_delta x [0, kappa_max] has no second-order critical point."""
    use_working_precision()
    start = time.perf_counter()
    if kappa_max <= 0 or split_depth < 0:
        return PartBOutcome(
            False, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, math.inf, None, time.perf_counter() - start
        )
    k_top = float(kappa_max)
    while not bool(arb(k_top) >= to_arb(kappa_max)):
        k_top = math.nextafter(k_top, math.inf)

    pi = arb.pi()
    root_box = Box6(0.0, 1.05, 0.0, 4.19, 0.0, 6.29, 0.0, 6.29, 0.0, 6.29, 0.0, k_top)
    assert bool(arb(1.05) > pi / 3)
    assert bool(arb(4.19) > 4 * pi / 3)
    assert bool(arb(6.29) > 2 * pi)

    # Pre-split the single 6D tree to split_depth, pruning coarse outside/direct boxes immediately.
    delta_arb = to_arb(delta)
    frontier: list[Box6] = [root_box]
    pre_boxes = pre_out = pre_hex = pre_f1d = pre_h1d = 0
    for _ in range(split_depth):
        next_frontier: list[Box6] = []
        for b in frontier:
            pre_boxes += 1
            if is_outside_d6(b):
                pre_out += 1
                continue
            if is_inside_hexagon_ball(b, delta_arb):
                pre_hex += 1
                continue
            d = _direct_f1_h1(b)
            if d == "f1d":
                pre_f1d += 1
                continue
            if d == "h1d":
                pre_h1d += 1
                continue
            left, right = b.split()
            next_frontier.append(left)
            next_frontier.append(right)
        frontier = next_frontier

    if verbose:
        dt_pre = time.perf_counter() - start
        print(
            f"  pre-split depth={split_depth}: {len(frontier)} active 6D sub-boxes "
            f"(pruned {pre_out} out, {pre_f1d} f1d, {pre_h1d} h1d in {dt_pre:.2f}s)",
            flush=True,
        )

    tasks = [(b, delta, max_boxes_per_task) for b in frontier]
    n_workers = workers if workers is not None else min(max(len(tasks), 1), os.cpu_count() or 1)
    results: list[PartBOutcome] = []
    if n_workers <= 1 or len(tasks) <= 1:
        for t in tasks:
            results.append(certify_box(t))
    else:
        with ProcessPoolExecutor(max_workers=n_workers) as pool:
            fut_map = {pool.submit(certify_box, t): idx for idx, t in enumerate(tasks)}
            done = 0
            for fut in as_completed(fut_map):
                r = fut.result()
                results.append(r)
                done += 1
                if verbose and (done % 50 == 0 or done >= len(tasks) - 10 or not r.proved):
                    tot = pre_boxes + sum(x.boxes for x in results)
                    print(
                        f"  progress {done}/{len(tasks)} tasks: total_boxes={tot} "
                        f"last_proved={r.proved} last_boxes={r.boxes} "
                        f"dt={time.perf_counter()-start:.1f}s",
                        flush=True,
                    )
                    if not r.proved and r.stuck is not None:
                        print(f"    STUCK: {r.stuck}", flush=True)

    proved = all(r.proved for r in results)
    stuck = next((r.stuck for r in results if not r.proved), None)
    return PartBOutcome(
        proved=proved,
        boxes=pre_boxes + sum(r.boxes for r in results),
        outside=pre_out + sum(r.outside for r in results),
        in_hexagon=pre_hex + sum(r.in_hexagon for r in results),
        by_f1_direct=pre_f1d + sum(r.by_f1_direct for r in results),
        by_h1_direct=pre_h1d + sum(r.by_h1_direct for r in results),
        by_f1=sum(r.by_f1 for r in results),
        by_h1=sum(r.by_h1 for r in results),
        by_f2=sum(r.by_f2 for r in results),
        by_w2=sum(r.by_w2 for r in results),
        by_anti=sum(r.by_anti for r in results),
        by_f3=sum(r.by_f3 for r in results),
        by_tri=sum(r.by_tri for r in results),
        smallest_width=min((r.smallest_width for r in results), default=math.inf),
        stuck=stuck,
        seconds=time.perf_counter() - start,
    )


def certify_n6_small_kappa(
    delta: Fraction = DEFAULT_DELTA,
    kappa_max: Fraction = DEFAULT_KAPPA_MAX,
    split_depth: int = 14,
    workers: int | None = None,
    max_boxes_per_task: int = MAX_BOXES_PER_SLICE,
    verbose: bool = False,
) -> CertificateOutcome:
    """Run both Part A (hexagon uniqueness) and Part B (complement branch-and-bound)."""
    part_a = certify_hexagon_neighbourhood(delta=delta, kappa_max=kappa_max)
    if verbose:
        print(
            f"Part A (hexagon B_{part_a.delta}, kappa in [0, {part_a.kappa_max}]): "
            f"proved={part_a.proved}, k_sub={part_a.k_subintervals}, "
            f"theta_sub={part_a.theta_subboxes}, max_row_norm={part_a.max_row_norm:.6f}, "
            f"time={part_a.seconds:.2f}s",
            flush=True,
        )
    part_b = certify_complement(
        delta=delta,
        kappa_max=kappa_max,
        split_depth=split_depth,
        workers=workers,
        max_boxes_per_task=max_boxes_per_task,
        verbose=verbose,
    )
    return CertificateOutcome(part_a=part_a, part_b=part_b)


def main() -> None:
    parser = argparse.ArgumentParser(description="Certify P2 for n = 6 and 0 < kappa <= 0.67.")
    parser.add_argument("--delta", type=Fraction, default=DEFAULT_DELTA)
    parser.add_argument("--kappa-max", type=Fraction, default=DEFAULT_KAPPA_MAX)
    parser.add_argument("--split-depth", type=int, default=14)
    parser.add_argument("--workers", type=int, default=None)
    parser.add_argument("--max-boxes-per-task", type=int, default=MAX_BOXES_PER_SLICE)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()

    out = certify_n6_small_kappa(
        delta=args.delta,
        kappa_max=args.kappa_max,
        split_depth=args.split_depth,
        workers=args.workers,
        max_boxes_per_task=args.max_boxes_per_task,
        verbose=args.verbose,
    )
    pa = out.part_a
    pb = out.part_b
    print(
        f"Part A (hexagon B_{pa.delta}, kappa in [0, {pa.kappa_max}]): "
        f"proved={pa.proved}, k_sub={pa.k_subintervals}, theta_sub={pa.theta_subboxes}, "
        f"max_row_norm={pa.max_row_norm:.6f}, time={pa.seconds:.2f}s"
    )
    print(
        f"Part B (complement D6 \\ B_{pa.delta}, kappa in [0, {pa.kappa_max}]): "
        f"proved={pb.proved}, boxes={pb.boxes}, outside={pb.outside}, in_hex={pb.in_hexagon}, "
        f"f1d={pb.by_f1_direct}, h1d={pb.by_h1_direct}, f1={pb.by_f1}, h1={pb.by_h1}, "
        f"f2={pb.by_f2}, w2={pb.by_w2}, anti={pb.by_anti}, f3={pb.by_f3}, tri={pb.by_tri}, "
        f"min_w={pb.smallest_width:.2e}, time={pb.seconds:.2f}s"
    )
    if not (pa.proved and pb.proved):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
