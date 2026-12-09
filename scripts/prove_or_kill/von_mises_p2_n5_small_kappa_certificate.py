"""Ball-arithmetic certificate for P2 of the von Mises circle energy at n = 5, 0 < kappa <= 0.345.

Bead: minilab-6b6d72 (child of minilab-55285a). Combined with PR #52 (which proves (W_5)
and hence P2 for n = 5 and all kappa >= 0.345), this settles Property P2 (and thus
parts (a) and (c) of the conjecture) for n = 5 across every kappa > 0.

Run:

    uv run python scripts/prove_or_kill/von_mises_p2_n5_small_kappa_certificate.py
"""

from __future__ import annotations

import argparse
import heapq
import math
import time
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from flint import arb, ctx

PRECISION_BITS = 64
DEFAULT_DELTA = Fraction(1, 64)
DEFAULT_KAPPA_MAX = Fraction(69, 200)  # 0.345, matching PR #52's lower end
MIN_WIDTH = 2.0**-24
MAX_BOXES = 2_000_000

ZERO = arb(0)
ONE = arb(1)
TWO = arb(2)

# Precompute exact factorial reciprocals as Rational/arb builders on demand.
_SINC_ORDER = 12
_PSI_ORDER = 16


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


@dataclass(frozen=True)
class DualArb:
    """First-order forward-mode automatic differentiation over Arb balls."""

    val: arb
    d: tuple[arb, ...]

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
        if abs(z) < arb("1.5"):
            z2 = z * z
            val_sum = ZERO
            deriv_sum = ZERO
            pow_even = ONE  # z^(2m)
            pow_odd = z  # z^(2m+1)
            fact = ONE  # (2m+1)!
            sign = ONE
            for m in range(_SINC_ORDER):
                if m > 0:
                    fact = fact * (2 * m) * (2 * m + 1)
                    sign = -sign
                    pow_even = pow_even * z2
                    deriv_sum = deriv_sum + (sign * (2 * m) / fact) * pow_odd
                    pow_odd = pow_odd * z2
                val_sum = val_sum + (sign / fact) * pow_even
            # Remainder for sinc(z): sum_{m>=N} |z|^{2m}/(2m+1)! <= 2 |z|^{2N}/(2N+1)! for |z|<1.5
            fact_next = fact * (2 * _SINC_ORDER) * (2 * _SINC_ORDER + 1)
            z_abs = abs(z)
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
        if abs(z) < ONE:
            val_sum = ZERO
            deriv_sum = ZERO
            z_pow = ONE
            z_prev = ONE
            fact = ONE  # (m+1)!
            for m in range(_PSI_ORDER):
                fact = fact * (m + 1)
                val_sum = val_sum + z_pow / fact
                if m >= 1:
                    deriv_sum = deriv_sum + (m / fact) * z_prev
                    z_prev = z_prev * z
                z_pow = z_pow * z
            # Remainder bounds:
            # |R| <= |z|^N exp(|z|) / (N+1)!
            # |R'| <= sum_{j>=0} (N+j) |z|^{N-1+j} / (N+1+j)! <= |z|^{N-1} exp(|z|) / N!
            z_abs = abs(z)
            ez = z_abs.exp()
            fact_n = fact
            fact_n1 = fact * (_PSI_ORDER + 1)
            rem_val = (z_abs**_PSI_ORDER) * ez / fact_n1
            rem_der = (z_abs ** (_PSI_ORDER - 1)) * ez / fact_n
            val = val_sum + arb(0, rem_val.upper())
            dz = deriv_sum + arb(0, rem_der.upper())
            return DualArb(val, tuple(dz * a for a in self.d))
        if _ball_nonzero(z):
            e = z.exp()
            val = (e - ONE) / z
            dz = (z * e - e + ONE) / (z * z)
            return DualArb(val, tuple(dz * a for a in self.d))
        raise ValueError("DualArb.psi_expm1 cannot enclose an interval crossing 0 with |z| >= 1")


def _phi1(cos_t: DualArb, kappa: DualArb) -> DualArb:
    """Phi_1(t, kappa) = cos(t) * (exp(kappa cos t) - 1) / (kappa cos t)."""
    return cos_t * (kappa * cos_t).psi_expm1()


@dataclass(frozen=True)
class Box5:
    """5D axis-aligned box in (theta_1, theta_2, theta_3, theta_4, kappa)."""

    t1_lo: float
    t1_hi: float
    t2_lo: float
    t2_hi: float
    t3_lo: float
    t3_hi: float
    t4_lo: float
    t4_hi: float
    k_lo: float
    k_hi: float

    def width(self) -> float:
        return max(
            self.t1_hi - self.t1_lo,
            self.t2_hi - self.t2_lo,
            self.t3_hi - self.t3_lo,
            self.t4_hi - self.t4_lo,
            3.5 * (self.k_hi - self.k_lo),
        )

    def split(self) -> tuple[Box5, Box5]:
        """Halve along the widest weighted coordinate."""
        coords = [
            (self.t1_lo, self.t1_hi, 1.0),
            (self.t2_lo, self.t2_hi, 1.0),
            (self.t3_lo, self.t3_hi, 1.0),
            (self.t4_lo, self.t4_hi, 1.0),
            (self.k_lo, self.k_hi, 3.5),
        ]
        idx = max(range(5), key=lambda i: coords[i][2] * (coords[i][1] - coords[i][0]))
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
            self.k_lo,
            self.k_hi,
        ]
        left = list(vals)
        right = list(vals)
        left[2 * idx + 1] = mid
        right[2 * idx] = mid
        return Box5(*left), Box5(*right)


@dataclass(frozen=True)
class PartAOutcome:
    """Result of certifying uniqueness in the regular pentagon neighbourhood B_delta."""

    proved: bool
    delta: Fraction
    kappa_max: Fraction
    subintervals: int
    max_row_norm: float
    seconds: float


@dataclass(frozen=True)
class PartBOutcome:
    """Result of the 5D branch-and-bound certificate on D5 \\ B_delta x [0, kappa_max]."""

    proved: bool
    boxes: int
    outside: int
    in_pentagon: int
    by_f1_direct: int
    by_f1: int
    by_h1: int
    by_f2: int
    by_w2: int
    smallest_width: float
    stuck: Box5 | None
    seconds: float


@dataclass(frozen=True)
class CertificateOutcome:
    """Combined outcome of Part A and Part B."""

    part_a: PartAOutcome
    part_b: PartBOutcome


def is_outside_d5(box: Box5) -> bool:
    """Check whether box is strictly outside the symmetry-reduced simplex D5."""
    pi = arb.pi()
    t1_lo, t1_hi = arb(box.t1_lo), arb(box.t1_hi)
    t2_lo, t2_hi = arb(box.t2_lo), arb(box.t2_hi)
    t3_lo, t3_hi = arb(box.t3_lo), arb(box.t3_hi)
    t4_lo, t4_hi = arb(box.t4_lo), arb(box.t4_hi)
    if t1_lo > 2 * pi / 5:
        return True
    if t2_hi < 2 * t1_lo:
        return True
    if t3_hi - t2_lo < t1_lo:
        return True
    if t4_hi - t3_lo < t1_lo:
        return True
    if 2 * pi - t4_lo < t1_lo:
        return True
    if t2_lo + t4_lo - t1_hi > 2 * pi:
        return True
    return False


def is_inside_pentagon_ball(box: Box5, delta: arb) -> bool:
    """Check whether all of (theta_1, ..., theta_4) lie inside B_delta(theta^*)."""
    if delta <= 0:
        return False
    pi = arb.pi()
    bounds = [
        (arb(box.t1_lo), arb(box.t1_hi), 2 * pi / 5),
        (arb(box.t2_lo), arb(box.t2_hi), 4 * pi / 5),
        (arb(box.t3_lo), arb(box.t3_hi), 6 * pi / 5),
        (arb(box.t4_lo), arb(box.t4_hi), 8 * pi / 5),
    ]
    return all(abs(lo - center) <= delta and abs(hi - center) <= delta for lo, hi, center in bounds)


def _eval_pentagon_system(th: list[DualArb], kappa: DualArb) -> list[DualArb]:
    """Evaluate E = (E_1, E_2, E_3, E_4) at (th, kappa) using 4-var DualArb."""
    pi = arb.pi()
    n_vars = len(th[0].d)
    cos_th = [t.cos() for t in th]
    sin_th = [t.sin() for t in th]
    f1: list[DualArb] = [DualArb.const(ZERO, n_vars)] * 5
    r_vec: list[DualArb] = [DualArb.const(ZERO, n_vars)] * 5
    for a in range(5):
        fa = DualArb.const(ZERO, n_vars)
        ra = DualArb.const(ZERO, n_vars)
        for b in range(5):
            if a == b:
                continue
            diff = th[a] - th[b]
            cd = diff.cos()
            sd = diff.sin()
            fa = fa + sd * (kappa * cd).exp()
            ra = ra + sd * _phi1(cd, kappa)
        f1[a] = fa
        r_vec[a] = ra

    u1 = [(2 * pi * a / 5).cos() for a in range(5)]
    u2 = [(2 * pi * a / 5).sin() for a in range(5)]
    u3 = [(4 * pi * a / 5).cos() for a in range(5)]
    u4 = [(4 * pi * a / 5).sin() for a in range(5)]

    e1 = DualArb.const(ZERO, n_vars)
    e2 = DualArb.const(ZERO, n_vars)
    for a in range(5):
        e1 = e1 + u1[a] * f1[a]
        e2 = e2 + u2[a] * f1[a]

    cc = DualArb.const(ZERO, n_vars)
    ss = DualArb.const(ZERO, n_vars)
    cs = DualArb.const(ZERO, n_vars)
    for a in range(5):
        cc = cc + cos_th[a] * cos_th[a]
        ss = ss + sin_th[a] * sin_th[a]
        cs = cs + cos_th[a] * sin_th[a]
    gram = cc * ss - cs * cs

    out = [e1, e2]
    for u in (u3, u4):
        uc = DualArb.const(ZERO, n_vars)
        us = DualArb.const(ZERO, n_vars)
        for a in range(5):
            uc = uc + u[a] * cos_th[a]
            us = us + u[a] * sin_th[a]
        alpha = ss * uc - cs * us
        beta = cc * us - cs * uc
        val = DualArb.const(ZERO, n_vars)
        for a in range(5):
            w_a = gram * u[a] - alpha * cos_th[a] - beta * sin_th[a]
            val = val + w_a * r_vec[a]
        out.append(val)
    return out


def certify_pentagon_neighbourhood(
    delta: Fraction = DEFAULT_DELTA,
    kappa_max: Fraction = DEFAULT_KAPPA_MAX,
    max_subintervals: int = 4096,
) -> PartAOutcome:
    """Certify by interval MVT that theta^* is the unique zero of E(., kappa) in B_delta."""
    use_working_precision()
    start = time.perf_counter()
    if delta <= 0 or kappa_max <= 0:
        return PartAOutcome(False, delta, kappa_max, 0, math.inf, time.perf_counter() - start)

    pi = arb.pi()
    delta_arb = to_arb(delta)
    th_box = [DualArb.const(ZERO, 4)] + [
        DualArb.var(2 * pi * i / 5 + arb(0, delta_arb.upper()), i - 1, 4) for i in range(1, 5)
    ]
    k_top = float(kappa_max)
    while not arb(k_top) >= to_arb(kappa_max):
        k_top = math.nextafter(k_top, math.inf)

    stack: list[tuple[float, float]] = [(0.0, k_top)]
    subintervals = 0
    worst_norm = 0.0
    while stack:
        k_lo, k_hi = stack.pop()
        subintervals += 1
        k_iv, k_mid, _ = _interval_from_floats(k_lo, k_hi)
        jac_iv = _eval_pentagon_system(th_box, DualArb.const(k_iv, 4))

        # Midpoint Jacobian preconditioner at (theta^*, k_mid). Any real matrix A is sound.
        th_mid = [DualArb.const(ZERO, 4)] + [
            DualArb.var(2 * pi * i / 5, i - 1, 4) for i in range(1, 5)
        ]
        jac_mid_arb = _eval_pentagon_system(th_mid, DualArb.const(k_mid, 4))
        j_mid = np.array(
            [[float(jac_mid_arb[r].d[c].mid()) for c in range(4)] for r in range(4)],
            dtype=np.float64,
        )
        try:
            a_np = np.linalg.inv(j_mid)
        except np.linalg.LinAlgError:
            return PartAOutcome(
                False, delta, kappa_max, subintervals, math.inf, time.perf_counter() - start
            )

        row_norms: list[arb] = []
        for r in range(4):
            row_sum = ZERO
            for c in range(4):
                prod = ZERO
                for ell in range(4):
                    prod = prod + arb(float(a_np[r, ell])) * jac_iv[ell].d[c]
                entry = (ONE - prod) if r == c else (-prod)
                row_sum = row_sum + abs(entry)
            row_norms.append(row_sum)

        if all(bool(rn < ONE) for rn in row_norms):
            worst_norm = max(worst_norm, max(float(rn.upper()) for rn in row_norms))
            continue

        if subintervals >= max_subintervals or k_hi - k_lo < MIN_WIDTH:
            return PartAOutcome(
                False, delta, kappa_max, subintervals, math.inf, time.perf_counter() - start
            )
        mid = 0.5 * (k_lo + k_hi)
        stack.append((k_lo, mid))
        stack.append((mid, k_hi))

    return PartAOutcome(
        True, delta, kappa_max, subintervals, worst_norm, time.perf_counter() - start
    )


def _centered_nonzero(mid_val: arb, grad: tuple[arb, ...], rads: tuple[arb, ...]) -> bool:
    """Return True if 0 is strictly outside the centered-form enclosure on the box."""
    radius = ZERO
    for g, r in zip(grad, rads, strict=True):
        radius = radius + abs(g) * r
    encl = mid_val + arb(0, radius.upper())
    return _ball_nonzero(encl)


def _centered_positive(mid_val: arb, grad: tuple[arb, ...], rads: tuple[arb, ...]) -> bool:
    """Return True if the centered-form enclosure is strictly > 0 on the box."""
    radius = ZERO
    for g, r in zip(grad, rads, strict=True):
        radius = radius + abs(g) * r
    return _ball_above_zero(mid_val - radius)


def _centered_negative(mid_val: arb, grad: tuple[arb, ...], rads: tuple[arb, ...]) -> bool:
    """Return True if the centered-form enclosure is strictly < 0 on the box."""
    radius = ZERO
    for g, r in zip(grad, rads, strict=True):
        radius = radius + abs(g) * r
    return _ball_above_zero(-(mid_val + radius))


def make_dual_inputs(
    box: Box5,
) -> tuple[list[DualArb], DualArb, list[DualArb], DualArb, tuple[arb, ...]]:
    """Build 5-var DualArb point inputs (midpoint) and interval inputs (box), plus radii."""
    bounds = [
        _interval_from_floats(box.t1_lo, box.t1_hi),
        _interval_from_floats(box.t2_lo, box.t2_hi),
        _interval_from_floats(box.t3_lo, box.t3_hi),
        _interval_from_floats(box.t4_lo, box.t4_hi),
        _interval_from_floats(box.k_lo, box.k_hi),
    ]
    rads = tuple(r for _, _, r in bounds)
    th_mid = [DualArb.const(ZERO, 5)] + [DualArb.var(bounds[i][1], i, 5) for i in range(4)]
    k_mid = DualArb.var(bounds[4][1], 4, 5)
    th_iv = [DualArb.const(ZERO, 5)] + [DualArb.var(bounds[i][0], i, 5) for i in range(4)]
    k_iv = DualArb.var(bounds[4][0], 4, 5)
    return th_mid, k_mid, th_iv, k_iv, rads


def _f1_direct_nonzero(box: Box5) -> bool:
    """Fast check without DualArb: return True if some F_{1,a} avoids 0 by naive intervals."""
    th = [ZERO] + [
        _interval_from_floats(lo, hi)[0]
        for lo, hi in [
            (box.t1_lo, box.t1_hi),
            (box.t2_lo, box.t2_hi),
            (box.t3_lo, box.t3_hi),
            (box.t4_lo, box.t4_hi),
        ]
    ]
    k_iv = _interval_from_floats(box.k_lo, box.k_hi)[0]
    for a in range(5):
        fa = ZERO
        for b in range(5):
            if a == b:
                continue
            d = th[a] - th[b]
            fa = fa + d.sin() * (k_iv * d.cos()).exp()
        if _ball_nonzero(fa):
            return True
    return False


def eval_f1(th: list[DualArb], kappa: DualArb) -> list[DualArb]:
    n_vars = len(th[0].d)
    f1: list[DualArb] = []
    for a in range(5):
        fa = DualArb.const(ZERO, n_vars)
        for b in range(5):
            if a == b:
                continue
            diff = th[a] - th[b]
            fa = fa + diff.sin() * (kappa * diff.cos()).exp()
        f1.append(fa)
    return f1


def eval_h1(th: list[DualArb], kappa: DualArb) -> list[DualArb]:
    """Return -H_{ab} (scaled by n^2 / (2 kappa)) for all 10 pairs a < b."""
    n_vars = len(th[0].d)
    k2_mat: list[list[DualArb]] = [[DualArb.const(ZERO, n_vars)] * 5 for _ in range(5)]
    upp: list[DualArb] = []
    for a in range(5):
        ua = DualArb.const(ZERO, n_vars)
        for b in range(5):
            if a == b:
                k2_ab = -kappa.exp()
            else:
                diff = th[a] - th[b]
                cd = diff.cos()
                sd = diff.sin()
                k2_ab = (kappa * sd * sd - cd) * (kappa * cd).exp()
            k2_mat[a][b] = k2_ab
            ua = ua + k2_ab
        upp.append(ua)
    neg_h: list[DualArb] = []
    for a in range(5):
        for b in range(a + 1, 5):
            neg_h.append(-(upp[a] + upp[b] - TWO * k2_mat[a][a] + TWO * k2_mat[a][b]))
    return neg_h


_TRIPLES = (
    (0, 1, 2),
    (0, 1, 3),
    (0, 1, 4),
    (0, 2, 3),
    (0, 2, 4),
    (0, 3, 4),
    (1, 2, 3),
    (1, 2, 4),
    (1, 3, 4),
    (2, 3, 4),
)

_PAIRS = [(a, c) for a in range(5) for c in range(a + 1, 5)]


def eval_stage_w2(
    th: list[DualArb], kappa: DualArb
) -> tuple[list[DualArb], list[DualArb], list[DualArb], list[DualArb], list[DualArb]]:
    """Evaluate R, F2 (over triples), W2 and det (over pairs) for DualArb inputs."""
    n_vars = len(th[0].d)
    cos_th = [t.cos() for t in th]
    sin_th = [t.sin() for t in th]
    r_vec: list[DualArb] = []
    for a in range(5):
        ra = DualArb.const(ZERO, n_vars)
        for b in range(5):
            if a == b:
                continue
            diff = th[a] - th[b]
            ra = ra + diff.sin() * _phi1(diff.cos(), kappa)
        r_vec.append(ra)

    f2_list: list[DualArb] = []
    for i, j, ell in _TRIPLES:
        val = (
            (th[j] - th[ell]).sin() * r_vec[i]
            + (th[ell] - th[i]).sin() * r_vec[j]
            + (th[i] - th[j]).sin() * r_vec[ell]
        )
        f2_list.append(val)

    sigma = th[1]
    half_sigma = sigma * 0.5
    sinc_sigma = sigma.sinc()
    sinc_half = half_sigma.sinc()
    c_mid = half_sigma.cos() * sinc_half
    s_mid = half_sigma.sin() * sinc_half

    s_tail = TWO * sinc_sigma * _phi1(sigma.cos(), kappa)
    for j in range(2, 5):
        tj = th[j]
        mid_ang = tj - half_sigma
        sin_m = mid_ang.sin()
        cos_m = mid_ang.cos()
        t_minus = tj - sigma
        phi_tj = _phi1(tj.cos(), kappa)
        d_cos = -(sigma * sin_m * sinc_half)
        d_j = (
            cos_m * sinc_half * phi_tj
            - t_minus.sin()
            * (kappa * t_minus.cos()).exp()
            * sin_m
            * sinc_half
            * (kappa * d_cos).psi_expm1()
        )
        s_tail = s_tail + d_j

    w2_list: list[DualArb] = []
    det_list: list[DualArb] = []
    for a, c in _PAIRS:
        det = (th[c] - th[a]).sin()
        re_num = cos_th[c] * r_vec[a] - cos_th[a] * r_vec[c]
        im_num = sin_th[c] * r_vec[a] - sin_th[a] * r_vec[c]
        w2 = c_mid * re_num + s_mid * im_num + det * s_tail
        w2_list.append(w2)
        det_list.append(det)

    return r_vec, f2_list, [s_tail], w2_list, det_list


def certify_complement(
    delta: Fraction = DEFAULT_DELTA,
    kappa_max: Fraction = DEFAULT_KAPPA_MAX,
    use_hessian: bool = True,
    max_boxes: int = MAX_BOXES,
) -> PartBOutcome:
    """Certify that D5 \\ B_delta x [0, kappa_max] has no second-order critical point."""
    use_working_precision()
    start = time.perf_counter()
    if kappa_max <= 0:
        return PartBOutcome(
            False, 0, 0, 0, 0, 0, 0, 0, 0, math.inf, None, time.perf_counter() - start
        )

    delta_arb = to_arb(delta)
    k_top = float(kappa_max)
    while not arb(k_top) >= to_arb(kappa_max):
        k_top = math.nextafter(k_top, math.inf)

    # Outer bounding box covering D5: g0 <= 2pi/5, and g4 >= g1 >= g0 implies 2*g1 <= 2pi,
    # so g1 <= pi and theta_2 = g0 + g1 <= pi + 2pi/5 < 4.41; theta_3, theta_4 <= 2pi < 6.29.
    root_box = Box5(0.0, 1.26, 0.0, 4.41, 0.0, 6.29, 0.0, 6.29, 0.0, k_top)
    pi = arb.pi()
    assert arb(1.26) > 2 * pi / 5
    assert arb(4.41) > pi + 2 * pi / 5
    assert arb(6.29) > 2 * pi

    queue: list[tuple[float, int, Box5]] = [(-root_box.width(), 0, root_box)]
    boxes = outside = in_pentagon = by_f1_direct = by_f1 = by_h1 = by_f2 = by_w2 = 0
    smallest = math.inf

    while queue:
        _, _, box = heapq.heappop(queue)
        boxes += 1
        if is_outside_d5(box):
            outside += 1
            continue
        if is_inside_pentagon_ball(box, delta_arb):
            in_pentagon += 1
            continue
        if _f1_direct_nonzero(box):
            by_f1_direct += 1
            continue

        th_mid, k_mid, th_iv, k_iv, rads = make_dual_inputs(box)

        # Stage F1 (centered form)
        f1_m = eval_f1(th_mid, k_mid)
        f1_iv = eval_f1(th_iv, k_iv)
        if any(_centered_nonzero(m.val, iv.d, rads) for m, iv in zip(f1_m, f1_iv, strict=True)):
            by_f1 += 1
            continue

        # Stage H1 (pair-split negative Hessian direction)
        if use_hessian:
            h1_m = eval_h1(th_mid, k_mid)
            h1_iv = eval_h1(th_iv, k_iv)
            if any(
                _centered_positive(m.val, iv.d, rads) for m, iv in zip(h1_m, h1_iv, strict=True)
            ):
                by_h1 += 1
                continue

        # Stages F2 and W2
        _, f2_m, _, w2_m, det_m = eval_stage_w2(th_mid, k_mid)
        _, f2_iv, _, w2_iv, det_iv = eval_stage_w2(th_iv, k_iv)
        if any(_centered_nonzero(m.val, iv.d, rads) for m, iv in zip(f2_m, f2_iv, strict=True)):
            by_f2 += 1
            continue

        if use_hessian:
            w2_pruned = False
            for wm, wiv, dm, div in zip(w2_m, w2_iv, det_m, det_iv, strict=True):
                if _centered_positive(dm.val, div.d, rads) and _centered_positive(
                    wm.val, wiv.d, rads
                ):
                    w2_pruned = True
                    break
                if _centered_negative(dm.val, div.d, rads) and _centered_negative(
                    wm.val, wiv.d, rads
                ):
                    w2_pruned = True
                    break
            if w2_pruned:
                by_w2 += 1
                continue

        smallest = min(smallest, box.width())
        if box.width() < MIN_WIDTH or boxes >= max_boxes:
            return PartBOutcome(
                False,
                boxes,
                outside,
                in_pentagon,
                by_f1_direct,
                by_f1,
                by_h1,
                by_f2,
                by_w2,
                smallest,
                box,
                time.perf_counter() - start,
            )
        for idx, child in enumerate(box.split()):
            heapq.heappush(queue, (-child.width(), 2 * boxes + idx, child))

    return PartBOutcome(
        True,
        boxes,
        outside,
        in_pentagon,
        by_f1_direct,
        by_f1,
        by_h1,
        by_f2,
        by_w2,
        smallest,
        None,
        time.perf_counter() - start,
    )


def certify_n5_small_kappa(
    delta: Fraction = DEFAULT_DELTA,
    kappa_max: Fraction = DEFAULT_KAPPA_MAX,
    max_boxes: int = MAX_BOXES,
) -> CertificateOutcome:
    """Run both Part A (pentagon uniqueness) and Part B (complement branch-and-bound)."""
    part_a = certify_pentagon_neighbourhood(delta=delta, kappa_max=kappa_max)
    part_b = certify_complement(delta=delta, kappa_max=kappa_max, max_boxes=max_boxes)
    return CertificateOutcome(part_a=part_a, part_b=part_b)


def main() -> None:
    parser = argparse.ArgumentParser(description="Certify P2 for n = 5 and 0 < kappa <= 0.345.")
    parser.add_argument("--delta", type=Fraction, default=DEFAULT_DELTA)
    parser.add_argument("--kappa-max", type=Fraction, default=DEFAULT_KAPPA_MAX)
    parser.add_argument("--max-boxes", type=int, default=MAX_BOXES)
    args = parser.parse_args()

    res = certify_n5_small_kappa(
        delta=args.delta, kappa_max=args.kappa_max, max_boxes=args.max_boxes
    )
    pa = res.part_a
    pb = res.part_b
    print(
        f"Part A (B_{pa.delta} x [0, {float(pa.kappa_max):g}]): "
        f"{'PROVED' if pa.proved else 'FAILED'} in {pa.subintervals} subintervals "
        f"(max row norm {pa.max_row_norm:.6f} < 1, {pa.seconds:.2f} s)"
    )
    print(
        f"Part B (D5 \\ B_{pa.delta} x [0, {float(pa.kappa_max):g}]): "
        f"{'PROVED' if pb.proved else 'FAILED'} in {pb.boxes} boxes "
        f"(outside={pb.outside}, pent={pb.in_pentagon}, f1_dir={pb.by_f1_direct}, "
        f"f1={pb.by_f1}, h1={pb.by_h1}, f2={pb.by_f2}, w2={pb.by_w2}; "
        f"smallest={pb.smallest_width:.2e}, {pb.seconds:.2f} s)"
    )
    if not (pa.proved and pb.proved):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
