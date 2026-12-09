"""Verification of the General-n Clump-Marching Theorem and 80-digit gap search.

Bead: minilab-6b6d72 (child of minilab-55285a).

Part 1 verifies in 300-bit Arb ball arithmetic (~90 decimal digits):
- Every analytic constant needed for the all-n >= 3 Clump-Marching Theorem.
- All four Clump-Marching inequalities at kappa = kappa_high(n) for n = 3..60.

Part 2 runs a 300-bit Arb (~90-digit) critical-point and reduced-minimiser search
across the unsearched small-kappa, large-n gap of doc-ge6:
n in {17, 20, 25, 30} and kappa in {0.05, 0.2, 0.5, 1.0}, testing Property P2,
Conjecture C (min_{m_j >= 2} U''(phi_j) < 0), and sum_j m_j(m_j - 1) U''(phi_j) < 0.

Run:

    uv run python scripts/prove_or_kill/von_mises_general_n_checks.py
"""

from __future__ import annotations

import argparse
import math
import random
from dataclasses import dataclass

import numpy as np
from flint import arb, arb_mat, ctx
from numpy.typing import NDArray

PRECISION_BITS = 300


def use_precision() -> None:
    """Set the Arb working precision to at least PRECISION_BITS."""
    ctx.prec = max(ctx.prec, PRECISION_BITS)


def kappa_high(n: int) -> arb:
    """Closed-form Clump-Marching threshold kappa_high(n) for n >= 3 (doc-j7t)."""
    if n < 3:
        raise ValueError(f"Expected n >= 3, got {n}")
    use_precision()
    n_arb = arb(n)
    half_n = n_arb / 2
    return (n_arb * n_arb / 6) * (arb(2).log() + 2 * (n - 1) * half_n.log()) + n_arb * n_arb


def kappa_high_sharp(n: int) -> arb:
    """Sharpened bidirectional Clump-Marching threshold for n >= 3.

    Uses |C_{j+1}| cancellation (factor n - 1 instead of n^2/4), bidirectional
    marching from a maximal gap (at most floor(n/2) steps instead of n - 1),
    and span-shift factor 3/2 (instead of 2):
        kappa_high_sharp(n) = (n^2 / 11) * (ln 2 + floor(n/2) * ln(3(n - 1)/2)) + (3/4) * n^2.
    """
    if n < 3:
        raise ValueError(f"Expected n >= 3, got {n}")
    use_precision()
    n_arb = arb(n)
    half_steps = n // 2
    step_factor = (arb(3) / 2) * (n - 1)
    return (n_arb * n_arb / 11) * (
        arb(2).log() + half_steps * step_factor.log()
    ) + (arb(3) / 4) * n_arb * n_arb


def _psi_scaled(t: arb, kappa: arb) -> arb:
    """Scaled force sin(t) * exp(-kappa * (1 - cos(t))) = psi(t) / (kappa * exp(kappa))."""
    return t.sin() * (-kappa * (1 - t.cos())).exp()


def _t0_arb(kappa: arb) -> arb:
    """Inflection point t_0(kappa) in (0, pi/2) where k''(t_0) = 0."""
    cos_t0 = (2 * kappa) / (1 + (1 + 4 * kappa * kappa).sqrt())
    return cos_t0.acos()


def _find_epsilon_upper(kappa: arb, t0: arb, target_val: arb) -> arb:
    """Find a scalar Arb upper bound eps_hi in (0, t0) with _psi_scaled(eps_hi, kappa) > target."""
    lo = arb(0)
    hi = t0.mid()
    for _ in range(130):
        mid = ((lo + hi) / 2).mid()
        val = _psi_scaled(mid, kappa)
        if bool(val < target_val):
            lo = mid
        else:
            hi = mid
        if float(hi - lo) < float(t0) * (2.0**-110):
            break
    # Ensure strict Arb certification at hi (nudge upward slightly if needed, staying < t0).
    candidate = hi
    if not bool(_psi_scaled(candidate, kappa) > target_val):
        candidate = ((hi + t0) / 2).mid()
    return candidate


@dataclass(frozen=True)
class ClumpMarchingRow:
    """Certified 300-bit Arb outcomes for one (n, kappa)."""

    n: int
    kappa_float: float
    t0_lt_pi_over_n: bool
    march_ratio_lt_one: bool
    march_ratio_float: float
    shifted_march_ratio_float: float
    clump_diam_lt_t0: bool
    clump_diam_ratio_float: float
    clump_force_lt_three_quarters: bool
    clump_force_float: float

    @property
    def all_passed(self) -> bool:
        """Return True iff every Clump-Marching inequality holds for this n."""
        return (
            self.t0_lt_pi_over_n
            and self.march_ratio_lt_one
            and self.clump_diam_lt_t0
            and self.clump_force_lt_three_quarters
        )


@dataclass(frozen=True)
class ClumpMarchingReport:
    """Aggregate report over n = 3..n_max."""

    rows: tuple[ClumpMarchingRow, ...]
    analytic_tail_ok: bool

    @property
    def all_passed(self) -> bool:
        """Return True iff n = 3..n_max and analytic tail constants all pass."""
        return self.analytic_tail_ok and all(row.all_passed for row in self.rows)


def check_clump_marching_at(n: int, kappa: arb) -> ClumpMarchingRow:
    """Verify all four Clump-Marching inequalities for given (n, kappa) in 300-bit Arb."""
    use_precision()
    pi = arb.pi()
    pin = pi / n
    two_pin = 2 * pi / n
    t0 = _t0_arb(kappa)
    t0_lt = bool(t0 < pin)

    psi_pin = _psi_scaled(pin, kappa)
    psi_2pin = _psi_scaled(two_pin, kappa)
    base = arb(n * n) / 4
    march_ratio = (base ** (n - 1)) * (psi_2pin / psi_pin)

    eps_hi = _find_epsilon_upper(kappa, t0, psi_pin)
    eps_cert = bool(eps_hi < t0) and bool(_psi_scaled(eps_hi, kappa) > psi_pin)
    diam = (n - 1) * eps_hi
    diam_ok = eps_cert and bool(diam < t0)
    delta_hi = (n - 2) * eps_hi
    shift_factor = (two_pin.sin() / (two_pin + delta_hi).sin()) * (kappa * delta_hi).exp()
    shifted_march_ratio = ((arb(n * n) / 2) ** (n - 1)) * (psi_2pin / psi_pin)
    march_ok = bool(march_ratio < 1) and bool(shift_factor < 2) and bool(shifted_march_ratio < 1)

    max_k2_scaled = (kappa + 1) * (-kappa * (1 - pin.cos())).exp()
    clump_force = (n - 2) * max_k2_scaled
    force_ok = bool(clump_force < arb(3) / 4)

    return ClumpMarchingRow(
        n=n,
        kappa_float=float(kappa),
        t0_lt_pi_over_n=t0_lt,
        march_ratio_lt_one=march_ok,
        march_ratio_float=float(march_ratio),
        shifted_march_ratio_float=float(shifted_march_ratio),
        clump_diam_lt_t0=diam_ok,
        clump_diam_ratio_float=float(diam / t0),
        clump_force_lt_three_quarters=force_ok,
        clump_force_float=float(clump_force),
    )


def verify_analytic_tail_constants() -> bool:
    """Verify the closed-form Arb constants supporting the all-n >= 3 tail argument."""
    use_precision()
    pi = arb.pi()
    e1 = arb(1).exp()

    # Analytic n = 3 bounds for every kappa >= kappa_high(3) (closing doc-j7t Section 6 Gap 1).
    # Put x = kappa / 9 >= x_3 = kappa_high(3) / 9 > 1.385. Since 1 - cos(pi/3) = 1/2 and
    # cos(epsilon) - cos(pi/3) > 1/2 - 1/(2*kappa) >= 4/9 for kappa >= 9, we have
    # epsilon <= (pi/2) * sin(pi/3) * exp(-4*x) < (pi^2 / 6) * exp(-4*x).
    # Every bound below decreases strictly in x >= x_3 > 1/4 (and kappa > 1).
    k3 = kappa_high(3)
    x3 = k3 / 9
    diam_env_n3 = (pi * pi / 3) * (18 * x3).sqrt() * (-4 * x3).exp()
    kappa_delta_n3 = (3 * pi * pi / 2) * x3 * (-4 * x3).exp()
    delta_n3 = (pi * pi / 6) * (-4 * x3).exp()
    # sin(t)/sin(t + delta) increases on (0, pi - delta), so its maximum on [pi/3, 2pi/3] is
    # at t = 2pi/3. 1/cos(delta) is not an upper bound there, since 2pi/3 > pi/2.
    shift_env_n3 = kappa_delta_n3.exp() * (
        (2 * pi / 3).sin() / (2 * pi / 3 + delta_n3).sin()
    )
    march_env_n3 = (arb(81) / 4) * (-k3).exp()
    force_env_n3 = (k3 + 1) * (-k3 / 2).exp()
    n3_ok = (
        bool(x3 > 1)
        and bool(2 * pi / 3 + delta_n3 < pi)
        and bool(diam_env_n3 < 1)
        and bool(kappa_delta_n3 < arb("0.3"))
        and bool(delta_n3 < arb("0.06"))
        and bool(shift_env_n3 < 2)
        and bool(march_env_n3 < 1)
        and bool(force_env_n3 < arb(3) / 4)
    )

    two_pi_neg_cos_diff_n4 = (pi / 4).cos() - (pi / 2).cos()
    cos_gap_n4 = 1 - (pi / 4).cos()
    # Geometry bounds at n = 4 (monotonically stronger for n >= 4):
    # cos(pi/n) - cos(2*pi/n) >= 11/n^2 and 1 - cos(pi/n) >= 4/n^2.
    geom_ok = bool(16 * two_pi_neg_cos_diff_n4 > 11) and bool(16 * cos_gap_n4 > 4)

    # All-n >= 4 shifted-march envelope:
    # 2^(1 - 11/6) * exp(-11) * 2^(-2(n-1)/3) <= 2^(-5/6) * exp(-11) * 2^(-2) < 1.
    march_env_n4 = (arb(2) ** (-arb(5) / 6)) * (-arb(11)).exp() * (arb(2) ** (-2))

    # All-n >= 4 clump-diameter ratio envelope (diam / (2*kappa)^(-1/2) < 1):
    # (pi^2 / 2) * sqrt(2 / e) * 2 * exp(-3) * 2^(-1/2) * 2^(-2) < 1.
    diam_env_n4 = (
        (pi * pi / 2)
        * (2 / e1).sqrt()
        * 2
        * (-arb(3)).exp()
        * (arb(2) ** (-arb(1) / 2))
        * (arb(2) ** (-2))
    )

    # All-n >= 4 span-shift factor envelope (kappa * delta < 0.3, delta <= 0.06):
    # max(sin t / sin(t + delta)) <= 1 / cos(0.06) and exp(0.26) / cos(0.06) < 2.
    shift_delta_max = (pi * pi / 2) * 16 * (2 / e1) * (-arb(3)).exp() * (arb(2) ** (-arb(7) / 2))
    shift_env_n4 = shift_delta_max.exp() / arb("0.06").cos()

    # All-n >= 4 force ratio envelope (n - 2)(kappa + 1) exp(-kappa(1 - cos(pi/n))) < 3/4:
    # For kappa >= kappa_high(4) > 28.9, (kappa + 1)/kappa <= 1.05; n^3/(n/2)^(7(n-1)/6) peaks n=4.
    force_env_n4 = (
        arb("1.05")
        * (2 / e1)
        * 64
        / (arb(2) ** (arb(7) / 2))
        * (-arb("3.5")).exp()
        * (arb(2) ** (-arb(7) / 12))
    )

    # Split-clump uniform lower bound: 2 * sin(pi/3)/(pi/3) * exp(-1/2) > 1 > 3/4.
    sin_pi3 = (pi / 3).sin()
    split_lb = 2 * (sin_pi3 / (pi / 3)) * (-arb(1) / 2).exp()

    return (
        n3_ok
        and geom_ok
        and bool(march_env_n4 < 1)
        and bool(diam_env_n4 < 1)
        and bool(shift_delta_max < arb("0.3"))
        and bool(shift_env_n4 < 2)
        and bool(force_env_n4 < arb(3) / 4)
        and bool(split_lb > 1)
    )


def verify_clump_marching_bounds(n_max: int = 60) -> ClumpMarchingReport:
    """Verify the Clump-Marching bounds for all n = 3..n_max plus analytic constants."""
    rows = tuple(check_clump_marching_at(n, kappa_high(n)) for n in range(3, n_max + 1))
    return ClumpMarchingReport(rows=rows, analytic_tail_ok=verify_analytic_tail_constants())


def check_clump_marching_sharp_at(n: int, kappa: arb) -> ClumpMarchingRow:
    """Verify all four sharpened bidirectional Clump-Marching inequalities in 300-bit Arb."""
    use_precision()
    pi = arb.pi()
    pin = pi / n
    two_pin = 2 * pi / n
    t0 = _t0_arb(kappa)
    t0_lt = bool(t0 < pin)

    psi_pin = _psi_scaled(pin, kappa)
    psi_2pin = _psi_scaled(two_pin, kappa)
    half_steps = n // 2
    base_unshifted = arb(n - 1)
    march_ratio = (base_unshifted**half_steps) * (psi_2pin / psi_pin)

    eps_hi = _find_epsilon_upper(kappa, t0, psi_pin)
    eps_cert = bool(eps_hi < t0) and bool(_psi_scaled(eps_hi, kappa) > psi_pin)
    diam = (n - 1) * eps_hi
    diam_ok = eps_cert and bool(diam < t0)
    delta_hi = (n - 2) * eps_hi
    shift_factor = (two_pin.sin() / (two_pin + delta_hi).sin()) * (kappa * delta_hi).exp()
    shifted_march_ratio = (((arb(3) / 2) * (n - 1)) ** half_steps) * (psi_2pin / psi_pin)
    march_ok = (
        bool(two_pin + delta_hi < pi)
        and bool(march_ratio < 1)
        and bool(shift_factor < arb(3) / 2)
        and bool(shifted_march_ratio < 1)
    )

    max_k2_scaled = (kappa + 1) * (-kappa * (1 - pin.cos())).exp()
    clump_force = (n - 2) * max_k2_scaled
    force_ok = bool(clump_force < arb(3) / 4)

    return ClumpMarchingRow(
        n=n,
        kappa_float=float(kappa),
        t0_lt_pi_over_n=t0_lt,
        march_ratio_lt_one=march_ok,
        march_ratio_float=float(march_ratio),
        shifted_march_ratio_float=float(shifted_march_ratio),
        clump_diam_lt_t0=diam_ok,
        clump_diam_ratio_float=float(diam / t0),
        clump_force_lt_three_quarters=force_ok,
        clump_force_float=float(clump_force),
    )


def verify_analytic_tail_constants_sharp() -> bool:
    """Verify all-n >= 3 analytic tail and kappa-monotonicity bounds for kappa_high_sharp(n)."""
    use_precision()
    pi = arb.pi()
    e1 = arb(1).exp()

    # 1. Geometry bounds for n >= 4:
    # cos(pi/n) - cos(2*pi/n) >= 11/n^2 and 1 - cos(pi/n) >= 4.68/n^2 > 4.5/n^2.
    geom_ok = bool(16 * ((pi / 4).cos() - (pi / 2).cos()) > 11) and bool(
        16 * (1 - (pi / 4).cos()) > arb("4.68")
    )

    # 2. All-n >= 4 shifted march ratio:
    # <= 2 * ((3/2)(n-1))^floor(n/2) * exp(-11*kappa/n^2) <= exp(-33/4) < 1.
    march_env_n4 = (-arb(33) / 4).exp()

    # 3. n = 3 analytic bounds for every kappa >= kappa_high_sharp(3) (decreasing in kappa).
    k3 = kappa_high_sharp(3)
    x3 = k3 / 9
    exp_n3 = (-arb(63) / 16 * x3).exp()
    diam_n3 = (3 * pi * arb(6).sqrt() / 2) * x3.sqrt() * exp_n3
    kdelta_n3 = (9 * pi * arb(3).sqrt() / 4) * x3 * exp_n3
    delta_n3 = (pi * arb(3).sqrt() / 4) * exp_n3
    shift_n3 = ((2 * pi / 3).sin() / (2 * pi / 3 + delta_n3).sin()) * kdelta_n3.exp()
    march_n3 = 3 * (-k3).exp()
    fext_n3 = (k3 + 1) * (-k3 / 2).exp()
    n3_ok = (
        bool(k3 > 8)
        and bool(2 * pi / 3 + delta_n3 < pi)
        and bool(diam_n3 < 1)
        and bool(shift_n3 < arb(3) / 2)
        and bool(march_n3 < 1)
        and bool(fext_n3 < arb(3) / 4)
    )

    # 4. n = 4..17 analytic bounds for every kappa >= kappa_high_sharp(n).
    # For each fixed n, eps <= (pi/(2*sqrt(2))) * exp(1/2) * sin(pi/n) * exp(-kappa * c_n),
    # and every bound decreases strictly for all kappa > 1/c_n (certified via kn * c_n > 1).
    n4_17_ok = True
    for n in range(4, 18):
        kn = kappa_high_sharp(n)
        pin = pi / n
        cn = 1 - pin.cos()
        eps_ub = (pi / (2 * arb(2).sqrt())) * (arb(1) / 2).exp() * pin.sin() * (-kn * cn).exp()
        diam_ub = (n - 1) * eps_ub * (2 * kn).sqrt()
        delta_ub = (n - 2) * eps_ub
        sh_ub = ((2 * pin).sin() / (2 * pin + delta_ub).sin()) * (kn * delta_ub).exp()
        fext_ub = (n - 2) * (kn + 1) * (-kn * cn).exp()
        if not (
            bool(kn * cn > 1)
            and bool(2 * pin + delta_ub < pi)
            and bool(diam_ub < 1)
            and bool(sh_ub < arb(3) / 2)
            and bool(fext_ub < arb(3) / 4)
        ):
            n4_17_ok = False
            break

    # 5. All-n >= 18 analytic tail (floor(n/2) >= 9, (3/2)(n-1) >= n, x >= 3/4 + (9/11) ln n):
    # Every exponent of n is strictly negative (1 - 63/22 < 0, 2 - 63/22 < 0, 3 - 36/11 < 0).
    diam_18 = (
        (pi * pi / 2)
        * (2 / e1).sqrt()
        * (-arb(21) / 8).exp()
        * (arb(18) ** (arb(1) - arb(63) / 22))
    )
    kdelta_18 = (
        (pi * pi / 2) * (2 / e1) * (-arb(21) / 8).exp() * (arb(18) ** (arb(2) - arb(63) / 22))
    )
    delta_18 = (pi * pi / 2) * (-arb(3)).exp() * (arb(18) ** (-arb(36) / 11))
    shift_18 = kdelta_18.exp() / delta_18.cos()
    fext_18 = (
        arb("1.01") * (2 / e1) * (-arb(3)).exp() * (arb(18) ** (arb(3) - arb(36) / 11))
    )
    n18_ok = (
        bool(kappa_high_sharp(18) > 100)
        and bool(diam_18 < 1)
        and bool(delta_18 < arb("0.01"))
        and bool(shift_18 < arb(3) / 2)
        and bool(fext_18 < arb(3) / 4)
    )

    sin_pi3 = (pi / 3).sin()
    split_lb = 2 * (sin_pi3 / (pi / 3)) * (-arb(1) / 2).exp()

    return (
        geom_ok
        and bool(march_env_n4 < 1)
        and n3_ok
        and n4_17_ok
        and n18_ok
        and bool(split_lb > 1)
    )


def verify_clump_marching_sharp_bounds(n_max: int = 60) -> ClumpMarchingReport:
    """Verify the sharpened Clump-Marching bounds for all n = 3..n_max plus all-n analytic tail."""
    rows = tuple(
        check_clump_marching_sharp_at(n, kappa_high_sharp(n)) for n in range(3, n_max + 1)
    )
    return ClumpMarchingReport(
        rows=rows, analytic_tail_ok=verify_analytic_tail_constants_sharp()
    )


def _wrap_2pi(val: arb) -> arb:
    """Wrap an Arb angle into [0, 2*pi) by subtracting floor(mid / 2pi) * 2pi."""
    two_pi = 2 * arb.pi()
    k = int(math.floor(float(val / two_pi)))
    wrapped = val - k * two_pi
    while bool(wrapped < 0):
        wrapped += two_pi
    while bool(wrapped >= two_pi):
        wrapped -= two_pi
    return wrapped


def _reduced_grad_and_jac_arb(
    kappa: arb, multiplicities: list[int], all_sites: list[arb]
) -> tuple[list[arb], arb_mat]:
    """Return full gradient residuals g_0..g_{K-1} and reduced Jacobian J for sites 1..K-1."""
    k_count = len(multiplicities)
    grad: list[arb] = [arb(0) for _ in range(k_count)]
    jac_rows: list[list[arb]] = [[arb(0) for _ in range(k_count - 1)] for _ in range(k_count - 1)]

    for a in range(k_count):
        for b in range(a + 1, k_count):
            d = all_sites[a] - all_sites[b]
            sd = d.sin()
            cd = d.cos()
            exp_cd = (kappa * cd).exp()
            k1 = -kappa * sd * exp_cd
            k2 = kappa * (kappa * sd * sd - cd) * exp_cd
            ma = multiplicities[a]
            mb = multiplicities[b]
            grad[a] += mb * k1
            grad[b] -= ma * k1
            if a >= 1:
                jac_rows[a - 1][a - 1] += mb * k2
                jac_rows[b - 1][b - 1] += ma * k2
                jac_rows[a - 1][b - 1] = -mb * k2
                jac_rows[b - 1][a - 1] = -ma * k2
            else:
                jac_rows[b - 1][b - 1] += ma * k2

    return grad, arb_mat(jac_rows)


def _reduced_hessian_arb(
    kappa: arb, multiplicities: list[int], all_sites: list[arb]
) -> list[list[arb]]:
    """Return symmetric (K-1)x(K-1) reduced Hessian H_tilde_{a,b} = m_a * J_{a,b} (a,b >= 1)."""
    _, jac = _reduced_grad_and_jac_arb(kappa, multiplicities, all_sites)
    k_sub = len(multiplicities) - 1
    return [[multiplicities[a + 1] * jac[a, b] for b in range(k_sub)] for a in range(k_sub)]


def _ldlt_sign_arb(mat: list[list[arb]]) -> int:
    """Certify PD (1) or indefiniteness (-1) via exact-interval LDL^T; 0 if undetermined."""
    m = len(mat)
    if m == 0:
        return 1
    work_l: list[list[arb]] = [[arb(0) for _ in range(m)] for _ in range(m)]
    diag_d: list[arb] = [arb(0) for _ in range(m)]
    for j in range(m):
        val = mat[j][j]
        for k in range(j):
            val -= work_l[j][k] * work_l[j][k] * diag_d[k]
        diag_d[j] = val
        if bool(val < 0):
            return -1
        if not bool(val > 0):
            return 0
        work_l[j][j] = arb(1)
        for i in range(j + 1, m):
            s = mat[i][j]
            for k in range(j):
                s -= work_l[i][k] * work_l[j][k] * diag_d[k]
            work_l[i][j] = s / val
    return 1


def _rayleigh_negative_arb(mat: list[list[arb]]) -> bool:
    """Use float64 eigh on midpoints to propose v, then certify v^T mat v < 0 in Arb."""
    m = len(mat)
    if m == 0:
        return False
    mid_np: NDArray[np.float64] = np.array(
        [[float(mat[i][j]) for j in range(m)] for i in range(m)], dtype=np.float64
    )
    vals, vecs = np.linalg.eigh(0.5 * (mid_np + mid_np.T))
    idx = int(np.argmin(vals))
    if float(vals[idx]) >= 0.0:
        return False
    v_arb = [arb(float(vecs[i, idx])) for i in range(m)]
    quad = arb(0)
    for i in range(m):
        row_dot = arb(0)
        for j in range(m):
            row_dot += mat[i][j] * v_arb[j]
        quad += v_arb[i] * row_dot
    return bool(quad < 0)


def _is_equispaced_arb(n: int, multiplicities: list[int], all_sites: list[arb]) -> bool:
    """Return True iff K == n and sorted gaps mod 2*pi match 2*pi/n within 1e-40."""
    if len(multiplicities) != n or any(m != 1 for m in multiplicities):
        return False
    two_pi = 2 * arb.pi()
    target = two_pi / n
    wrapped = sorted([_wrap_2pi(phi) for phi in all_sites], key=lambda x: float(x))
    for i in range(n):
        gap = wrapped[i + 1] - wrapped[i] if i + 1 < n else (wrapped[0] + two_pi) - wrapped[-1]
        if float(abs(gap - target)) > 1e-40:
            return False
    return True


def _u_second_derivs_arb(kappa: arb, multiplicities: list[int], all_sites: list[arb]) -> list[arb]:
    """Compute U''(phi_j) = sum_{l=0}^{K-1} m_l k''(phi_j - phi_l) in Arb for each cluster site."""
    k_count = len(multiplicities)
    k0_dd = -kappa * kappa.exp()
    out: list[arb] = []
    for j in range(k_count):
        val = multiplicities[j] * k0_dd
        for l_idx in range(k_count):
            if l_idx == j:
                continue
            d = all_sites[j] - all_sites[l_idx]
            sd = d.sin()
            cd = d.cos()
            k2 = kappa * (kappa * sd * sd - cd) * (kappa * cd).exp()
            val += multiplicities[l_idx] * k2
        out.append(val)
    return out


@dataclass(frozen=True)
class CriticalPointEval:
    """Full 300-bit Arb audit of one (possibly clustered) critical point."""

    n: int
    kappa_float: float
    multiplicities: tuple[int, ...]
    max_abs_grad: float
    is_equispaced: bool
    has_clusters: bool
    min_cluster_u_dd: float | None
    weighted_cluster_u_dd_sum: float | None
    min_reduced_hessian_eig_sign: int
    reduced_hessian_pd: bool
    is_psd_critical: bool


def evaluate_reduced_critical_point(
    n: int,
    kappa: arb,
    multiplicities: list[int],
    nonfirst_sites: list[arb],
) -> CriticalPointEval:
    """Certify criticality, equispacedness, cluster curvatures, and reduced Hessian sign in Arb."""
    use_precision()
    if sum(multiplicities) != n:
        raise ValueError("Multiplicities must sum to n")
    if len(nonfirst_sites) != len(multiplicities) - 1:
        raise ValueError("nonfirst_sites length must be len(multiplicities) - 1")
    all_sites = [arb(0), *nonfirst_sites]
    grad, _ = _reduced_grad_and_jac_arb(kappa, multiplicities, all_sites)
    max_grad = max(float(abs(g)) for g in grad)

    has_clusters = any(m >= 2 for m in multiplicities)
    min_u_dd: float | None = None
    weighted_sum: float | None = None
    cluster_neg_certified = False
    if has_clusters:
        u_dds = _u_second_derivs_arb(kappa, multiplicities, all_sites)
        cluster_u = [u_dds[j] for j, m in enumerate(multiplicities) if m >= 2]
        min_u_dd_arb = min(cluster_u, key=lambda x: float(x))
        w_sum_arb = arb(0)
        for j, m in enumerate(multiplicities):
            if m >= 2:
                w_sum_arb += m * (m - 1) * u_dds[j]
        min_u_dd = float(min_u_dd_arb)
        weighted_sum = float(w_sum_arb)
        cluster_neg_certified = bool(min_u_dd_arb < 0)

    h_red = _reduced_hessian_arb(kappa, multiplicities, all_sites)
    ldlt_sign = _ldlt_sign_arb(h_red)
    if ldlt_sign == -1 or _rayleigh_negative_arb(h_red):
        red_sign = -1
    elif ldlt_sign == 1:
        red_sign = 1
    else:
        red_sign = 0

    is_eq = _is_equispaced_arb(n, multiplicities, all_sites)
    # PSD requires reduced_hessian >= 0 AND no negative cluster curvature U''(phi_j) < 0.
    is_psd = (red_sign >= 0) and (not cluster_neg_certified)
    return CriticalPointEval(
        n=n,
        kappa_float=float(kappa),
        multiplicities=tuple(multiplicities),
        max_abs_grad=max_grad,
        is_equispaced=is_eq,
        has_clusters=has_clusters,
        min_cluster_u_dd=min_u_dd,
        weighted_cluster_u_dd_sum=weighted_sum,
        min_reduced_hessian_eig_sign=red_sign,
        reduced_hessian_pd=(red_sign == 1),
        is_psd_critical=is_psd,
    )


def _float_grad_jac(
    kappa_f: float, mults: NDArray[np.int64], phi_sub: NDArray[np.float64]
) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """Fast vectorized float64 reduced gradient and Jacobian for phi_0 = 0."""
    k_cnt = len(mults)
    phi = np.empty(k_cnt, dtype=np.float64)
    phi[0] = 0.0
    phi[1:] = phi_sub
    diff = phi[:, None] - phi[None, :]
    sd = np.sin(diff)
    cd = np.cos(diff)
    exp_cd = np.exp(kappa_f * cd)
    k1 = -kappa_f * sd * exp_cd
    k2 = kappa_f * (kappa_f * sd * sd - cd) * exp_cd
    np.fill_diagonal(k1, 0.0)
    np.fill_diagonal(k2, 0.0)
    g_full = k1 @ mults
    jac = -(k2[1:, 1:] * mults[None, 1:])
    diag_vals = k2[1:, :] @ mults
    np.fill_diagonal(jac, diag_vals)
    return g_full[1:], jac


def _solve_float_newton(
    kappa_f: float,
    mults_list: list[int],
    init_sub: NDArray[np.float64],
    damped_gd_steps: int = 0,
) -> NDArray[np.float64]:
    """Run optional float64 gradient descent followed by Levenberg-damped Newton."""
    mults = np.array(mults_list, dtype=np.float64)
    m_int = np.array(mults_list, dtype=np.int64)
    phi = init_sub.copy()
    if damped_gd_steps > 0:
        step = min(0.25 / max(kappa_f, 0.05), 1.0)
        total_m = float(np.sum(mults))
        for _ in range(damped_gd_steps):
            g, _ = _float_grad_jac(kappa_f, m_int, phi)
            g0 = -float(np.dot(mults[1:], g)) / float(mults[0])
            phi -= (step / total_m) * (g - g0)
            if float(np.max(np.abs(g))) < 1e-10:
                break
        return phi
    for _ in range(45):
        g, jac = _float_grad_jac(kappa_f, m_int, phi)
        norm_g = float(np.max(np.abs(g)))
        if norm_g < 1e-13:
            break
        try:
            delta = np.linalg.solve(jac, g)
        except np.linalg.LinAlgError:
            reg = jac + 1e-8 * np.eye(len(phi))
            delta = np.linalg.solve(reg, g)
        step_norm = float(np.max(np.abs(delta)))
        if step_norm > 0.4:
            delta *= 0.4 / step_norm
        phi -= delta
    return phi


def _merge_clusters_arb(
    mults: list[int], nonfirst_sites: list[arb], merge_tol: float = 1e-8
) -> tuple[list[int], list[arb]]:
    """Collapse any sites that collided within merge_tol mod 2*pi, keeping phi_0 = 0."""
    two_pi = 2 * arb.pi()
    raw = [(_wrap_2pi(phi), m) for phi, m in zip([arb(0), *nonfirst_sites], mults, strict=True)]
    groups: list[tuple[arb, int]] = []
    for phi, m in raw:
        merged = False
        for idx, (g_phi, g_m) in enumerate(groups):
            d = abs(float(_wrap_2pi(phi - g_phi)))
            d = min(d, float(two_pi) - d)
            if d < merge_tol:
                groups[idx] = (g_phi, g_m + m)
                merged = True
                break
        if not merged:
            groups.append((phi, m))
    new_mults = [g_m for _, g_m in groups]
    shift = groups[0][0]
    new_nonfirst = [_wrap_2pi(g_phi - shift) for g_phi, _ in groups[1:]]
    return new_mults, new_nonfirst


def _polish_arb_newton(
    n: int,
    kappa: arb,
    mults: list[int],
    init_float: NDArray[np.float64],
) -> tuple[list[int], list[arb]] | None:
    """Polish candidate configuration in 300-bit Arb Newton until residual < 1e-70."""
    use_precision()
    cur_mults = list(mults)
    cur_sites = [arb(float(val)) for val in init_float]

    for _round in range(2):
        k_cnt = len(cur_mults)
        if k_cnt <= 1:
            return cur_mults, []
        converged = False
        for _it in range(40):
            all_sites = [arb(0), *cur_sites]
            grad, jac = _reduced_grad_and_jac_arb(kappa, cur_mults, all_sites)
            max_g = max(float(abs(g)) for g in grad)
            if max_g < 1e-70:
                converged = True
                break
            rhs = arb_mat([[g] for g in grad[1:]])
            try:
                delta = jac.solve(rhs)
            except ZeroDivisionError:
                break
            # Re-wrap scalar midpoints or preserve exact Arb trajectories without precision bloat.
            max_step = max(float(abs(delta[i, 0])) for i in range(k_cnt - 1))
            scale = 0.5 / max_step if max_step > 0.5 else 1.0
            cur_sites = [
                _wrap_2pi(cur_sites[i] - scale * delta[i, 0]).mid()
                for i in range(k_cnt - 1)
            ]
        # Check whether any distinct sites collided; if so, re-bin and re-polish once.
        rebinned_m, rebinned_s = _merge_clusters_arb(cur_mults, cur_sites)
        if len(rebinned_m) < len(cur_mults):
            cur_mults = rebinned_m
            cur_sites = rebinned_s
            continue
        if converged:
            return cur_mults, cur_sites
        return None
    return None


@dataclass(frozen=True)
class GapSearchSummary:
    """Summary of the 80-digit small-kappa, large-n search."""

    total_critical_points: int
    equispaced_count: int
    clustered_checked: int
    distinct_saddles_checked: int
    non_equispaced_psd_count: int
    conjecture_c_failures: int
    weighted_sum_failures: int
    worst_gradient_norm: float
    min_abs_cluster_u_dd: float
    max_cluster_u_dd: float
    max_weighted_cluster_sum: float


def run_small_kappa_gap_search(
    n_values: tuple[int, ...] = (17, 20, 25, 30),
    kappa_strings: tuple[str, ...] = ("0.05", "0.2", "0.5", "1.0"),
    random_trials_per_pair: int = 3,
    seed: int = 20261209,
) -> GapSearchSummary:
    """Run an 80-digit (300-bit Arb) search across doc-ge6's unsearched gap."""
    use_precision()
    rng = random.Random(seed)
    total = 0
    equispaced = 0
    clustered = 0
    distinct_saddles = 0
    non_eq_psd = 0
    conj_c_fail = 0
    weighted_fail = 0
    worst_grad = 0.0
    min_abs_u_dd = float("inf")
    max_cluster_u_dd = float("-inf")
    max_weighted_sum = float("-inf")

    for n in n_values:
        # Adversarial near-singleton patterns: (2, 1^(n-2)), (2, 2, 1^(n-4)), (3, 1^(n-3)).
        patterns: list[tuple[list[int], int]] = [
            ([1] * n, 350),  # random gradient descent -> Arb Newton
            ([2, *([1] * (n - 2))], 0),  # near-singleton pair
            ([2, 2, *([1] * (n - 4))], 0),  # two pairs
        ]
        if n >= 5:
            patterns.append(([3, *([1] * (n - 3))], 0))  # triple cluster
        for k_str in kappa_strings:
            kappa = arb(k_str)
            kappa_f = float(kappa)

            for mults, gd_steps in patterns:
                k_cnt = len(mults)
                for trial in range(random_trials_per_pair):
                    # Construct perturbed regular K-gon plus small jitter (avoid symmetry trap).
                    base = np.array(
                        [2.0 * math.pi * j / k_cnt for j in range(1, k_cnt)], dtype=np.float64
                    )
                    if gd_steps > 0:
                        amp = 1e-10 if trial == 0 else 0.12 * trial
                    else:
                        amp = 0.12 * (1 + trial)
                    jitter = np.array([rng.uniform(-amp, amp) for _ in range(k_cnt - 1)])
                    init = base + jitter
                    cand = _solve_float_newton(kappa_f, mults, init, damped_gd_steps=gd_steps)
                    polished = _polish_arb_newton(n, kappa, mults, cand)
                    if polished is None:
                        continue
                    final_mults, final_sites = polished
                    if len(final_mults) <= 1:
                        # Single-cluster collapsed state (all n particles coincident at 0).
                        total += 1
                        clustered += 1
                        u_dd_single = float(-n * kappa * kappa.exp())
                        max_cluster_u_dd = max(max_cluster_u_dd, u_dd_single)
                        min_abs_u_dd = min(min_abs_u_dd, abs(u_dd_single))
                        w_sum_single = float(n * (n - 1) * (-n * kappa * kappa.exp()))
                        max_weighted_sum = max(max_weighted_sum, w_sum_single)
                        continue

                    ev = evaluate_reduced_critical_point(n, kappa, final_mults, final_sites)
                    total += 1
                    worst_grad = max(worst_grad, ev.max_abs_grad)
                    if ev.is_equispaced:
                        equispaced += 1
                    else:
                        if ev.is_psd_critical:
                            non_eq_psd += 1
                        if ev.has_clusters:
                            clustered += 1
                            assert ev.min_cluster_u_dd is not None
                            assert ev.weighted_cluster_u_dd_sum is not None
                            if ev.min_cluster_u_dd >= 0.0:
                                conj_c_fail += 1
                            if ev.weighted_cluster_u_dd_sum >= 0.0:
                                weighted_fail += 1
                            min_abs_u_dd = min(min_abs_u_dd, abs(ev.min_cluster_u_dd))
                            max_cluster_u_dd = max(max_cluster_u_dd, ev.min_cluster_u_dd)
                            max_weighted_sum = max(max_weighted_sum, ev.weighted_cluster_u_dd_sum)
                        else:
                            distinct_saddles += 1

    return GapSearchSummary(
        total_critical_points=total,
        equispaced_count=equispaced,
        clustered_checked=clustered,
        distinct_saddles_checked=distinct_saddles,
        non_equispaced_psd_count=non_eq_psd,
        conjecture_c_failures=conj_c_fail,
        weighted_sum_failures=weighted_fail,
        worst_gradient_norm=worst_grad,
        min_abs_cluster_u_dd=min_abs_u_dd,
        max_cluster_u_dd=max_cluster_u_dd,
        max_weighted_cluster_sum=max_weighted_sum,
    )


def main() -> None:
    """CLI entry point for Part 1 (Clump-Marching) and Part 2 (80-digit gap search)."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n-max", type=int, default=60)
    parser.add_argument("--trials", type=int, default=3)
    args = parser.parse_args()

    cm = verify_clump_marching_bounds(n_max=args.n_max)
    max_march = max(r.march_ratio_float for r in cm.rows)
    max_shifted_march = max(r.shifted_march_ratio_float for r in cm.rows)
    max_diam = max(r.clump_diam_ratio_float for r in cm.rows)
    max_force = max(r.clump_force_float for r in cm.rows)
    print(
        f"Clump-Marching n=3..{args.n_max}: all_passed={cm.all_passed}, "
        f"analytic_tail={cm.analytic_tail_ok}, "
        f"max_march={max_march:.3e}, max_shifted_march={max_shifted_march:.3e}, "
        f"max_diam/t0={max_diam:.4f}, max_force={max_force:.4f}"
    )

    cm_sharp = verify_clump_marching_sharp_bounds(n_max=args.n_max)
    max_s_march = max(r.shifted_march_ratio_float for r in cm_sharp.rows)
    max_s_diam = max(r.clump_diam_ratio_float for r in cm_sharp.rows)
    max_s_force = max(r.clump_force_float for r in cm_sharp.rows)
    print(
        f"Clump-Marching (sharp) n=3..{args.n_max}: all_passed={cm_sharp.all_passed}, "
        f"analytic_tail={cm_sharp.analytic_tail_ok}, "
        f"max_shifted_march={max_s_march:.3e}, max_diam/t0={max_s_diam:.4f}, "
        f"max_force={max_s_force:.4f}"
    )

    gap = run_small_kappa_gap_search(random_trials_per_pair=args.trials)
    print(
        f"80-digit gap search: total={gap.total_critical_points}, "
        f"equispaced={gap.equispaced_count}, clustered={gap.clustered_checked}, "
        f"distinct_saddles={gap.distinct_saddles_checked}, "
        f"non_eq_psd={gap.non_equispaced_psd_count}, "
        f"conj_c_fail={gap.conjecture_c_failures}, "
        f"weighted_sum_fail={gap.weighted_sum_failures}, "
        f"worst_grad={gap.worst_gradient_norm:.2e}, "
        f"max_u_dd={gap.max_cluster_u_dd:.4e}, "
        f"max_w_sum={gap.max_weighted_cluster_sum:.4e}"
    )


if __name__ == "__main__":
    main()
