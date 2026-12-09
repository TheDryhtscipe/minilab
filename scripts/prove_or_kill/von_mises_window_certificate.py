"""Ball-arithmetic certificate for the window inequality (W_n) (bead minilab-6b6d72).

Claim. With k(t) = exp(kappa cos t), psi = -k' and t0 the zero of k'' in (0, pi):

    (W_n)  psi(a) - psi(a + (n-2) sigma/2) < psi(sigma)
           for 0 < sigma < min(t0, 2 pi/n) and 0 <= a <= pi - (n-2) sigma/2.

This script proves (W_5) for every kappa >= 0.345 and (W_6) for every kappa >= 0.67.
These ranges contain kappa >= 1/2 and kappa >= 1, the ranges the bead asks for.
(W_n) fails for kappa < cos(2 pi/n)/sin(2 pi/n)^2, which is 0.3416 for n = 5 and
2/3 for n = 6. It also proves sup k''/|k''(0)| < 1/2 for kappa >= 2/3. The written
proof is in the DOCA doc linked to the bead. Run:

    uv run python scripts/prove_or_kill/von_mises_window_certificate.py

To prove a sharper form, psi(a) - psi(a + (n-2) sigma/2) < theta psi(sigma):

    uv run python scripts/prove_or_kill/von_mises_window_certificate.py \\
        --n 6 --kappa-min 1 --theta 0.955

Scaled variables. Put eta = kappa^(-1/2), a = eta x, sigma = eta y, c = (n-2)/2,
z = eta tau and S(z) = sin(z)/z. For 0 <= eta tau <= pi define

    u(tau, eta) = (tau^2/2) S(z/2)^2          = kappa (1 - cos z)
    p(tau, eta) = tau S(z) exp(-u)            = psi(z) / (sqrt(kappa) e^kappa)
    b(tau, eta) = tau^2 S(z)^2 - cos z        = kappa sin(z)^2 - cos z
    q(tau, eta) = exp(-u) b                   = k''(z) / (kappa e^kappa) = -dp/dtau
    h(tau, eta) = S(z) exp(-u)                = p / tau

All five extend continuously to eta = 0, so kappa -> infinity is the compact end
eta = 0. (W_n) for kappa >= kappa_min follows from G < 0 on the domain

    Dom = {0 < eta <= eta_max, 0 < y, b(y, eta) < 0, eta y < 2 pi/n,
           0 <= x, eta (x + c y) <= pi},
    G(x, y, eta) = p(x, eta) - p(x + c y, eta) - theta p(y, eta),  theta = 1.

Facts used (proved in the doc): S decreases on [0, pi] and S >= 0 there; cos
decreases on [0, pi]; for each eta, b(., eta) is negative before tau0 = t0/eta
and positive after, so p(., eta) rises on [0, tau0] and falls on [tau0, pi/eta].
At eta = 0: b = tau^2 - 1, tau0 = 1, and the interval is [0, infinity).

The proof has three parts, each checked below with Arb balls (python-flint):

1. Top: b(Y_TOP, eta) > 0 for every eta in [0, eta_max], so tau0 < Y_TOP.
2. Tail: for x >= X_TAIL, q <= Q0 on the window, and c Q0 < theta inf h.
3. Boxes: [0, X_TAIL] x [0, Y_TOP] x [0, eta_max] is split until every box is
   outside Dom or has G < 0 by one of two bounds:
     direct:       G <= sup p(X) - inf p(X + c Y) - theta inf p(Y)
     regularised:  G <= y (c sup q over [x_lo, x_hi + c y_hi] - theta inf h(Y))

A bound is accepted only when the ball lies wholly below zero. Box end points
are binary floats, which Arb represents exactly. Where a box crosses the line
eta tau = pi, the enclosures cover only the part with eta tau <= pi.

The bound on k'' uses parts 2 and 3 with q in place of G.

Controls: the same code must return a certified counterexample where (W_n) is
known to fail (n = 7; n = 6 at kappa = 1/2; n = 5 at kappa = 0.3). A float64
self-test compares the enclosures with the unscaled formulas.
"""

from __future__ import annotations

import argparse
import heapq
import math
import random
import time
from dataclasses import dataclass
from fractions import Fraction

from flint import arb, ctx

PRECISION_BITS = 64
X_TAIL = 6.0
Y_TOP = 1.0625
MIN_WIDTH = 2.0**-22
MAX_BOXES = 30_000_000

ZERO = arb(0)
ONE = arb(1)


@dataclass(frozen=True)
class Box:
    x_lo: float
    x_hi: float
    y_lo: float
    y_hi: float
    eta_lo: float
    eta_hi: float

    def split(self) -> tuple[Box, Box]:
        """Halve the widest side. The two halves cover the box."""
        dx, dy, de = self.x_hi - self.x_lo, self.y_hi - self.y_lo, self.eta_hi - self.eta_lo
        if dx >= dy and dx >= de:
            m = (self.x_lo + self.x_hi) / 2
            return (
                Box(self.x_lo, m, self.y_lo, self.y_hi, self.eta_lo, self.eta_hi),
                Box(m, self.x_hi, self.y_lo, self.y_hi, self.eta_lo, self.eta_hi),
            )
        if dy >= de:
            m = (self.y_lo + self.y_hi) / 2
            return (
                Box(self.x_lo, self.x_hi, self.y_lo, m, self.eta_lo, self.eta_hi),
                Box(self.x_lo, self.x_hi, m, self.y_hi, self.eta_lo, self.eta_hi),
            )
        m = (self.eta_lo + self.eta_hi) / 2
        return (
            Box(self.x_lo, self.x_hi, self.y_lo, self.y_hi, self.eta_lo, m),
            Box(self.x_lo, self.x_hi, self.y_lo, self.y_hi, m, self.eta_hi),
        )

    def width(self) -> float:
        return max(self.x_hi - self.x_lo, self.y_hi - self.y_lo, self.eta_hi - self.eta_lo)


@dataclass(frozen=True)
class Witness:
    """A point of the domain of (W_n) where the inequality fails, with a certified margin."""

    kappa: float
    sigma: float
    a: float
    margin: str


@dataclass(frozen=True)
class Outcome:
    n: int
    kappa_min: Fraction
    theta: Fraction
    proved: bool
    boxes: int
    by_direct: int
    by_regularised: int
    outside: int
    smallest_width: float
    witness: Witness | None
    stuck: Box | None
    seconds: float


@dataclass(frozen=True)
class ZRange:
    """Bounds for z = eta tau over the part of a (tau, eta) box with z <= pi."""

    lo: arb
    hi: arb
    clamped: bool


@dataclass(frozen=True)
class Shape:
    """Enclosures of S(z), S(z/2), and cos z over a ZRange. S >= 0 on [0, pi]."""

    s_lo: arb
    s_hi: arb
    half_lo: arb
    half_hi: arb
    cos_lo: arb
    cos_hi: arb


def z_range(t_lo: arb, t_hi: arb, e_lo: arb, e_hi: arb) -> ZRange:
    top = e_hi * t_hi
    pi = arb.pi()
    if top < pi:
        return ZRange(e_lo * t_lo, top, clamped=False)
    return ZRange(e_lo * t_lo, pi, clamped=True)


def shape(zr: ZRange) -> Shape:
    """S and cos decrease on [0, pi], so their ranges come from the end points.

    Needs 0 <= zr.lo <= pi. If eta_lo tau_lo > pi the box has no point with eta tau <= pi,
    and the end-point ranges would be inverted, so that case is refused.
    """
    if zr.lo < 0 or zr.lo > arb.pi():
        raise ValueError("shape needs 0 <= eta_lo tau_lo <= pi")
    return Shape(
        s_lo=ZERO if zr.clamped else zr.hi.sinc(),
        s_hi=zr.lo.sinc(),
        half_lo=(zr.hi / 2).sinc(),
        half_hi=(zr.lo / 2).sinc(),
        cos_lo=-ONE if zr.clamped else zr.hi.cos(),
        cos_hi=zr.lo.cos(),
    )


def p_point(t: arb, e_lo: arb, e_hi: arb) -> tuple[arb, arb]:
    """Lower and upper bounds of p(t, eta) over eta in [e_lo, e_hi] with eta t <= pi."""
    sh = shape(z_range(t, t, e_lo, e_hi))
    half_t2 = t * t / 2
    lower = t * sh.s_lo * (-(half_t2 * sh.half_hi * sh.half_hi)).exp()
    upper = t * sh.s_hi * (-(half_t2 * sh.half_lo * sh.half_lo)).exp()
    return lower, upper


def b_u_range(t_lo: arb, t_hi: arb, e_lo: arb, e_hi: arb) -> tuple[arb, arb, arb, arb]:
    """Bounds (b_lo, b_hi, u_lo, u_hi) over the box, on the part with eta tau <= pi."""
    sh = shape(z_range(t_lo, t_hi, e_lo, e_hi))
    b_lo = t_lo * t_lo * sh.s_lo * sh.s_lo - sh.cos_hi
    b_hi = t_hi * t_hi * sh.s_hi * sh.s_hi - sh.cos_lo
    u_lo = t_lo * t_lo / 2 * sh.half_lo * sh.half_lo
    u_hi = t_hi * t_hi / 2 * sh.half_hi * sh.half_hi
    return b_lo, b_hi, u_lo, u_hi


def q_upper(t_lo: arb, t_hi: arb, e_lo: arb, e_hi: arb) -> arb:
    """Upper bound of q = exp(-u) b over the box. Valid for either sign of b_hi."""
    _, b_hi, u_lo, u_hi = b_u_range(t_lo, t_hi, e_lo, e_hi)
    return ((-u_lo).exp() * b_hi).max((-u_hi).exp() * b_hi)


def h_lower(y_lo: arb, y_hi: arb, e_lo: arb, e_hi: arb) -> arb:
    """Lower bound of h = S(z) exp(-u) over the box. Needs eta y < pi on the box."""
    zr = z_range(y_lo, y_hi, e_lo, e_hi)
    if zr.clamped:
        raise ValueError("h_lower needs eta y < pi")
    sh = shape(zr)
    return sh.s_lo * (-(y_hi * y_hi / 2 * sh.half_hi * sh.half_hi)).exp()


def p_lower(t_lo: arb, t_hi: arb, e_lo: arb, e_hi: arb) -> arb:
    """Lower bound of p over the box. p(., eta) rises then falls, and p >= 0."""
    if z_range(t_lo, t_hi, e_lo, e_hi).clamped:
        return ZERO
    return p_point(t_lo, e_lo, e_hi)[0].min(p_point(t_hi, e_lo, e_hi)[0])


def p_upper(t_lo: arb, t_hi: arb, e_lo: arb, e_hi: arb) -> arb:
    """Upper bound of p over the box, on the part with eta tau <= pi."""
    if not z_range(t_hi, t_hi, e_lo, e_hi).clamped:  # eta t_hi < pi for every eta in the box
        _, b_hi_right, _, _ = b_u_range(t_hi, t_hi, e_lo, e_hi)
        if b_hi_right < 0:  # t_hi < tau0 for every eta: p rises on [t_lo, t_hi]
            return p_point(t_hi, e_lo, e_hi)[1]
    b_lo_left, _, _, _ = b_u_range(t_lo, t_lo, e_lo, e_hi)
    if b_lo_left > 0:  # t_lo > tau0 for every eta: p falls from t_lo on
        return p_point(t_lo, e_lo, e_hi)[1]
    sh = shape(z_range(t_lo, t_hi, e_lo, e_hi))
    return t_hi * sh.s_hi * (-(t_lo * t_lo / 2 * sh.half_lo * sh.half_lo)).exp()


def use_working_precision() -> None:
    """Raise the Arb precision to PRECISION_BITS if it is lower. Any precision is sound."""
    ctx.prec = max(ctx.prec, PRECISION_BITS)


def to_arb(value: Fraction) -> arb:
    return arb(value.numerator) / arb(value.denominator)


def eta_max_for(kappa_min: Fraction) -> float:
    """A float eta with eta^2 kappa_min >= 1, so [0, eta] holds every kappa^(-1/2) needed."""
    eta = math.sqrt(1 / kappa_min)
    while not arb(eta) * arb(eta) * to_arb(kappa_min) >= 1:
        eta = math.nextafter(eta, math.inf)
    return eta


def top_holds(e_lo: float, e_hi: float) -> bool:
    """b(Y_TOP, eta) > 0 for every eta in [e_lo, e_hi], so tau0(eta) < Y_TOP there.

    The step from b > 0 to tau0 < Y_TOP is F2 at tau = Y_TOP, which needs eta Y_TOP <= pi.
    Returns False when that is not certain.
    """
    y = arb(Y_TOP)
    if not arb(e_hi) * y < arb.pi():
        return False
    b_lo, _, _, _ = b_u_range(y, y, arb(e_lo), arb(e_hi))
    if b_lo > 0:
        return True
    if e_hi - e_lo < MIN_WIDTH:
        return False
    mid = (e_lo + e_hi) / 2
    return top_holds(e_lo, mid) and top_holds(mid, e_hi)


def tail_q_bound() -> arb:
    """Q0 with q(tau, eta) <= Q0 whenever tau >= X_TAIL and eta tau <= pi.

    There u >= u0 = 2 X_TAIL^2/pi^2, because S(z/2) >= 2/pi. Since u0 >= 3/2:
    b = 2u - 1 - eta^2 (u^2 - u) <= 2u - 1, and e^(-u)(2u - 1) decreases.
    """
    u0 = 2 * arb(X_TAIL) * arb(X_TAIL) / (arb.pi() * arb.pi())
    if not u0 > arb(3) / 2:
        raise ValueError("X_TAIL is too small for the tail bound")
    return (-u0).exp() * (2 * u0 - 1)


def tail_holds(c: arb, theta: arb, eta_max: float) -> bool:
    """For x >= X_TAIL: G <= y (c Q0 - theta h(y)) < 0."""
    h_min = h_lower(ZERO, arb(Y_TOP), ZERO, arb(eta_max))
    return bool(c * tail_q_bound() - theta * h_min < 0)


def k2_ratio_below(bound: Fraction, kappa_min: Fraction) -> bool:
    """Prove k''(t)/|k''(0)| < bound for every t and every kappa >= kappa_min.

    The ratio is q(tau, eta). Boxes cover [0, X_TAIL] x [0, eta_max]; the tail bound covers
    tau >= X_TAIL. This covers t in [0, pi], which is enough: k'' is even and 2 pi periodic.
    """
    use_working_precision()
    limit = to_arb(bound)
    if not tail_q_bound() < limit:
        return False
    stack = [(0.0, X_TAIL, 0.0, eta_max_for(kappa_min))]
    while stack:
        t_lo, t_hi, e_lo, e_hi = stack.pop()
        box = (arb(t_lo), arb(t_hi), arb(e_lo), arb(e_hi))
        if box[2] * box[0] > arb.pi() or q_upper(*box) < limit:
            continue
        if max(t_hi - t_lo, e_hi - e_lo) < MIN_WIDTH:
            return False
        if t_hi - t_lo >= e_hi - e_lo:
            mid = (t_lo + t_hi) / 2
            stack += [(t_lo, mid, e_lo, e_hi), (mid, t_hi, e_lo, e_hi)]
        else:
            mid = (e_lo + e_hi) / 2
            stack += [(t_lo, t_hi, e_lo, mid), (t_lo, t_hi, mid, e_hi)]
    return True


def witness_at(box: Box, n: int, c: arb, theta: arb) -> Witness | None:
    """The mid-point of the box, if it lies in the domain of (W_n) and G > 0 there for certain."""
    xm, ym, em = (box.x_lo + box.x_hi) / 2, (box.y_lo + box.y_hi) / 2, (box.eta_lo + box.eta_hi) / 2
    if em <= 0 or ym <= 0:
        return None
    x, y, e = arb(xm), arb(ym), arb(em)
    right = x + c * y
    pi = arb.pi()
    _, b_hi, _, _ = b_u_range(y, y, e, e)
    if not (b_hi < 0 and e * y < 2 * pi / n and e * right < pi):
        return None
    margin = p_point(x, e, e)[0] - p_point(right, e, e)[1] - theta * p_point(y, e, e)[1]
    if not margin > 0:
        return None
    return Witness(kappa=1 / em**2, sigma=em * ym, a=em * xm, margin=str(margin))


def box_rules(box: Box, n: int, c: arb, theta: arb) -> tuple[bool, arb, arb]:
    """(outside, regularised, direct) for a box.

    outside: no point of the box is in Dom. Otherwise G <= y * regularised and G <= direct
    at every point of the box in Dom.
    """
    x_lo, x_hi = arb(box.x_lo), arb(box.x_hi)
    y_lo, y_hi = arb(box.y_lo), arb(box.y_hi)
    e_lo, e_hi = arb(box.eta_lo), arb(box.eta_hi)
    right_lo, right_hi = x_lo + c * y_lo, x_hi + c * y_hi
    pi = arb.pi()
    # Outside Dom: y >= tau0, or sigma >= 2 pi/n, or a + (n-2) sigma/2 > pi, on the whole box.
    b_lo_y, _, _, _ = b_u_range(y_lo, y_lo, e_lo, e_hi)
    if b_lo_y > 0 or e_lo * y_lo >= 2 * pi / n or e_lo * right_lo > pi:
        return True, ZERO, ZERO
    regularised = c * q_upper(x_lo, right_hi, e_lo, e_hi) - theta * h_lower(y_lo, y_hi, e_lo, e_hi)
    direct = (
        p_upper(x_lo, x_hi, e_lo, e_hi)
        - p_lower(right_lo, right_hi, e_lo, e_hi)
        - theta * p_lower(y_lo, y_hi, e_lo, e_hi)
    )
    return False, regularised, direct


def certify(
    n: int, kappa_min: Fraction, theta: Fraction = Fraction(1), max_boxes: int = MAX_BOXES
) -> Outcome:
    """Prove psi(a) - psi(a + (n-2) sigma/2) < theta psi(sigma) on the range of (W_n).

    Covers every kappa >= kappa_min. Returns proved=True, or a certified counterexample, or
    the box where the search stopped.
    """
    if n < 3 or kappa_min <= 0 or theta < 0:
        raise ValueError("certify needs n >= 3, kappa_min > 0, and theta >= 0")
    use_working_precision()
    start = time.perf_counter()
    c = arb(n - 2) / 2
    th = to_arb(theta)
    eta_max = eta_max_for(kappa_min)
    boxes = by_direct = by_regularised = outside = 0
    smallest = math.inf

    def result(proved: bool, witness: Witness | None, stuck: Box | None) -> Outcome:
        return Outcome(
            n, kappa_min, theta, proved, boxes, by_direct, by_regularised, outside,
            smallest, witness, stuck, time.perf_counter() - start,
        )  # fmt: skip

    if not (top_holds(0.0, eta_max) and tail_holds(c, th, eta_max)):
        return result(False, None, None)

    # Widest box first, so a failure is found before the search refines its boundary.
    first = Box(0.0, X_TAIL, 0.0, Y_TOP, 0.0, eta_max)
    queue = [(-first.width(), 0, first)]
    while queue:
        _, _, box = heapq.heappop(queue)
        boxes += 1
        is_outside, regularised, direct = box_rules(box, n, c, th)
        if is_outside:
            outside += 1
            continue
        if regularised < 0:
            by_regularised += 1
            continue
        if direct < 0:
            by_direct += 1
            continue

        witness = witness_at(box, n, c, th)
        if witness is not None:
            return result(False, witness, None)
        smallest = min(smallest, box.width())
        if box.width() < MIN_WIDTH or boxes > max_boxes:
            return result(False, None, box)
        for index, child in enumerate(box.split()):
            heapq.heappush(queue, (-child.width(), 2 * boxes + index, child))
    return result(True, None, None)


def report(outcome: Outcome) -> None:
    label = f"(W_{outcome.n}), kappa >= {float(outcome.kappa_min):g}"
    if outcome.theta != 1:
        label += f", ratio bound {float(outcome.theta):g}"
    if outcome.proved:
        print(
            f"{label}: PROVED. {outcome.boxes} boxes ({outcome.by_direct} direct, "
            f"{outcome.by_regularised} regularised, {outcome.outside} outside the domain); "
            f"smallest box split {outcome.smallest_width:.2e}; {outcome.seconds:.1f} s"
        )
    elif outcome.witness is not None:
        w = outcome.witness
        print(
            f"{label}: FAILS. Certified counterexample kappa = {w.kappa:.6g}, "
            f"sigma = {w.sigma:.6g}, a = {w.a:.6g}; "
            f"[psi(a) - psi(a + (n-2) sigma/2) - psi(sigma)]/(sqrt(kappa) e^kappa) = {w.margin}; "
            f"{outcome.boxes} boxes; {outcome.seconds:.1f} s"
        )
    else:
        print(f"{label}: NOT DECIDED. Stopped at {outcome.stuck} after {outcome.boxes} boxes")


def self_test(rng: random.Random) -> None:
    """Float64 comparison of the enclosures with the unscaled kernel. Not part of the proof."""
    tol = 1e-9

    def psi(kappa: float, t: float) -> float:
        return kappa * math.sin(t) * math.exp(kappa * (math.cos(t) - 1))

    def k2(kappa: float, t: float) -> float:
        bracket = kappa * math.sin(t) ** 2 - math.cos(t)
        return kappa * math.exp(kappa * (math.cos(t) - 1)) * bracket

    for _ in range(4000):
        e_lo = rng.uniform(0.01, 1.8)
        e_hi = e_lo + rng.choice([0.0, 0.01, 0.2])
        t_lo = rng.uniform(0.0, 0.98 * math.pi / e_lo)
        t_hi = t_lo + rng.choice([0.0, 0.01, 0.3])
        box = (arb(t_lo), arb(t_hi), arb(e_lo), arb(e_hi))
        p_lo, p_hi = float(p_lower(*box).lower()), float(p_upper(*box).upper())
        q_hi = float(q_upper(*box).upper())
        b_lo, b_hi, _, _ = b_u_range(*box)
        for _ in range(20):
            eta = rng.uniform(e_lo, e_hi)
            tau = rng.uniform(t_lo, t_hi)
            if eta * tau > math.pi:
                continue
            kappa = 1 / eta**2
            p = psi(kappa, eta * tau) / math.sqrt(kappa)
            q = k2(kappa, eta * tau) / kappa
            b = kappa * math.sin(eta * tau) ** 2 - math.cos(eta * tau)
            assert p_lo - tol <= p <= p_hi + tol, (box, tau, eta, p_lo, p, p_hi)
            assert q <= q_hi + tol, (box, tau, eta, q, q_hi)
            assert float(b_lo.lower()) - tol <= b <= float(b_hi.upper()) + tol, (box, tau, eta, b)
            if e_hi * t_hi < 3.0 and tau > 0:
                h_lo = float(h_lower(*box).lower())
                assert h_lo <= p / tau + tol, (box, tau, eta, h_lo, p / tau)
    # Enclosures at a point must be tight, or a wrong formula could hide inside a wide one.
    for _ in range(2000):
        eta = rng.uniform(0.01, 1.8)
        tau = rng.uniform(0.0, 0.98 * math.pi / eta)
        kappa = 1 / eta**2
        lo, hi = p_point(arb(tau), arb(eta), arb(eta))
        p = psi(kappa, eta * tau) / math.sqrt(kappa)
        assert abs(float(lo.lower()) - p) < tol and abs(float(hi.upper()) - p) < tol
        q_hi = float(q_upper(arb(tau), arb(tau), arb(eta), arb(eta)).upper())
        assert abs(q_hi - k2(kappa, eta * tau) / kappa) < tol
    # The proof rules: a box around a point of Dom is never "outside", and both bounds hold there.
    for _ in range(6000):
        n = rng.choice([5, 6, 7])
        c = (n - 2) / 2
        eta = rng.uniform(0.01, 1.8)
        kappa = 1 / eta**2
        t0 = math.acos(2 * kappa / (1 + math.sqrt(1 + 4 * kappa**2)))
        y = rng.uniform(0.001, 0.999) * min(t0, 2 * math.pi / n) / eta
        x = rng.uniform(0.0, min(X_TAIL, 0.999 * (math.pi / eta - c * y)))
        down, up = (rng.choice([0.0, 0.002, 0.05]) * rng.random() for _ in range(2))
        box = Box(
            max(x - down, 0.0), x + up, max(y - down, 0.0), y + up, max(eta - down, 0.0), eta + up
        )
        is_outside, regularised, direct = box_rules(box, n, arb(n - 2) / 2, ONE)
        assert not is_outside, (n, box)
        g = (psi(kappa, eta * x) - psi(kappa, eta * (x + c * y)) - psi(kappa, eta * y)) * eta
        assert g <= float(direct.upper()) + tol, (n, box, g, direct)
        assert g / y <= float(regularised.upper()) + tol, (n, box, g / y, regularised)
    print("Self-test: enclosures and box rules agree with the unscaled kernel at sampled points")


def main() -> None:
    parser = argparse.ArgumentParser(description="Certify the window inequality (W_n).")
    parser.add_argument("--n", type=int, help="certify (W_n) for this n only")
    parser.add_argument("--kappa-min", type=Fraction, help="lower end of the kappa range")
    parser.add_argument(
        "--theta", type=Fraction, default=Fraction(1), help="prove ratio < theta (default 1)"
    )
    args = parser.parse_args()
    use_working_precision()

    if args.n is not None or args.kappa_min is not None:
        if args.n is None or args.kappa_min is None:
            parser.error("give both --n and --kappa-min")
        report(certify(args.n, args.kappa_min, args.theta))
        return

    self_test(random.Random(20261209))

    print("Controls (each must fail with a certified counterexample):")
    for n, kappa_min in [(7, Fraction(4)), (6, Fraction(1, 2)), (5, Fraction(3, 10))]:
        control = certify(n, kappa_min, max_boxes=3_000_000)
        report(control)
        assert control.witness is not None, f"control (W_{n}), kappa >= {kappa_min} did not fail"
    assert not k2_ratio_below(Fraction(1, 2), Fraction(1, 3)), "control on k'' did not fail"
    print("sup k''/|k''(0)| < 1/2 for kappa >= 1/3: not proved, as expected (it is false)")

    assert not top_holds(1.6, 7.0), "top_holds accepted eta Y_TOP > pi"
    try:
        certify(5, Fraction(1, 2), Fraction(-1))
        raise AssertionError("certify accepted a negative theta")
    except ValueError:
        pass
    try:
        shape(z_range(arb(4.0), arb(5.0), ONE, ONE))
        raise AssertionError("shape accepted a box with eta tau > pi throughout")
    except ValueError:
        pass
    print("Guards: top_holds, certify, and shape refuse inputs outside their assumptions")

    print("Certificates:")
    for n, kappa_min in [(5, Fraction(69, 200)), (6, Fraction(67, 100))]:
        outcome = certify(n, kappa_min)
        report(outcome)
        assert outcome.proved, f"(W_{n}) for kappa >= {kappa_min} was not certified"
    assert k2_ratio_below(Fraction(1, 2), Fraction(2, 3))
    print("sup k''/|k''(0)| < 1/2 for kappa >= 2/3: PROVED")
    print("So (W_5) holds for kappa >= 1/2 and (W_6) holds for kappa >= 1.")


if __name__ == "__main__":
    main()
