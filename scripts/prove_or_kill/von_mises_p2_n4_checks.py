"""Numerical checks for the proof of property P2 at n = 4 (bead minilab-6b6d72).

The written proof is in the DOCA doc linked to the bead. P2: every critical
point of E(theta) = (1/n^2) sum_{i,j} exp(kappa cos(theta_i - theta_j)) with a
positive semidefinite Hessian is equispaced. This script checks each step of
the n = 4 proof on grids, and reruns a critical-point search for n = 4. Run:

    uv run python scripts/prove_or_kill/von_mises_p2_n4_checks.py

Notation: k(t) = exp(kappa cos t), psi = -k', t0 is the zero of k'' in (0, pi).
All kernels below are divided by exp(kappa), which changes no sign.
"""

from __future__ import annotations

import itertools
import random

import mpmath as mp

Vector = list[mp.mpf]

KAPPAS = ["0.001", "0.01", "0.1", "0.2", "1/3", "0.5", "1", "2", "5", "12", "40", "150", "600"]


def k0(kappa: mp.mpf, t: mp.mpf) -> mp.mpf:
    return mp.exp(kappa * (mp.cos(t) - 1))


def psi(kappa: mp.mpf, t: mp.mpf) -> mp.mpf:
    """-k'(t), scaled."""
    return kappa * mp.sin(t) * k0(kappa, t)


def k2(kappa: mp.mpf, t: mp.mpf) -> mp.mpf:
    """k''(t), scaled."""
    return kappa * k0(kappa, t) * (kappa * mp.sin(t) ** 2 - mp.cos(t))


def k3(kappa: mp.mpf, t: mp.mpf) -> mp.mpf:
    """k'''(t), scaled."""
    bracket = 1 + 3 * kappa * mp.cos(t) - kappa**2 * mp.sin(t) ** 2
    return kappa * k0(kappa, t) * mp.sin(t) * bracket


def inflection(kappa: mp.mpf) -> mp.mpf:
    return mp.acos((mp.sqrt(1 + 4 * kappa**2) - 1) / (2 * kappa))


def grid(a: mp.mpf, b: mp.mpf, steps: int) -> Vector:
    """Interior points of [a, b]."""
    return [a + (b - a) * mp.mpf(i) / steps for i in range(1, steps)]


def check_lemma_a() -> None:
    """Lemma A: k''(t) < -k''(0) for t not a multiple of 2 pi."""
    worst = mp.mpf(0)
    for kappa_s in KAPPAS:
        kappa = mp.mpf(eval_fraction(kappa_s))
        for t in grid(mp.mpf(0), mp.pi, 4000) + [mp.pi]:
            ratio = k2(kappa, t) / kappa
            assert ratio < 1, (kappa_s, t)
            worst = max(worst, ratio)
    print(f"Lemma A: sup k''(t)/|k''(0)| on the grid = {mp.nstr(worst, 6)} < 1")


def eval_fraction(text: str) -> mp.mpf:
    if "/" in text:
        num, den = text.split("/")
        return mp.mpf(num) / mp.mpf(den)
    return mp.mpf(text)


def check_kernel_shape() -> None:
    """kappa <= 1/3: k''' >= 0 on (0, pi). kappa >= 1/3: k'' <= e^(-2/3) |k''(0)|."""
    cap = mp.exp(mp.mpf(-2) / 3)
    worst = mp.mpf(0)
    for kappa_s in KAPPAS:
        kappa = eval_fraction(kappa_s)
        ts = grid(mp.mpf(0), mp.pi, 4000)
        if kappa <= mp.mpf(1) / 3:
            assert all(k3(kappa, t) >= 0 for t in ts), kappa_s
        if kappa >= mp.mpf(1) / 3:
            top = max(k2(kappa, t) for t in [*ts, mp.pi]) / kappa
            assert top <= cap * (1 + mp.mpf(10) ** -30), (kappa_s, top)
            worst = max(worst, top)
    print(
        "Kernel shape: k''' >= 0 for kappa <= 1/3; for kappa >= 1/3, "
        f"max k''/|k''(0)| = {mp.nstr(worst, 8)} <= e^(-2/3) = {mp.nstr(cap, 8)}"
    )


def check_slope_table() -> None:
    """psi(t0)/t0 > e^(-2/3) |k''(0)|, from four pieces in c0 = cos t0.

    psi(t0)/t0 = |k''(0)| exp(-u0) sin(t0)/t0 with u0 = c0/(1 + c0). On a piece
    [a, b] of c0: exp(-u0) >= exp(-b/(1+b)) and sin(t0)/t0 >= sin(acos a)/acos a.
    """
    cap = mp.exp(mp.mpf(-2) / 3)
    pieces = [("0", "1/4"), ("1/4", "0.45"), ("0.45", "0.7"), ("0.7", "1")]
    for lo_s, hi_s in pieces:
        lo, hi = eval_fraction(lo_s), eval_fraction(hi_s)
        t_hi = mp.acos(lo)
        bound = mp.exp(-hi / (1 + hi)) * mp.sin(t_hi) / t_hi
        assert bound > cap, (lo_s, hi_s, bound)
        print(f"  c0 in [{lo_s}, {hi_s}]: lower bound {mp.nstr(bound, 6)} > {mp.nstr(cap, 6)}")
    low = mp.mpf(1)
    for c0 in grid(mp.mpf(0), mp.mpf(1), 5000):
        t0 = mp.acos(c0)
        low = min(low, mp.exp(-c0 / (1 + c0)) * mp.sin(t0) / t0)
    print(f"Slope table: four pieces pass; grid minimum of the exact value = {mp.nstr(low, 6)}")


def check_claim_h() -> None:
    """Claim H: psi(y) - psi(x + y) < psi(x) for 0 < x < t0, x <= y <= pi - x."""
    worst = mp.mpf(0)
    for kappa_s in KAPPAS:
        kappa = eval_fraction(kappa_s)
        t0 = inflection(kappa)
        for x in grid(mp.mpf(0), t0, 120):
            for i in range(0, 241):
                y = x + (mp.pi - 2 * x) * mp.mpf(i) / 240
                ratio = (psi(kappa, y) - psi(kappa, x + y)) / psi(kappa, x)
                assert ratio < 1, (kappa_s, x, y)
                worst = max(worst, ratio)
    print(f"Claim H: sup of (psi(y) - psi(x+y))/psi(x) on the grid = {mp.nstr(worst, 8)} < 1")


def gradient(theta: Vector, kappa: mp.mpf) -> Vector:
    """(n^2/2) dE/dtheta_a = -sum_b psi(theta_a - theta_b), scaled."""
    return [-sum((psi(kappa, a - b) for b in theta), mp.mpf(0)) for a in theta]


def hessian(theta: Vector, kappa: mp.mpf) -> mp.matrix:
    """(n^2/2) Hess E, scaled."""
    n = len(theta)
    h = mp.matrix(n, n)
    for a in range(n):
        for b in range(n):
            if a != b:
                h[a, b] = -k2(kappa, theta[a] - theta[b])
        h[a, a] = sum((k2(kappa, theta[a] - theta[b]) for b in range(n) if b != a), mp.mpf(0))
    return h


def check_force_equations() -> None:
    """The n = 4 gap equations agree with the gradient at random configurations."""
    rng = random.Random(3)
    for _ in range(200):
        kappa = mp.mpf(rng.uniform(0.05, 20))
        cuts = sorted(rng.uniform(0, 2 * 3.14159) for _ in range(3))
        theta = [mp.mpf(0)] + [mp.mpf(c) for c in cuts]
        g = [theta[1], theta[2] - theta[1], theta[3] - theta[2], 2 * mp.pi - theta[3]]
        grad = gradient(theta, kappa)

        def p(t: mp.mpf, kap: mp.mpf = kappa) -> mp.mpf:
            return psi(kap, t)

        eq2 = p(g[0]) - p(g[1]) - p(g[1] + g[2])
        eq3 = p(g[1]) + p(g[0] + g[1]) - p(g[2])
        eq4 = p(g[2]) + p(g[1] + g[2]) - p(g[3])
        tol = mp.mpf(10) ** -25
        assert abs(grad[1] + eq2) < tol and abs(grad[2] + eq3) < tol and abs(grad[3] + eq4) < tol
    print("Force equations: the three gap equations match the gradient at 200 random points")


def check_cluster_split() -> None:
    """v = e_a - e_b inside a cluster: v^T H v = 2 U''(x), and U''(x) < 0 if mass >= n/2."""
    rng = random.Random(5)
    for _ in range(300):
        n = rng.randint(3, 9)
        mass = rng.randint((n + 1) // 2, n - 1)
        kappa = mp.mpf(rng.choice([0.01, 0.1, 0.4, 1.0, 4.0, 25.0]))
        theta = [mp.mpf(0)] * mass + [mp.mpf(rng.uniform(0.01, 6.27)) for _ in range(n - mass)]
        h = hessian(theta, kappa)
        v = mp.matrix(n, 1)
        v[0], v[1] = 1, -1
        quad = (v.T * h * v)[0]
        upp = sum((k2(kappa, -t) for t in theta), mp.mpf(0))
        assert abs(quad - 2 * upp) < mp.mpf(10) ** -25
        assert upp < 0
    print("Cluster split: v^T H v = 2 U''(x) < 0 for 300 random clusters of mass >= n/2")


def newton4(x: Vector, mult: list[int], kappa: mp.mpf) -> Vector | None:
    """Damped Newton on the cluster gradient with x[0] fixed."""
    p = len(x)
    tol = mp.exp(-2 * kappa) * mp.mpf(10) ** -40

    def grad(pos: Vector) -> Vector:
        return [
            -sum((mult[b] * psi(kappa, pos[a] - pos[b]) for b in range(p)), mp.mpf(0))
            for a in range(p)
        ]

    for _ in range(300):
        gr = grad(x)
        size = max(abs(v) for v in gr)
        if size < tol or p == 1:
            return x
        jac = mp.matrix(p - 1, p - 1)
        rhs = mp.matrix(p - 1, 1)
        for i in range(1, p):
            rhs[i - 1] = -gr[i]
            for j in range(1, p):
                if i == j:
                    jac[i - 1, j - 1] = sum(
                        (mult[b] * k2(kappa, x[i] - x[b]) for b in range(p) if b != i), mp.mpf(0)
                    )
                else:
                    jac[i - 1, j - 1] = -mult[j] * k2(kappa, x[i] - x[j])
        try:
            step = mp.lu_solve(jac, rhs)
        except ZeroDivisionError:
            return None
        lam = mp.mpf(1)
        trial = x
        while lam > mp.mpf(10) ** -3:
            trial = [x[0]] + [x[i] + lam * step[i - 1] for i in range(1, p)]
            if max(abs(v) for v in grad(trial)) < size * (1 - lam / 4):
                break
            lam /= 2
        x = trial
    return None


def check_n4_search() -> None:
    """Every critical point found for n = 4 is the square or has coincident points,
    and each one with coincident points has U'' < 0 at a cluster."""
    mp.mp.dps = 60
    rng = random.Random(9)
    patterns = [[1, 1, 1, 1], [2, 1, 1], [1, 2, 1], [2, 2], [3, 1], [4]]
    for kappa_s in ["0.05", "0.3", "1", "4", "15", "50"]:
        kappa = mp.mpf(kappa_s)
        squares = clustered = 0
        for mult, _ in itertools.product(patterns, range(40)):
            x0 = [mp.mpf(0)] + sorted(mp.mpf(rng.uniform(0, 6.283)) for _ in mult[1:])
            x = newton4(x0, mult, kappa)
            if x is None:
                continue
            theta = sorted(
                mp.fmod(x[a], 2 * mp.pi) % (2 * mp.pi)
                for a in range(len(mult))
                for _ in range(mult[a])
            )
            gaps = [theta[(i + 1) % 4] - theta[i] + (2 * mp.pi if i == 3 else 0) for i in range(4)]
            gaps = [mp.fmod(g, 2 * mp.pi) if g < 2 * mp.pi else g for g in gaps]
            if max(abs(g - mp.pi / 2) for g in gaps) < mp.mpf(10) ** -15:
                squares += 1
                continue
            small = [i for i in range(4) if gaps[i] < mp.mpf(10) ** -15]
            assert small, f"distinct non-square critical point: kappa={kappa_s} gaps={gaps}"
            clustered += 1
            site = theta[(small[0] + 1) % 4]
            upp = sum((k2(kappa, site - t) for t in theta), mp.mpf(0))
            assert upp < 0, (kappa_s, gaps)
            eigs, _ = mp.eigsy(hessian(theta, kappa))
            assert min(eigs[i] for i in range(4)) < 0
        print(
            f"  n=4 kappa={kappa_s}: {squares} squares, {clustered} critical points with "
            "coincident points (all with U'' < 0 at a cluster), no other critical point"
        )
    mp.mp.dps = 30


def main() -> None:
    mp.mp.dps = 30
    check_lemma_a()
    check_kernel_shape()
    check_slope_table()
    check_claim_h()
    check_force_equations()
    check_cluster_split()
    check_n4_search()
    print("all checks passed")


if __name__ == "__main__":
    main()
