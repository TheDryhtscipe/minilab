"""Numerical checks for bead minilab-55285a (bench-plain-1 record g-bdcbaf0c).

The written proofs are in the DOCA doc linked to the bead. This script reruns
the finite checks those proofs cite, and the critical-point search behind the
open parts (a) and (c). Run with:

    uv run python scripts/prove_or_kill/von_mises_circle_checks.py

Energy: E(theta) = (1/n^2) sum_{i,j} exp(kappa cos(theta_i - theta_j)).
f(m) = m^2 I_m(kappa); S_r = sum over m = r (mod n) of f(m).
"""

from __future__ import annotations

import random
from collections.abc import Callable

import mpmath as mp


def kpp(kappa: mp.mpf, t: mp.mpf) -> mp.mpf:
    """Second derivative of exp(kappa cos t)."""
    return kappa * mp.exp(kappa * mp.cos(t)) * (kappa * mp.sin(t) ** 2 - mp.cos(t))


def gap_fourier(n: int, r: int, kappa: mp.mpf) -> mp.mpf:
    """S_r - S_0 from the Bessel series."""
    big_m = int(3 * n + 12 * mp.sqrt(kappa) + 40)
    total = mp.mpf(0)
    for m in range(-big_m, big_m + 1):
        if m % n == r % n:
            total += m * m * mp.besseli(abs(m), kappa)
        elif m % n == 0:
            total -= m * m * mp.besseli(abs(m), kappa)
    return total


def gap_real_space(n: int, r: int, kappa: mp.mpf) -> mp.mpf:
    """S_r - S_0 from the Poisson identity (1/n) sum_j k''(t_j)(1 - cos r t_j)."""
    total = mp.mpf(0)
    for j in range(1, n):
        t = 2 * mp.pi * j / n
        total += kpp(kappa, t) * (1 - mp.cos(r * t))
    return total / n


def check_poisson_identity() -> None:
    mp.mp.dps = 40
    for n, r, kappa in [(5, 2, "3"), (7, 1, "0.5"), (12, 6, "20")]:
        a = gap_fourier(n, r, mp.mpf(kappa))
        b = gap_real_space(n, r, mp.mpf(kappa))
        assert abs(a - b) <= mp.mpf(10) ** -25 * abs(a), (n, r, kappa)
    print("Poisson identity: 3 spot checks agree to 25 digits")


def check_ratio_bounds() -> None:
    """kappa/(m+1+sqrt((m+1)^2+kappa^2)) < I_{m+1}/I_m < kappa/(m+sqrt(m^2+kappa^2))."""
    mp.mp.dps = 50
    for kappa_s in ["0.01", "0.3", "1", "5", "30", "200", "2000"]:
        kappa = mp.mpf(kappa_s)
        for m in range(1, 60):
            ratio = mp.besseli(m + 1, kappa) / mp.besseli(m, kappa)
            prev = mp.besseli(m, kappa) / mp.besseli(m - 1, kappa)
            lower = kappa / (m + 1 + mp.sqrt((m + 1) ** 2 + kappa**2))
            upper = kappa / (m + mp.sqrt(m**2 + kappa**2))
            assert lower < ratio < upper, (kappa_s, m)
            assert ratio < prev, (kappa_s, m)
    print("Bessel ratio bounds and Turan monotonicity hold on the test grid")


def g_lemma(m: int, x: mp.mpf) -> mp.mpf:
    p, q = m + 1, m - 1
    return (
        p * p * mp.sqrt(p * p + x * x)
        + q * q * mp.sqrt(q * q + x * x)
        - 2 * m * m * x
        - 6 * m * m
        - 2
    )


def g_lemma_prime(m: int, x: mp.mpf) -> mp.mpf:
    p, q = m + 1, m - 1
    return p * p * x / mp.sqrt(p * p + x * x) + q * q * x / mp.sqrt(q * q + x * x) - 2 * m * m


def check_lemma_small_m() -> None:
    """Lemma B3 for m = 4..7: g(x0) > 0 and g'(x0) < 0 at x0 = m^2/8."""
    mp.mp.dps = 40
    for m in range(4, 8):
        x0 = mp.mpf(m * m) / 8
        value, slope = g_lemma(m, x0), g_lemma_prime(m, x0)
        assert value > 0 and slope < 0, m
        print(f"  m={m}: g(x0)={mp.nstr(value, 6)}, g'(x0)={mp.nstr(slope, 6)}")
    for m in range(8, 3001):
        x0 = mp.mpf(m * m) / 8
        assert g_lemma(m, x0) > 0 and g_lemma_prime(m, x0) < 0, m
    print("Lemma B3 endpoint conditions hold for m = 4..3000")


def check_theorem_b_seam() -> None:
    """S_r - S_0 >= f(s) near the seam between the two regimes."""
    mp.mp.dps = 30
    for n in [5, 6, 7, 10, 16, 25, 40, 64, 100]:
        for divisor in [20, 32, 36, 39.5, 45, 60]:
            kappa = mp.mpf(n * n) / divisor
            for r in sorted({1, 2, n // 4, n // 3, n // 2} - {0}):
                gap = gap_fourier(n, r, kappa)
                s = min(r, n - r)
                assert gap >= s * s * mp.besseli(s, kappa) * (1 - mp.mpf(10) ** -20), (n, r)
    print("Theorem B: S_r - S_0 >= f(s) on the seam grid")


def check_n3_phi() -> None:
    mp.mp.dps = 30
    for kappa in [0.01, 1, 10, 100, 1000]:
        grid = [-1 + i * mp.mpf(0.5) / 1000 for i in range(1, 1000)]
        lowest = min(mp.log(-2 * c) + kappa * (2 * c + 1) * (c - 1) for c in grid)
        assert lowest > 0, kappa
    print("n = 3: phi > 0 on (-1, -1/2) on the test grid")


Vector = list[mp.mpf]


def reduced_gradient(x: Vector, mult: list[int], kappa: mp.mpf) -> Vector:
    def k1(t: mp.mpf) -> mp.mpf:
        return -kappa * mp.sin(t) * mp.exp(kappa * (mp.cos(t) - 1))

    return [
        sum((mult[b] * k1(x[a] - x[b]) for b in range(len(x))), mp.mpf(0)) for a in range(len(x))
    ]


def scaled_kpp(kappa: mp.mpf) -> Callable[[mp.mpf], mp.mpf]:
    def k2(t: mp.mpf) -> mp.mpf:
        return kappa * mp.exp(kappa * (mp.cos(t) - 1)) * (kappa * mp.sin(t) ** 2 - mp.cos(t))

    return k2


def partitions(n: int, largest: int) -> list[list[int]]:
    if n == 0:
        return [[]]
    out: list[list[int]] = []
    for a in range(min(n, largest), 0, -1):
        out.extend([a, *rest] for rest in partitions(n - a, a))
    return out


def newton(x: Vector, mult: list[int], kappa: mp.mpf) -> Vector | None:
    """Damped Newton on the reduced gradient, with x[0] fixed (rotation)."""
    k2 = scaled_kpp(kappa)
    p = len(x)
    tol = mp.exp(-2 * kappa) * mp.mpf(10) ** -60
    for _ in range(400):
        grad = reduced_gradient(x, mult, kappa)
        size = max(abs(v) for v in grad)
        if size < tol:
            return x
        if p == 1:
            return x
        jac = mp.matrix(p - 1, p - 1)
        rhs = mp.matrix(p - 1, 1)
        for i in range(1, p):
            rhs[i - 1] = -grad[i]
            for j in range(1, p):
                if i == j:
                    jac[i - 1, j - 1] = sum(
                        (mult[b] * k2(x[i] - x[b]) for b in range(p) if b != i), mp.mpf(0)
                    )
                else:
                    jac[i - 1, j - 1] = -mult[j] * k2(x[i] - x[j])
        try:
            step = mp.lu_solve(jac, rhs)
        except ZeroDivisionError:
            return None
        lam = mp.mpf(1)
        trial = x
        while lam > mp.mpf(10) ** -3:
            trial = [x[0]] + [x[i] + lam * step[i - 1] for i in range(1, p)]
            if max(abs(v) for v in reduced_gradient(trial, mult, kappa)) < size * (1 - lam / 4):
                break
            lam /= 2
        x = trial
    return None


def full_hessian_eigs(theta: Vector, kappa: mp.mpf) -> list[mp.mpf]:
    k2 = scaled_kpp(kappa)
    n = len(theta)
    h = mp.matrix(n, n)
    for a in range(n):
        for b in range(n):
            if a != b:
                h[a, b] = -k2(theta[a] - theta[b])
        h[a, a] = sum((k2(theta[a] - theta[b]) for b in range(n) if b != a), mp.mpf(0))
    eigs, _ = mp.eigsy(h)
    return sorted(eigs[i] for i in range(n))


def is_equispaced(theta: Vector) -> bool:
    n = len(theta)
    tol = mp.mpf(10) ** -40
    return all(abs(sum(mp.expj(m * t) for t in theta)) < tol for m in range(1, n))


def search_second_order_points(max_n: int, kappas: list[str], starts: int) -> None:
    """Find critical points (clusters allowed) and test whether any
    non-equispaced one has a positive semidefinite Hessian."""
    mp.mp.dps = 140
    rng = random.Random(7)
    for n in range(2, max_n + 1):
        for kappa_s in kappas:
            kappa = mp.mpf(kappa_s)
            found = equi = saddles = 0
            for mult in partitions(n, n):
                for _ in range(starts):
                    x0 = [mp.mpf(0)] + [mp.mpf(rng.uniform(0, 6.283)) for _ in mult[1:]]
                    x = newton(x0, mult, kappa)
                    if x is None:
                        continue
                    theta = [x[a] for a in range(len(mult)) for _ in range(mult[a])]
                    found += 1
                    if is_equispaced(theta):
                        equi += 1
                        continue
                    eigs = full_hessian_eigs(theta, kappa)
                    scale = max(abs(e) for e in eigs)
                    if eigs[0] < -scale * mp.mpf(10) ** -30:
                        saddles += 1
                    else:
                        raise AssertionError(
                            f"second-order non-equispaced point: n={n} kappa={kappa_s} mult={mult}"
                        )
            print(
                f"  n={n} kappa={kappa_s}: {found} critical points, {equi} equispaced, "
                f"{saddles} with a negative eigenvalue"
            )


def main() -> None:
    check_poisson_identity()
    check_ratio_bounds()
    check_lemma_small_m()
    check_theorem_b_seam()
    check_n3_phi()
    search_second_order_points(max_n=5, kappas=["0.5", "3", "12", "30"], starts=4)


if __name__ == "__main__":
    main()
