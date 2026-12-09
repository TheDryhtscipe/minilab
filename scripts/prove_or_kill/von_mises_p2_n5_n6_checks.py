"""Numerical checks for the partial results on P2 at n >= 5 (bead minilab-6b6d72).

The written statements are in the DOCA doc linked to the bead. Setting:
E(theta) = (1/n^2) sum_{i,j} k(theta_i - theta_j), k(t) = exp(kappa cos t),
psi = -k', U(y) = sum_j k(y - theta_j), t0 = the zero of k'' in (0, pi).
All kernels below are divided by exp(kappa), which changes no sign. Run:

    uv run python scripts/prove_or_kill/von_mises_p2_n5_n6_checks.py

Float64 throughout. The window inequality (W_n) has a margin of 5 per cent or
more on the ranges checked, so float64 grids resolve it. Nothing here is
certified by interval arithmetic.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator

import mpmath as mp
import numpy as np
from numpy.typing import NDArray
from scipy.optimize import root
from scipy.special import ive

Array = NDArray[np.float64]


def k0(kappa: float, t: Array) -> Array:
    return np.exp(kappa * (np.cos(t) - 1))


def psi(kappa: float, t: Array) -> Array:
    return kappa * np.sin(t) * k0(kappa, t)


def k2(kappa: float, t: Array) -> Array:
    return kappa * k0(kappa, t) * (kappa * np.sin(t) ** 2 - np.cos(t))


def inflection(kappa: float) -> float:
    return float(np.arccos((np.sqrt(1 + 4 * kappa**2) - 1) / (2 * kappa)))


def diffs(x: Array) -> Array:
    return x[:, None] - x[None, :]


def check_hessian_identity(rng: np.random.Generator) -> None:
    """H = (2/n^2)(diag(U'') - K2), K2 negative semidefinite, sum_a U''(theta_a) < 0."""
    worst_eig = -np.inf
    for _ in range(300):
        n = int(rng.integers(3, 12))
        kappa = float(np.exp(rng.uniform(np.log(0.05), np.log(40))))
        theta = rng.uniform(0, 2 * np.pi, n)
        if rng.random() < 0.4:
            theta[1] = theta[0]
        d = diffs(theta)
        kk = k2(kappa, d)
        upp = kk.sum(axis=1)
        v = rng.normal(size=n)
        pair_form = 0.5 * float((kk * (v[:, None] - v[None, :]) ** 2).sum())
        split_form = float((upp * v**2).sum() - v @ kk @ v)
        assert abs(pair_form - split_form) < 1e-9 * (1 + abs(pair_form))
        top = float(np.linalg.eigvalsh(kk).max())
        worst_eig = max(worst_eig, top / kappa)
        m = np.arange(1, 400)
        rho_sq = np.abs(np.exp(1j * np.outer(m, theta)).sum(axis=1)) ** 2
        series = -2 * float((m**2 * ive(m, kappa) * rho_sq).sum())
        assert abs(float(upp.sum()) - series) < 1e-8 * (1 + abs(series))
        assert upp.sum() < 0
    print(f"Hessian identity: holds; largest eigenvalue of K2 / kappa = {worst_eig:.2e} (<= 0)")


def check_window_identity(rng: np.random.Generator) -> None:
    """F_1 - F_0 = 2 psi(sigma) - sum_j [psi(p_j - sigma) - psi(p_j)] for any configuration."""
    for _ in range(300):
        n = int(rng.integers(3, 10))
        kappa = float(np.exp(rng.uniform(np.log(0.05), np.log(40))))
        p = np.sort(rng.uniform(0, 2 * np.pi, n))
        p -= p[0]
        force = psi(kappa, diffs(p)).sum(axis=1)
        sigma = p[1]
        rest = p[2:]
        windows = float((psi(kappa, rest - sigma) - psi(kappa, rest)).sum())
        two_psi = 2 * float(psi(kappa, np.array([sigma]))[0])
        assert abs((force[1] - force[0]) - (two_psi - windows)) < 1e-10 * kappa
    print("Window identity: holds at 300 random configurations")


def check_k2_unimodal() -> None:
    """k''' = kappa k sin(t) B(cos t), with B(c) = 1 + 3 kappa c - kappa^2 (1 - c^2).

    B is positive at c = 1 and changes sign at most once on [-1, 1]. So k'' rises
    and then falls on [0, pi], or rises throughout when kappa <= 1/3.
    """
    c = np.linspace(1, -1, 200001)
    for kappa in [0.01, 0.1, 0.33, 0.34, 0.5, 1, 1.5, 2, 5, 30, 300, 3000]:
        signs = np.sign(1 + 3 * kappa * c - kappa**2 * (1 - c**2))
        signs = signs[signs != 0]
        changes = int((signs[1:] != signs[:-1]).sum())
        assert signs[0] > 0 and changes <= 1, kappa
        assert (changes == 0) == (kappa <= 1 / 3), kappa
    print("Unimodality of k'' on [0, pi]: the bracket of k''' changes sign at most once")


def window_ratio(kappa: float, n: int, n_sigma: int = 500, n_a: int = 4000) -> float:
    """sup of [psi(a) - psi(a + (n-2) sigma/2)] / psi(sigma) over the range in (W_n)."""
    sigma_max = min(inflection(kappa), 2 * np.pi / n)
    best = 0.0
    for sigma in np.linspace(1e-4, 1, n_sigma) * sigma_max:
        length = (n - 2) * sigma / 2
        top = np.pi - length
        fine = np.linspace(0, min(top, 12 / np.sqrt(kappa)), n_a)
        a = np.concatenate([fine, np.linspace(0, top, n_a)])
        ratio = (psi(kappa, a) - psi(kappa, a + length)) / psi(kappa, np.array([sigma]))[0]
        best = max(best, float(ratio.max()))
    return best


def check_window_inequality() -> None:
    """(W_5) for kappa >= 1/2 and (W_6) for kappa >= 1; (W_7) fails for large kappa."""
    grids = {5: np.geomspace(0.5, 1e4, 60), 6: np.geomspace(1.0, 1e4, 60)}
    for n, kappas in grids.items():
        worst = max(window_ratio(float(kappa), n) for kappa in kappas)
        assert worst < 1, (n, worst)
        print(f"(W_{n}): sup ratio over kappa in [{kappas[0]:g}, 1e4] = {worst:.4f} < 1")
    print(f"(W_5) fails below: ratio at kappa = 0.3 is {window_ratio(0.3, 5):.4f}")
    print(f"(W_6) fails below: ratio at kappa = 0.5 is {window_ratio(0.5, 6):.4f}")
    print(f"(W_7) fails for large kappa: ratio at kappa = 30 is {window_ratio(30.0, 7):.4f}")


def check_rho_bounds() -> None:
    """sup k''/|k''(0)| <= e^(-2/3) for kappa >= 1/3, and <= 2 e^(-3/2) for kappa >= 1."""
    t = np.linspace(0, np.pi, 200001)
    for kappa in np.geomspace(1 / 3, 1e4, 80):
        rho = float(k2(float(kappa), t).max() / kappa)
        assert rho <= np.exp(-2 / 3) + 1e-12
        if kappa >= 1:
            assert rho <= 2 * np.exp(-1.5) + 1e-9
    print("rho bounds: e^(-2/3) for kappa >= 1/3 and 2 e^(-3/2) for kappa >= 1 hold on the grid")


def check_not_variation_diminishing(rng: np.random.Generator) -> None:
    """det[k(x_i - y_j)] for cyclically ordered triples: negative values exist for kappa > 1/2."""
    for kappa in [0.3, 0.5, 0.6, 1.0, 3.0]:
        x = np.sort(rng.uniform(0, 2 * np.pi, (40000, 3)), axis=1)
        y = np.sort(rng.uniform(0, 2 * np.pi, (40000, 3)), axis=1)
        dets = np.linalg.det(k0(kappa, x[:, :, None] - y[:, None, :]))
        low = float(dets.min())
        if kappa <= 0.5:
            assert low > -1e-12, kappa
        else:
            assert low < -1e-6, kappa
        print(f"3 x 3 kernel minors, kappa = {kappa}: minimum over 40,000 samples = {low:.3e}")


def check_explicit_minors() -> None:
    """Negative minors det[k(x_i - y_j)] at x_i = 3 pi/2 + (i - c) eps, y_j = pi/2 + (j - c) eps.

    Order 3 is negative for kappa > 1/2. Order 7 is already negative at kappa = 0.495,
    so the kernel is not cyclic variation diminishing of every order at kappa = 1/2.
    """
    mp.mp.dps = 250
    cases = [(3, "1", "0.5"), (3, "0.51", "0.1"), (7, "0.5", "0.05"), (7, "0.495", "0.02")]
    for size, kappa_text, eps_text in cases:
        kappa, eps = mp.mpf(kappa_text), mp.mpf(eps_text)
        offsets = [i - (size - 1) // 2 for i in range(size)]
        rows = [[mp.exp(kappa * mp.cos(mp.pi + (i - j) * eps)) for j in offsets] for i in offsets]
        det = mp.det(mp.matrix(rows))
        assert det < 0, (size, kappa_text)
        print(f"{size} x {size} minor, kappa = {kappa_text}, eps = {eps_text}: {mp.nstr(det, 8)}")
    # (W_n) fails just below kappa_eq(n) = cos(2 pi/n)/sin^2(2 pi/n), where t0 = 2 pi/n.
    for n in (5, 6):
        kappa_eq = float(np.cos(2 * np.pi / n) / np.sin(2 * np.pi / n) ** 2)
        assert window_ratio(0.97 * kappa_eq, n) > 1 > window_ratio(1.03 * kappa_eq, n), n
        print(f"(W_{n}): kappa_eq = {kappa_eq:.6f}; fails at 0.97 kappa_eq, holds at 1.03 kappa_eq")
    # (W_7) fails for kappa >= 3: the limit sigma -> 0 at u = 4/3 gives (205/54) e^(-4/3) > 1.
    assert 205 / 54 * np.exp(-4 / 3) > 1


def partitions(n: int, largest: int) -> Iterator[list[int]]:
    if n == 0:
        yield []
        return
    for part in range(min(n, largest), 0, -1):
        for rest in partitions(n - part, part):
            yield [part, *rest]


def clustered_critical_points(
    n: int, kappa: float, rng: np.random.Generator, starts: int
) -> list[tuple[Array, Array]]:
    """Critical points with coincident points, by root finding on each cyclic mass pattern."""
    found: dict[tuple[float, ...], tuple[Array, Array]] = {}
    for part in partitions(n, n):
        if len(part) < 2 or len(part) == n:
            continue
        for pattern in set(itertools.permutations(part)):
            if pattern[0] != max(pattern):
                continue
            mass = np.array(pattern, dtype=np.float64)

            def force(y: Array, mass: Array = mass) -> Array:
                x = np.concatenate([[0.0], y])
                return (psi(kappa, diffs(x)) * mass[None, :]).sum(axis=1)[1:]

            for _ in range(starts):
                start = np.sort(rng.uniform(0, 2 * np.pi, len(pattern) - 1))
                sol = root(force, start, tol=1e-13)
                x = np.concatenate([[0.0], sol.x]) % (2 * np.pi)
                if np.abs((psi(kappa, diffs(x)) * mass[None, :]).sum(axis=1)).max() > 1e-11 * kappa:
                    continue
                order = np.argsort(x)
                x, sorted_mass = x[order], mass[order]
                gaps = np.diff(np.concatenate([x, [x[0] + 2 * np.pi]]))
                if gaps.min() < 1e-6:
                    continue
                key = (*np.round(np.sort(gaps), 4).tolist(), *sorted(sorted_mass.tolist()))
                found.setdefault(key, (x, sorted_mass))
    return list(found.values())


def check_conjecture_c(rng: np.random.Generator) -> None:
    """Conjecture C, and the sharper form: the multiple site with the largest U has U'' < 0."""
    total = 0
    closest = -np.inf
    for n in [5, 6, 7]:
        for kappa in [0.05, 0.2, 0.5, 1.0, 2.0, 4.0, 8.0]:
            for x, mass in clustered_critical_points(n, kappa, rng, starts=12):
                d = diffs(x)
                upp = (k2(kappa, d) * mass[None, :]).sum(axis=1) / kappa
                u = (k0(kappa, d) * mass[None, :]).sum(axis=1)
                multiple = mass > 1
                assert upp[multiple].min() < 0, (n, kappa, x, mass)
                top = int(np.argmax(np.where(multiple, u, -np.inf)))
                assert upp[top] < 0, (n, kappa, x, mass)
                assert float((mass * upp).sum()) < 0
                closest = max(closest, float(upp[top]))
                total += 1
    print(f"Conjecture C: {total} clustered critical points (n = 5..7); the multiple site with the")
    print(f"  largest U has U'' < 0 at each; value closest to 0: {closest:.2e} |k''(0)|")


def main() -> None:
    rng = np.random.default_rng(20261209)
    check_hessian_identity(rng)
    check_window_identity(rng)
    check_k2_unimodal()
    check_rho_bounds()
    check_window_inequality()
    check_not_variation_diminishing(rng)
    check_explicit_minors()
    check_conjecture_c(rng)
    print("All checks passed.")


if __name__ == "__main__":
    main()
