"""Monte Carlo top-eigenvalue variance and standard error for K_n and K_n minus a matching.

Run: uv run --no-project --with numpy python mcbig.py
"""

from __future__ import annotations

from multiprocessing import Pool

import numpy as np
import numpy.typing as npt


def job(a: tuple[str, int, int]) -> tuple[str, int, npt.NDArray[np.float64]]:
    name, n, seed = a
    rng = np.random.default_rng(seed)
    A = 1 - np.eye(n)
    if name == "PM":
        for i in range(0, n, 2):
            A[i, i + 1] = A[i + 1, i] = 0
    out = []
    for _ in range(25):
        S = rng.choice([-1.0, 1.0], size=(2000, n, n))
        S = np.triu(S, 1)
        S = (S + S.transpose(0, 2, 1)) * A
        out.append(np.linalg.eigvalsh(S)[:, -1])
    return name, n, np.concatenate(out)


if __name__ == "__main__":
    jobs = [
        (nm, n, 1000 * n + k + (7 if nm == "PM" else 0))
        for nm in ["K", "PM"]
        for n in [20, 24, 28, 32, 40]
        for k in range(4)
    ]
    with Pool(14) as P:
        R = P.map(job, jobs)
    agg = {}
    for nm, n, arr in R:
        agg.setdefault((nm, n), []).append(arr)
    for k, v in sorted(agg.items()):
        lam = np.concatenate(v)
        N = len(lam)
        var = lam.var(ddof=1)
        # SE of sample variance via fourth central moment
        m4 = ((lam - lam.mean()) ** 4).mean()
        se = np.sqrt((m4 - var**2) / N)
        print(k, N, round(var, 4), "+-", round(se, 4))
