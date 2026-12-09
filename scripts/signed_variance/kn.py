"""Monte Carlo variance of the largest eigenvalue of random signed K_n against 1.6077 n^(-1/3).

Run: uv run --no-project --with numpy python kn.py
"""

import numpy as np

rng = np.random.default_rng(1)
for n in [4, 5, 6, 8, 10, 12, 16, 20, 30, 50, 100, 200]:
    N = 40000 if n <= 50 else 8000
    eigs = []
    for _ in range(0, N, 2000):
        S = rng.choice([-1.0, 1.0], size=(2000, n, n))
        S = np.triu(S, 1)
        S = S + S.transpose(0, 2, 1)
        eigs.append(np.linalg.eigvalsh(S)[:, -1])
    lam = np.concatenate(eigs)
    print(n, round(lam.var(), 4), round(1.6077 * n ** (-1 / 3), 3))
