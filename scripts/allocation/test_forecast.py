"""Control the batched replay against the frozen single tolerance implementation."""

import numpy as np
from forecast import TOLERANCES, forecasts, grid
from qkv.budget import estimate, measure


def test_threshold_sweep_matches_frozen_code() -> None:
    rng = np.random.default_rng(204)
    a, b = rng.normal(size=(4, 6)), rng.normal(size=(6, 8))
    u = np.array([[-1, -2, 0], [-3, -1, -2]])
    v = np.array([[-2, -2, -3, -4], [0, -1, -2, -3], [0, 0, -1, -2]])
    est = estimate(a, b, u, v, 2)
    rows = forecasts(a, b, u, v, 2)
    assert len(rows) == 7
    assert {r.tolerance for r in rows} == set(TOLERANCES)
    for r in rows:
        count, _, err = measure(a, b, u, v, 2, r.tolerance)
        assert r.observed == count and r.first_error == err
        assert r.predicted == est.bits(r.tolerance)
        assert r.sufficient >= count
        x = np.exp2(u.repeat(2, 0).repeat(2, 1).astype(float) - r.predicted)
        y = np.exp2(v.repeat(2, 0).repeat(2, 1).astype(float) - r.predicted)
        for actual in (r.at_prediction, r.with_guard):
            rounded = (np.rint(a / x) * x) @ (np.rint(b / y) * y)
            assert actual == float(np.linalg.norm(rounded - a @ b) / np.linalg.norm(a @ b))
            x /= 2
            y /= 2


def test_coverage_grid() -> None:
    assert len(grid("gpt2")) == 48 and len(grid("smol")) == 48
    assert "smol_wiki_32768_29_qkv" in grid("smol")
    assert "gpt2_play_24576_6_out" in grid("gpt2")


def test_guard_uses_only_predicted_information() -> None:
    from forecast import guard

    assert len(grid("gpt2", True)) == 24
    assert not grid("smol", True).intersection(grid("smol"))
    assert guard(0.039, 2, 0.01) == 1
    assert guard(0.037, 2, 0.01) == 0
