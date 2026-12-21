"""Check the new replication grid and gradient adjustment on a known product."""

import numpy as np
import pytest


def test_new_cases_and_blocks() -> None:
    from fresh import cases
    from panel import products

    grid = cases()
    assert len(grid) == 64
    assert not grid.intersection(products())
    assert "14_wiki_28672_4_qkv" in grid
    assert "160_play_20480_11_up" in grid
    assert "smol_wiki_20480_28_up" in grid
    assert "70_play_28672_5_qkv" in grid


def test_grid_aligned_weights() -> None:
    from panel import measure
    from small import predict

    w = np.eye(32)
    g = np.eye(32) * 0.01
    g[0, 0] = 1
    u = s = np.zeros((1, 1), dtype=np.int64)
    row = measure(g, w.T, u, s, "e4m3", 32)[1]
    answer, inside = predict(g, w, u, s, "e4m3", row.rms, row.lattice)
    # All weights have exactly zero error. The 31 small entries use g squared.
    expected = np.sqrt((31 * 0.01**2 + 2**-10 / 12) / (1 + 31 * 0.01**2))
    assert answer == pytest.approx(expected)
    assert inside == 1023 / 1024
    with pytest.raises(ValueError, match="correction"):
        predict(g, w, u, s, "e4m3", row.rms, 2 * row.lattice)
