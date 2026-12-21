"""Test the location and size of the additional validation slice."""

import torch
from repeat import extra_windows, random_schedule


def test_holdout_and_random_control() -> None:
    w = extra_windows(torch.arange(10000))
    assert w.shape == (64, 65)
    assert int(w.min()) == 4096 and int(w.max()) == 8192
    assert torch.equal(w[:, :-1].reshape(-1), torch.arange(4096, 8192))
    r = random_schedule(31)
    assert len(r) == 4 and min(r) >= 0 and max(r) < 6
    assert r == random_schedule(31) and r != random_schedule(32)
