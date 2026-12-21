"""Unit checks for nested source panels and the orientation of all three scores."""

import torch
from source import panels, sensitivity


def test_panels_are_disjoint_and_replayable() -> None:
    x = torch.arange(150000)
    y = torch.arange(200000, 300000)
    seen: set[int] = set()
    for seed in range(41, 49):
        warm, train, probe = panels(x, y, seed)
        assert warm.shape == (16, 2, 65) and train.shape == probe.shape == (2, 8, 2, 65)
        assert train.max() < 150000 and probe.min() >= 200000
        assert torch.equal(panels(x, y, seed)[1], train)
        for a in (warm, train, probe):
            assert torch.equal(a[..., 1:], a[..., :-1] + 1)
            vals = {int(n.item()) for n in a.flatten()}
            assert len(vals) == a.numel() and not seen.intersection(vals)
            seen.update(vals)


def test_improvement_points_up_and_effect_can_be_negative() -> None:
    row = sensitivity([0.5, 0.4], 2.0, 5.0, [1.0, 3.0], [5.5, 4.5])
    assert row["local"] == [0.5, 0.4]
    assert row["update"] == [0.5, -0.5]
    assert row["loss"] == [-0.5, 0.5]
