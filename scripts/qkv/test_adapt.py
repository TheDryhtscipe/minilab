"""Synthetic checks for routing the pretrained projections, including their biases."""

import torch
from adapt import Routed, policy
from torch import nn
from train import ROUTES, tile8


def test_full_budget_and_locations() -> None:
    for route, target in zip(ROUTES, [None, None, 5, 4], strict=True):
        modes = policy(route)
        assert len(modes) == 24
        assert sum(v == "fp32" for v in modes.values()) == (24 if route == "fp32" else 0)
        assert [k for k, v in modes.items() if v == "protect"] == (
            [] if target is None else [f"gpt_neox.layers.{target}.attention.query_key_value"]
        )


def test_preserve_bias_and_weight_gradients() -> None:
    x = torch.randn(2, 32, 32, requires_grad=True)
    layer = nn.Linear(32, 96)
    assert layer.bias is not None
    g = torch.randn(2, 32, 96)
    wrapped = Routed(layer, "protect")
    assert list(wrapped.parameters()) == list(layer.parameters())
    y = wrapped(x)
    torch.testing.assert_close(
        y.flatten(0, 1), tile8(x.flatten(0, 1)) @ tile8(layer.weight).T + layer.bias
    )
    dx, dw, db = torch.autograd.grad(y, (x, layer.weight, layer.bias), g)
    torch.testing.assert_close(dx, g @ layer.weight)
    torch.testing.assert_close(dw, tile8(g.flatten(0, 1)).T @ tile8(x.flatten(0, 1)))
    torch.testing.assert_close(db, g.sum(dim=(0, 1)))
