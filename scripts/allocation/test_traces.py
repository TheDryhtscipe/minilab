"""Synthetic projection captures for the held out models."""

import torch
from torch import nn
from traces import Tape, grouped, names


def test_fused_gradient_and_layout() -> None:
    x = torch.randn(1, 32, 32, requires_grad=True)
    layers = [nn.Linear(32, n) for n in (64, 32, 32)]
    tapes = [Tape(layer, False) for layer in layers]
    out = torch.cat([m(x) for m in layers], dim=2)
    (dx,) = torch.autograd.grad(out.square().sum(), (x,), retain_graph=True)
    # autograd.grad already filled the retained intermediate gradients once.
    for tape in tapes:
        tape.out.grad = None
    torch.autograd.backward(out.square().sum())
    a, b, g = grouped(tapes)
    torch.testing.assert_close(a, x.detach().flatten(0, 1))
    torch.testing.assert_close(b, torch.cat([m.weight for m in layers]).T)
    torch.testing.assert_close(g @ b.T, dx.flatten(0, 1))
    assert len(names("smol", 0)["qkv"]) == 3 and len(names("gpt2", 11)["qkv"]) == 1


class InputFirst(nn.Module):
    weight: nn.Parameter

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return x @ self.weight


def test_input_first_weight_orientation() -> None:
    layer = InputFirst()
    layer.weight = nn.Parameter(torch.randn(32, 96))
    tape = Tape(layer, True)
    x = torch.randn(1, 32, 32, requires_grad=True)
    y = layer(x)
    torch.autograd.backward(y.square().sum())
    _, w, g = grouped([tape])
    assert x.grad is not None and w.shape == (32, 96)
    torch.testing.assert_close(g @ w.T, x.grad.flatten(0, 1))
