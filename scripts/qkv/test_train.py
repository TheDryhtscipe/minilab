"""Check the mathematical intervention on synthetic tensors, entirely offline."""

import torch
from torch import Tensor
from train import Model, project, tile8, windows


def test_dyadic_tiles_and_ties() -> None:
    a = torch.zeros(64, 64)
    a[0, :5] = torch.tensor([127, -126.5, 2.5, 3.5, 1.25])
    a[0, 32:34] = torch.tensor([127.25, 2.7])
    a[35, 0] = 0.125
    q = tile8(a)
    torch.testing.assert_close(q[0, :5], torch.tensor([127.0, -126, 2, 4, 1]))
    torch.testing.assert_close(q[0, 32:34], torch.tensor([128.0, 2]))
    assert q[35, 0] == 0.125 and q[32:, 32:].count_nonzero() == 0


def test_only_dx_uses_the_protected_operands() -> None:
    torch.default_generator.manual_seed(8)
    x = torch.randn(2, 32, 64, requires_grad=True)
    w = torch.randn(192, 64, requires_grad=True)
    g = torch.randn(2, 32, 192)
    flat = g.flatten(0, 1)
    low = tile8(flat) @ tile8(w)
    high = flat @ w
    assert (low - high).square().sum() > 1
    for protect in (False, True):
        y = project(x, w, protect)
        dx, dw = torch.autograd.grad(y, (x, w), g)
        torch.testing.assert_close(y.flatten(0, 1), tile8(x.flatten(0, 1)) @ tile8(w).T)
        torch.testing.assert_close(dx.flatten(0, 1), high if protect else low)
        torch.testing.assert_close(dw, tile8(flat).T @ tile8(x.flatten(0, 1)))


def test_matched_budget_and_localisation() -> None:
    torch.default_generator.manual_seed(77)
    model = Model()
    x = torch.randint(256, (2, 64))
    outputs: list[Tensor] = []
    grads: list[list[Tensor]] = []
    for route in ("low", "final", "earlier"):
        model.zero_grad()
        out = model(x, route)
        outputs.append(out.detach())
        out.square().mean().backward()
        gradients: list[Tensor] = []
        for block in model.layers:
            grad = block.qkv.weight.grad
            assert grad is not None
            gradients.append(grad.detach().clone())
        grads.append(gradients)
    assert torch.equal(outputs[0], outputs[1]) and torch.equal(outputs[0], outputs[2])
    assert not torch.equal(outputs[0], model(x, "fp32"))
    # The local weight gradient is unchanged. Earlier weight gradients change.
    assert [torch.equal(a, b) for a, b in zip(grads[0], grads[1], strict=True)] == [
        False,
        False,
        False,
        True,
    ]
    assert [torch.equal(a, b) for a, b in zip(grads[0], grads[2], strict=True)] == [
        False,
        False,
        True,
        True,
    ]


def test_windows_have_no_split_leakage() -> None:
    data = torch.arange(500000)
    x, y, vx, vy = windows(data, 7)
    assert x.shape == (1000, 8, 64) and vx.shape == (256, 64)
    assert y.max() < 450000 and vy.max() == 450000 + 16384
    assert vx.min() == 450000
    assert torch.equal(x + 1, y) and torch.equal(vx + 1, vy)
    assert torch.equal(x, windows(data, 7)[0]) and not torch.equal(x, windows(data, 8)[0])


def test_token_scales_cannot_read_the_future() -> None:
    x = torch.ones(1, 64, 32)
    x[0, 0, 0] = 0.01
    y = x.clone()
    y[0, 31, 0] = 4.0
    w = torch.eye(32)
    for protect in (True, False):
        assert project(x, w, protect)[0, 0, 0] != project(y, w, protect)[0, 0, 0]
        a = project(x, w, protect, True)
        b = project(y, w, protect, True)
        assert torch.equal(a[:, :31], b[:, :31])
        assert a[0, 0, 0] == 0.015625 and b[0, 31, 0] == 4.0


def test_smallest_tiles_keep_a_representable_step() -> None:
    x = torch.full((32, 32), 2.0**-144)
    assert torch.equal(tile8(x), x)
