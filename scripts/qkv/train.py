"""Matched offline byte transformer runs. Optional dependency torch 2.8 (CPU)."""

import csv
import hashlib
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import Protocol, cast

import torch
from torch import Tensor, nn
from torch.nn import functional as F

SHA = "86c4e6aa9db7c042ec79f339dcb96d42b0075e16b8fc2e86bf0ca57e2dc565ed"
ROUTES = ("fp32", "low", "final", "earlier")
STEPS = 1000
D = 64
T = 32


def tile8(x: Tensor, rows: int = T) -> Tensor:
    """Round each independent tile to decoded signed 8 bit values."""
    m, n = x.shape
    a = x.reshape(m // rows, rows, n // T, T)
    peak = a.abs().amax(dim=(1, 3), keepdim=True)
    frac, power = torch.frexp(peak)
    # frexp gives [1/2,1). Zero tiles can use any strictly positive unit.
    # FP32 has no positive unit below 2**-149.
    step = torch.exp2((power - 7 + (frac > 127 / 128)).clamp_min(-149).float())
    return ((a / step).round() * step).reshape(m, n)


# Narrow the partially typed torch 2.8 interfaces to the calls used here.
class Linalg(Protocol):
    def vector_norm(self, x: Tensor) -> Tensor: ...


class LayerInit(Protocol):
    def __init__(self) -> None: ...


class Apply(Protocol):
    def apply(self, x: Tensor, weight: Tensor, protect: bool, token: bool) -> Tensor: ...


class Backprop(Protocol):
    def backward(self) -> None: ...


class Optimiser(Protocol):
    def step(self) -> None: ...


class Saved(Protocol):
    protect: bool
    saved_tensors: tuple[Tensor, ...]

    def save_for_backward(self, *args: Tensor) -> None: ...


class Projection(torch.autograd.Function):
    @staticmethod
    def forward(ctx: Saved, x: Tensor, weight: Tensor, protect: bool, token: bool) -> Tensor:
        xq, wq = tile8(x, 1 if token else T), tile8(weight)
        ctx.save_for_backward(xq, weight if protect else wq)
        ctx.protect = protect
        return xq @ wq.T

    @staticmethod
    def backward(ctx: Saved, *grad_outputs: Tensor) -> tuple[Tensor, Tensor, None, None]:
        (g,) = grad_outputs
        xq, w = ctx.saved_tensors
        gq = tile8(g)
        return (g if ctx.protect else gq) @ w, gq.T @ xq, None, None


def project(x: Tensor, w: Tensor, protect: bool, token: bool = False) -> Tensor:
    y = cast(Apply, Projection).apply(x.flatten(0, 1), w, protect, token)
    return y.reshape(*x.shape[:2], -1)


def linear(layer: nn.Linear, x: Tensor, route: str, token: bool, protect: bool = False) -> Tensor:
    if route == "fp32":
        return F.linear(x, layer.weight)
    return project(x, layer.weight, protect, token)


class Block(nn.Module):
    def __init__(self, token: bool) -> None:
        cast(LayerInit, super()).__init__()
        self.token = token
        self.ln1 = nn.LayerNorm(D)
        self.ln2 = nn.LayerNorm(D)
        self.qkv = nn.Linear(D, 3 * D, bias=False)
        self.out = nn.Linear(D, D, bias=False)
        self.up = nn.Linear(D, D * 4, bias=False)
        self.down = nn.Linear(D * 4, D, bias=False)

    def run(self, x: Tensor, route: str, protect: bool, capture: list[Tensor] | None) -> Tensor:
        b, n, _ = x.shape
        h = linear(self.qkv, self.ln1(x), route, self.token, protect)
        if capture is not None:
            capture.append(h)
        q, k, v = h.reshape(b, n, 3, 2, D // 2).permute(2, 0, 3, 1, 4).unbind()
        a = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        x = x + linear(self.out, a.transpose(1, 2).reshape(b, n, D), route, self.token)
        return x + linear(
            self.down, F.gelu(linear(self.up, self.ln2(x), route, self.token)), route, self.token
        )


class Model(nn.Module):
    def __init__(self, token: bool = False) -> None:
        cast(LayerInit, super()).__init__()
        self.tokens = nn.Embedding(256, D)
        self.positions = nn.Embedding(64, D)
        self.layers = tuple(Block(token) for _ in range(4))
        self.blocks = nn.ModuleList(self.layers)
        self.norm = nn.LayerNorm(D)
        self.head = nn.Linear(D, 256, bias=False)

    def forward(self, tokens: Tensor, route: str, capture: list[Tensor] | None = None) -> Tensor:
        if route not in ROUTES:
            raise ValueError("Unknown precision policy")
        x = self.tokens(tokens) + self.positions.weight[: tokens.size(1)]
        target = {"final": 3, "earlier": 2}.get(route)
        for i, layer in enumerate(self.layers):
            x = layer.run(x, route, i == target, capture)
        return self.head(self.norm(x))


def windows(data: Tensor, seed: int) -> tuple[Tensor, Tensor, Tensor, Tensor]:
    split = data.numel() * 9 // 10
    starts = torch.randint(
        split - 64, (STEPS, 8, 1), generator=torch.Generator().manual_seed(10000 + seed)
    )
    train = data[starts + torch.arange(65)]
    val = data[split : split + 16385]
    return train[:, :, :64], train[:, :, 1:], val[:-1].reshape(-1, 64), val[1:].reshape(-1, 64)


def digest(tensors: Iterable[Tensor]) -> str:
    h = hashlib.sha256()
    for t in tensors:
        h.update(t.detach().contiguous().numpy().tobytes())
    return h.hexdigest()


def loss(logits: Tensor, labels: Tensor) -> Tensor:
    return F.cross_entropy(logits.flatten(0, 1), labels.flatten())


def validation(model: Model, x: Tensor, y: Tensor, route: str) -> float:
    with torch.no_grad():
        return (
            sum(loss(model(x[i : i + 16], route), y[i : i + 16]).item() for i in range(0, 256, 16))
            / 16
        )


def diagnose(model: Model, x: Tensor, y: Tensor) -> list[float]:
    """Use identical FP32 arithmetic to probe the local operand errors at each depth."""
    outputs: list[Tensor] = []
    ce = loss(model(x[:8], "fp32", outputs), y[:8])
    grads = torch.autograd.grad(ce, outputs)
    result: list[float] = []
    for b, g in zip(model.layers, grads, strict=True):
        w = b.qkv.weight.detach()
        a = g.flatten(0, 1)
        ref = a @ w
        result.append(
            (
                cast(Linalg, torch.linalg).vector_norm(tile8(a) @ tile8(w) - ref)
                / cast(Linalg, torch.linalg).vector_norm(ref)
            ).item()
        )
    return result


def run(data: Tensor, seed: int, route: str, dest: Path, token: bool) -> None:
    torch.default_generator.manual_seed(seed)
    model = Model(token)
    opt = torch.optim.AdamW(model.parameters(), lr=0.001, betas=(0.9, 0.95), weight_decay=0.1)
    x, y, vx, vy = windows(data, seed)
    fixed = [seed, route, digest(model.parameters()), digest([x, y]), digest([vx, vy])]
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "seed",
                "route",
                "init",
                "train",
                "val",
                "step",
                "ce",
                "native",
                "dx0",
                "dx1",
                "dx2",
                "dx3",
                "weights",
            ]
        )
        for step in range(STEPS + 1):
            if step % 250 == 0:
                ce = validation(model, vx, vy, "fp32")
                native = validation(model, vx, vy, route) if route != "fp32" else ce
                dx = diagnose(model, vx, vy)
                out.writerow([*fixed, step, ce, native, *dx, digest(model.parameters())])
                f.flush()
                print(seed, route, step, ce, flush=True)
            if step == STEPS:
                break
            opt.zero_grad(set_to_none=True)
            cast(Backprop, loss(model(x[step], route), y[step])).backward()
            nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
            cast(Optimiser, opt).step()


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    corpus = Path(sys.argv[1]).read_bytes()
    if hashlib.sha256(corpus).hexdigest() != SHA:
        raise ValueError("Corpus digest mismatch")
    seed = int(sys.argv[3])
    data = torch.tensor(list(corpus), dtype=torch.long)
    token = sys.argv[4:] == ["token"]
    if sys.argv[4:] and not token:
        raise ValueError("Expected token or no fourth argument")
    for route in ROUTES[1:] if token else ROUTES:
        run(data, seed, route, Path(sys.argv[2]) / f"{seed}_{route}.csv", token)
