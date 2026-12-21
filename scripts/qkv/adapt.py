"""Secondary comparison on the local Pythia 14M weights used in the frozen replay."""

import csv
import hashlib
import sys
from pathlib import Path
from typing import cast

import torch
from torch import Tensor, nn
from train import ROUTES, Backprop, LayerInit, Linalg, Optimiser, digest, loss, project, tile8

QKV = "attention.query_key_value"
PROJECTIONS = (QKV, "attention.dense", "mlp.dense_h_to_4h", "mlp.dense_4h_to_h")


def policy(route: str) -> dict[str, str]:
    if route not in ROUTES:
        raise ValueError("Unknown policy")
    target = {"final": 5, "earlier": 4}.get(route)
    modes: dict[str, str] = {}
    for i in range(6):
        for proj in PROJECTIONS:
            name = f"gpt_neox.layers.{i}.{proj}"
            modes[name] = (
                "fp32" if route == "fp32" else ("protect" if proj == QKV and i == target else "low")
            )
    return modes


class Routed(nn.Module):
    def __init__(self, layer: nn.Linear, mode: str) -> None:
        cast(LayerInit, super()).__init__()
        self.layer = layer
        self.token = False
        self.mode = mode
        self.tape: list[Tensor] | None = None

    def forward(self, x: Tensor) -> Tensor:
        if self.mode == "fp32":
            y = self.layer(x)
        else:
            y = project(x, self.layer.weight, self.mode == "protect", self.token)
            # All four Pythia 14M projections have a bias.
            y = y + self.layer.bias
        if self.tape is not None:
            self.tape.append(y)
        return y


def route_layers(model: nn.Module) -> dict[str, Routed]:
    layers: dict[str, Routed] = {}
    for name, mode in policy("fp32").items():
        base = model.get_submodule(name)
        assert isinstance(base, nn.Linear)
        layers[name] = Routed(base, mode)
        model.set_submodule(name, layers[name])
    return layers


def ce(model: nn.Module, pairs: Tensor) -> Tensor:
    return loss(model(pairs[:, :-1], use_cache=False).logits, pairs[:, 1:])


def validate(model: nn.Module, val: Tensor) -> float:
    with torch.no_grad():
        return sum(ce(model, val[i : i + 2]).item() for i in range(0, 16, 2)) / 8


def probe(model: nn.Module, layers: dict[str, Routed], val: Tensor) -> list[float]:
    outputs: list[Tensor] = []
    targets = [block for name, block in layers.items() if name.endswith(QKV)]
    for block in targets:
        block.tape = outputs
    value = ce(model, val[:2])
    grads = torch.autograd.grad(value, outputs)
    scores: list[float] = []
    norm = cast(Linalg, torch.linalg).vector_norm
    for b, grad in zip(targets, grads, strict=True):
        b.tape = None
        g, w = grad.flatten(0, 1), b.layer.weight.detach()
        ref = g @ w
        scores.append((norm(tile8(g) @ tile8(w) - ref) / norm(ref)).item())
    return scores


def run(root: Path, dest: Path, seed: int, token: bool) -> None:
    from precision.capture import FILES, Encoder, LocalLoader
    from transformers import AutoTokenizer, GPTNeoXForCausalLM

    folder = root / "14"
    for name, d in {
        "14/model.safetensors": FILES["14/model.safetensors"],
        "shakespeare.txt": FILES["shakespeare.txt"],
        "14/config.json": "f97f966a66c444890ed461fff2a51eefb15d74303df05b948124719f199b0b17",
        "14/tokenizer.json": "870f4e2baa6b683221fa52004d5d6f40ab8c9d31961617304b78c910c2c3caf2",
        "14/tokenizer_config.json": (
            "eee017c5bd133137f45907bd0a6e781e2ccd1a533734b7ed2a2f2f4446659809"
        ),
        "14/special_tokens_map.json": (
            "10b8c8852c1e1f70b54d9aff61728408c28971c0e97a6c5a7b2debbd1d3e9c0c"
        ),
    }.items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != d:
            raise ValueError(f"Unexpected data in {name}")
    tokenizer = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        folder, local_files_only=True, trust_remote_code=False
    )
    data = (root / "shakespeare.txt").read_bytes()
    k = 9 * len(data) // 10
    train, held = (
        torch.tensor(tokenizer.encode(s.decode(), add_special_tokens=False, verbose=False))
        for s in (data[:k], data[k:])
    )
    starts = torch.randint(
        len(train) - 64, (64, 2, 1), generator=torch.Generator().manual_seed(seed)
    )
    pairs = train[starts + torch.arange(65)]
    val = held[torch.arange(16)[:, None] * 64 + torch.arange(65)]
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
                "dx0",
                "dx1",
                "dx2",
                "dx3",
                "dx4",
                "dx5",
                "weights",
            ]
        )
        for route in ROUTES[1:] if token else ROUTES:
            torch.default_generator.manual_seed(seed)
            model = (
                cast(LocalLoader[GPTNeoXForCausalLM], GPTNeoXForCausalLM)
                .from_pretrained(
                    folder,
                    local_files_only=True,
                    use_safetensors=True,
                    dtype=torch.float32,
                    attn_implementation="eager",
                )
                .train()
            )
            layers = route_layers(model)
            for wrapper in layers.values():
                wrapper.token = token
            opt = torch.optim.AdamW(
                model.parameters(), lr=0.0001, betas=(0.9, 0.95), weight_decay=0.1
            )
            fixed = [seed, route, digest(model.parameters()), digest([pairs]), digest([val])]
            for step in (0, 64):
                if step:
                    for name, mode in policy(route).items():
                        layers[name].mode = mode
                    for batch in pairs:
                        opt.zero_grad(set_to_none=True)
                        cast(Backprop, ce(model, batch)).backward()
                        nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
                        cast(Optimiser, opt).step()
                    for layer in layers.values():
                        layer.mode = "fp32"
                score = validate(model, val)
                out.writerow(
                    [*fixed, step, score, *probe(model, layers, val), digest(model.parameters())]
                )
                f.flush()
                print(seed, route, step, score, flush=True)


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    token = sys.argv[4:] == ["token"]
    if sys.argv[4:] and not token:
        raise ValueError("Expected token or no fourth argument")
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), token)
