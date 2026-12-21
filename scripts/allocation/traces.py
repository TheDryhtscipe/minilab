"""Extract true next token derivative maps from two pinned local checkpoints."""

import hashlib
import sys
from pathlib import Path
from typing import cast

import numpy as np
import torch
from qkv.train import Backprop, loss
from torch import Tensor, nn

WEIGHTS = {
    "gpt2": "248dfc3911869ec493c76e65bf2fcf7f615828b0254c12b473182f0f81d3a707",
    "smol": "80521b40281d6ce74e35c9282c22539e75aa0ac8578892b2a59955ef78d55da1",
}
BLOCKS = {"gpt2": (0, 6, 11), "smol": (0, 15, 29)}
OFFSETS = (24576, 32768)


def names(model: str, i: int) -> dict[str, list[str]]:
    if model == "gpt2":
        parent = f"transformer.h.{i}."
        return {
            key: [parent + suffix]
            for key, suffix in (
                ("qkv", "attn.c_attn"),
                ("out", "attn.c_proj"),
                ("up", "mlp.c_fc"),
                ("down", "mlp.c_proj"),
            )
        }
    if model != "smol":
        raise ValueError("Unknown model")
    parent = f"model.layers.{i}."
    return {
        "qkv": [parent + f"self_attn.{k}_proj" for k in "qkv"],
        "out": [parent + "self_attn.o_proj"],
        "up": [parent + "mlp.up_proj"],
        "down": [parent + "mlp.down_proj"],
    }


class Tape:
    def __init__(self, module: nn.Module, input_first: bool) -> None:
        self.weight = module.get_parameter("weight")
        self.input_first = input_first
        self.handle = module.register_forward_hook(self.record)

    def record(self, module: nn.Module, inputs: tuple[Tensor, ...], out: Tensor) -> None:
        self.source = inputs[0].detach().reshape(-1, inputs[0].shape[-1])
        self.out = out
        out.retain_grad()

    def collect(self) -> tuple[Tensor, Tensor, Tensor]:
        self.handle.remove()
        assert self.out.grad is not None and self.weight.grad is not None
        g = self.out.grad.reshape(-1, self.out.shape[-1])
        w, dw = self.weight.detach(), self.weight.grad
        if not self.input_first:
            w, dw = w.T, dw.T
        torch.testing.assert_close(self.source.T @ g, dw, rtol=1e-4, atol=2e-6)
        del self.out
        return self.source, w, g


def grouped(tapes: list[Tape]) -> tuple[Tensor, Tensor, Tensor]:
    values = [t.collect() for t in tapes]
    x = values[0][0]
    if not all(torch.equal(a, x) for a, _, _ in values):
        raise ValueError("Projections lack a common input")
    return (
        x,
        torch.cat([b for _, b, _ in values], dim=1),
        torch.cat([g for _, _, g in values], dim=1),
    )


def capture(root: Path, corpora: Path, key: str, extra: bool = False) -> None:
    from precision.capture import FILES, Encoder, LocalLoader, wiki_text
    from transformers import AutoModelForCausalLM, AutoTokenizer

    folder = root / key
    for path, checksum in [
        (folder / "model.safetensors", WEIGHTS[key]),
        (corpora / "shakespeare.txt", FILES["shakespeare.txt"]),
        (corpora / "wikitext.parquet", FILES["wikitext.parquet"]),
    ]:
        with path.open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != checksum:
                raise ValueError(f"Input mismatch for {path}")
    model = (
        cast(LocalLoader[nn.Module], AutoModelForCausalLM)
        .from_pretrained(
            folder,
            local_files_only=True,
            trust_remote_code=False,
            use_safetensors=True,
            dtype=torch.float32,
            attn_implementation="eager",
        )
        .eval()
    )
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        folder, local_files_only=True, trust_remote_code=False
    )
    dest = root / (("extra_" if extra else "maps_") + key)
    dest.mkdir()
    for corpus, text in [
        ("play", (corpora / "shakespeare.txt").read_text()),
        ("wiki", wiki_text(corpora / "wikitext.parquet")),
    ]:
        tokens = tok.encode(text[:250000], add_special_tokens=False, verbose=False)
        for start in (40960,) if extra else OFFSETS:
            sample = torch.tensor(tokens[start : start + 257])[None]
            if sample.shape != (1, 257):
                raise ValueError("Missing complete window")
            tapes = {
                f"{i}_{part}": [Tape(model.get_submodule(n), key == "gpt2") for n in modules]
                for i in BLOCKS[key]
                for part, modules in names(key, i).items()
            }
            model.zero_grad(set_to_none=True)
            ce = loss(model(sample[:, :-1], use_cache=False).logits, sample[:, 1:])
            cast(Backprop, ce).backward()
            for name, group in tapes.items():
                x, w, g = grouped(group)
                np.savez(
                    dest / f"{key}_{corpus}_{start}_{name}.npz",
                    x=x.numpy(),
                    w=w.numpy(),
                    g=g.numpy(),
                )
            print(key, corpus, start, ce.item(), len(tapes), flush=True)


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    if sys.argv[4:] not in ([], ["extra"]):
        raise ValueError("Expected extra or no fourth argument")
    capture(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], bool(sys.argv[4:]))
