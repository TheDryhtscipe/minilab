"""Collect local frozen Pythia linear maps and true next-token gradients. No updates."""

import hashlib
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import Protocol, cast

import numpy as np
import pyarrow.parquet as pq
import torch
from numpy.typing import NDArray
from torch import Tensor, nn
from transformers import AutoTokenizer, GPTNeoXForCausalLM

type Matrix = NDArray[np.float32]
FILES = {
    "160/model.safetensors": "29d2e457a664e41c12c735f20a36dc0956a665f614a54ce5db21a32e75965270",
    "14/model.safetensors": "116a02532db461f91386a5b20f942ff2c8d4de7341e21b55caafc3d7b25f49a1",
    "70/model.safetensors": "ebfa4e2f18696ebd83716a0d39fe2c025f2ff8483f72a83ca59c475692fc9d15",
    "wikitext.parquet": "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
    "shakespeare.txt": "86c4e6aa9db7c042ec79f339dcb96d42b0075e16b8fc2e86bf0ca57e2dc565ed",
}


class LocalLoader[T](Protocol):
    def from_pretrained(self, folder: Path, **options: object) -> T: ...


class Encoder(Protocol):
    def encode(self, text: str, *, add_special_tokens: bool, verbose: bool) -> list[int]: ...


class Tape:
    def __init__(self, layer: nn.Linear) -> None:
        self.layer = layer
        self.handle = layer.register_forward_hook(self.record)
        self.x: list[Matrix] = []
        self.g: list[Matrix] = []

    def record(self, module: nn.Module, inputs: tuple[Tensor, ...], out: Tensor) -> None:
        self.source = inputs[0].detach().flatten(0, 1)
        self.out = out
        out.retain_grad()

    def save(self) -> None:
        """Validate both the orientation and the gradient against the actual weight derivative."""
        assert self.out.grad is not None and self.layer.weight.grad is not None
        g = self.out.grad.flatten(0, 1)
        torch.testing.assert_close(g.T @ self.source, self.layer.weight.grad, rtol=1e-4, atol=2e-6)
        self.x.append(self.source.numpy().copy())
        self.g.append(g.numpy().copy())
        del self.out

    def arrays(self) -> tuple[Matrix, Matrix, Matrix]:
        self.handle.remove()
        return np.concatenate(self.x), self.layer.weight.detach().T.numpy(), np.concatenate(self.g)


def wiki_text(path: Path) -> str:
    with pq.ParquetFile(path) as source:
        values: Sequence[object] = source.read(columns=["text"])["text"].to_pylist()
    lines: list[str] = []
    for value in values:
        if not isinstance(value, str):
            raise ValueError("Expected a text column without nulls")
        lines.append(value)
    return "".join(lines)


def capture(root: Path, size: str) -> None:
    for path, digest in FILES.items():
        if "/" not in path or path.startswith(size + "/"):
            with (root / path).open("rb") as f:
                if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                    raise ValueError(f"Unexpected input {path}")
    folder = root / size
    model = (
        cast(LocalLoader[GPTNeoXForCausalLM], GPTNeoXForCausalLM)
        .from_pretrained(
            folder,
            local_files_only=True,
            use_safetensors=True,
            dtype=torch.float32,
            attn_implementation="eager",
        )
        .eval()
    )
    tokenizer = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        folder, local_files_only=True, trust_remote_code=False
    )
    dest = root / ("holdout" if size == "160" else "data")
    dest.mkdir(exist_ok=True)
    texts = {
        "wiki": wiki_text(root / "wikitext.parquet"),
        "play": (root / "shakespeare.txt").read_text(),
    }
    for name, text in texts.items():
        ids = tokenizer.encode(
            text[: 200000 if size == "160" else 100000], add_special_tokens=False, verbose=False
        )
        windows = [(0, 1), (8192, 1)] + ([(1024, 16)] if name == "wiki" else [])
        if size == "160":
            windows = [(12288, 1), (16384, 1)]
        for offset, count in windows:
            tapes: dict[str, Tape] = {}
            layers_to_read = [0, 5, 11] if size == "160" else [0, 2, 5]
            for i in layers_to_read if count == 1 else [2]:
                layers = {
                    "out": "attention.dense",
                    "up": "mlp.dense_h_to_4h",
                    "down": "mlp.dense_4h_to_h",
                    "qkv": "attention.query_key_value",
                }
                for proj, path in layers.items():
                    if count == 1 or proj == "out":
                        linear = model.get_submodule(f"gpt_neox.layers.{i}.{path}")
                        assert isinstance(linear, nn.Linear)
                        tapes[f"{i}_{proj}"] = Tape(linear)
            losses: list[float] = []
            for start in range(offset, offset + 256 * count, 256):
                tokens = torch.tensor(ids[start : start + 257])[None]
                assert tokens.shape == (1, 257)
                model.zero_grad(set_to_none=True)
                logits = model(tokens[:, :-1], use_cache=False).logits[0]
                loss = nn.functional.cross_entropy(logits, tokens[0, 1:])
                torch.autograd.backward(loss / count)
                losses.append(loss.item())
                for t in tapes.values():
                    t.save()
                del logits, loss
            prefix = f"{size}_{name}_{offset}"
            for key, tape in tapes.items():
                x, w, g = tape.arrays()
                np.savez(dest / f"{prefix}_{key}.npz", x=x, w=w, g=g)
            print(prefix, count, float(np.mean(losses)), len(tapes), flush=True)


if __name__ == "__main__":
    capture(Path(sys.argv[1]), sys.argv[2])
