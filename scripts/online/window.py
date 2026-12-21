"""Save derivatives from additional token windows. Load only pinned local files."""

import sys
from pathlib import Path
from typing import cast

import numpy as np
import torch
from allocation.traces import WEIGHTS, Tape, grouped, names
from fresh import LAST, OFFSETS
from precision.capture import FILES, Encoder, LocalLoader, wiki_text
from qkv.train import Backprop, loss
from torch import nn
from transfer.collect import hashes
from transformers import AutoModelForCausalLM, AutoTokenizer


def capture(base: Path, old: Path, dest: Path, key: str) -> None:
    last = LAST[key]
    smol = key == "smol"
    root = old if smol else base
    hashes(base, {n: FILES[n] for n in ("shakespeare.txt", "wikitext.parquet")})
    path = f"{key}/model.safetensors"
    hashes(root, {path: WEIGHTS[key] if smol else FILES[path]})
    model = (
        cast(LocalLoader[nn.Module], AutoModelForCausalLM)
        .from_pretrained(
            root / key,
            local_files_only=True,
            use_safetensors=True,
            trust_remote_code=False,
            dtype=torch.float32,
            attn_implementation="eager",
        )
        .eval()
    )
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        root / key, local_files_only=True, trust_remote_code=False
    )
    layers: dict[str, list[str]] = {}
    for i in (last - 1, last):
        prefix = f"gpt_neox.layers.{i}."
        for proj, suffix in (("up", "mlp.dense_h_to_4h"), ("qkv", "attention.query_key_value")):
            layers[f"{i}_{proj}"] = names(key, i)[proj] if smol else [prefix + suffix]
    for corpus, text in (
        ("wiki", wiki_text(base / "wikitext.parquet")),
        ("play", (base / "shakespeare.txt").read_text()),
    ):
        tokens = tok.encode(text[:250000], add_special_tokens=False, verbose=False)
        for start in OFFSETS:
            sample = torch.tensor(tokens[start : start + 257])[None]
            if sample.shape != (1, 257):
                raise ValueError("Incomplete window")
            tapes = {
                label: [Tape(model.get_submodule(n), False) for n in paths]
                for label, paths in layers.items()
            }
            model.zero_grad(set_to_none=True)
            ce = loss(model(sample[:, :-1], use_cache=False).logits, sample[:, 1:])
            cast(Backprop, ce).backward()
            for label, tape in tapes.items():
                x, w, g = grouped(tape)
                with (dest / f"{key}_{corpus}_{start}_{label}.npz").open("xb") as out:
                    np.savez(out, x=x.numpy(), w=w.numpy(), g=g.numpy())
            print(key, corpus, start, ce.item(), flush=True)


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    capture(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4])
