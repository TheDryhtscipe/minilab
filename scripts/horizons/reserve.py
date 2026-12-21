"""Collect a new sequence of windows without modifying earlier capture grids."""

import sys
from pathlib import Path
from typing import cast

import numpy as np
import torch
from allocation.traces import Tape, grouped
from forecast_check import offsets
from qkv.train import Backprop, loss
from torch import nn
from transfer.collect import check, hashes, sites


def capture(base: Path, root: Path, dest: Path) -> None:
    from precision.capture import FILES, Encoder, LocalLoader, wiki_text
    from transformers import AutoModelForCausalLM, AutoTokenizer

    check(root, "neo")
    hashes(base, {"wikitext.parquet": FILES["wikitext.parquet"]})
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        root / "neo", local_files_only=True, trust_remote_code=False
    )
    tokens = tok.encode(
        wiki_text(base / "wikitext.parquet")[:600000], add_special_tokens=False, verbose=False
    )
    model = (
        cast(LocalLoader[nn.Module], AutoModelForCausalLM)
        .from_pretrained(
            root / "neo",
            local_files_only=True,
            trust_remote_code=False,
            use_safetensors=True,
            dtype=torch.float32,
            attn_implementation="eager",
        )
        .eval()
    )
    model.requires_grad_(False)
    site = model.get_submodule(sites("stress")["0_down"][0])
    site.get_parameter("weight").requires_grad_(True)
    dest.mkdir()
    for j in offsets():
        sample = torch.tensor(tokens[j : j + 257])[None]
        if sample.shape != (1, 257):
            raise ValueError("Missing tokens")
        model.zero_grad(set_to_none=True)
        tape = Tape(site, False)
        ce = loss(model(sample[:, :-1], use_cache=False).logits, sample[:, 1:])
        cast(Backprop, ce).backward()
        x, w, g = grouped([tape])
        np.savez(dest / f"{j}.npz", x=x.numpy(), w=w.numpy(), g=g.numpy())
        print(j, flush=True)


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    capture(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
