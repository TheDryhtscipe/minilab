"""Capture held out GPT-Neo and Qwen2.5 projections using the existing gradient checks."""

import hashlib
import sys
from pathlib import Path
from typing import cast

import numpy as np
import torch
from allocation.traces import OFFSETS, Tape, grouped, names
from margin import STRESS_OFFSETS
from qkv.train import Backprop, loss
from torch import nn


def sites(key: str) -> dict[str, list[str]]:
    if key == "stress":
        return {"0_down": ["transformer.h.0.mlp.c_proj"]}
    if key == "qwen":
        return {f"{i}_{k}": v for i in (0, 12, 23) for k, v in names("smol", i).items()}
    if key != "neo":
        raise ValueError("Unknown checkpoint")
    layout: dict[str, list[str]] = {}
    for i in (0, 6, 11):
        base = f"transformer.h.{i}."
        layout[f"{i}_qkv"] = [base + f"attn.attention.{k}_proj" for k in "qkv"]
        layout[f"{i}_out"] = [base + "attn.attention.out_proj"]
        layout[f"{i}_up"] = [base + "mlp.c_fc"]
        layout[f"{i}_down"] = [base + "mlp.c_proj"]
    return layout


def hashes(folder: Path, expected: dict[str, str]) -> int:
    for file, value in expected.items():
        with (folder / file).open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != value:
                raise ValueError(f"Input mismatch for {file}")
    return len(expected)


def check(folder: Path, key: str) -> None:
    manifest = Path(__file__).with_name("inputs.sha256").read_text().splitlines()
    count = hashes(
        folder, {p: d for line in manifest for d, p in [line.split()] if p.startswith(key + "/")}
    )
    if count != {"neo": 5, "qwen": 4, "news": 2}[key]:
        raise ValueError("Incomplete manifest")


def capture(root: Path, base: Path, key: str) -> None:
    from precision.capture import FILES, Encoder, LocalLoader, wiki_text
    from transformers import AutoModelForCausalLM, AutoTokenizer

    stress = key == "stress"
    checkpoint = "neo" if stress else key
    check(root, checkpoint)
    hashes(base, {name: FILES[name] for name in ("shakespeare.txt", "wikitext.parquet")})
    model = (
        cast(LocalLoader[nn.Module], AutoModelForCausalLM)
        .from_pretrained(
            root / checkpoint,
            local_files_only=True,
            trust_remote_code=False,
            use_safetensors=True,
            dtype=torch.float32,
            attn_implementation="eager",
        )
        .eval()
    )
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        root / checkpoint, local_files_only=True, trust_remote_code=False
    )
    # Limit stored parameter derivatives to the measured matrices.
    model.requires_grad_(False)
    targets = sites(key)
    for paths in targets.values():
        for path in paths:
            model.get_submodule(path).get_parameter("weight").requires_grad_(True)
    dest = root / ("maps_" + key)
    dest.mkdir()
    for corpus, text in [
        ("play", (base / "shakespeare.txt").read_text()),
        ("wiki", wiki_text(base / "wikitext.parquet")),
    ]:
        if stress and corpus != "wiki":
            continue
        tokens = tok.encode(
            text[: 400000 if stress else 250000], add_special_tokens=False, verbose=False
        )
        for start in STRESS_OFFSETS if stress else OFFSETS:
            sample = torch.tensor(tokens[start : start + 257])[None]
            if sample.shape != (1, 257):
                raise ValueError("Incomplete prediction window")
            tapes = {
                name: [Tape(model.get_submodule(n), False) for n in paths]
                for name, paths in targets.items()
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
    capture(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
