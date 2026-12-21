"""Transfer the location of a precision exception to AG News classification."""

import csv
import random
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import cast

import numpy as np
import torch
from allocation.policy import FULL, LOW, Branch, load_inputs
from collect import check
from qkv.train import Backprop, Optimiser, digest
from torch import Tensor, nn
from torch.nn import functional as F

type Item = tuple[tuple[int, ...], int]
type Batch = tuple[Tensor, Tensor, Tensor]


def select(
    tokens: list[tuple[int, ...]], labels: list[int], quota: int, used: set[tuple[int, ...]]
) -> list[Item]:
    counts = dict.fromkeys(set(labels), 0)
    out: list[Item] = []
    for ids, y in zip(tokens, labels, strict=True):
        prefix = ids[:32]
        if not prefix or prefix in used or counts[y] == quota:
            continue
        used.add(prefix)
        counts[y] += 1
        out.append((prefix, y))
    if not counts or min(counts.values()) < quota:
        raise ValueError("Label quota could not be filled")
    return out


def pack(items: list[Item]) -> Batch:
    lengths = torch.tensor([len(ids) for ids, _ in items])
    x = torch.tensor([list(ids) + [0] * (32 - len(ids)) for ids, _ in items])
    return x, lengths, torch.tensor([y for _, y in items])


def prepare(base: Path, root: Path) -> None:
    import pyarrow.parquet as pq
    from precision.capture import Encoder, LocalLoader
    from transformers import AutoTokenizer

    check(root, "news")
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        base / "14", local_files_only=True, trust_remote_code=False
    )
    used: set[tuple[int, ...]] = set()

    def draw(part: str, quota: int, count: int) -> list[Item]:
        with pq.ParquetFile(root / "news" / f"{part}.parquet") as file:
            data = file.read(columns=["text", "label"])
            texts: Sequence[object] = data["text"].to_pylist()
            labels: Sequence[object] = data["label"].to_pylist()
        rows = random.Random(1701 + quota).sample(range(len(texts)), count)
        x: list[tuple[int, ...]] = []
        y: list[int] = []
        for i in rows:
            text, label = texts[i], labels[i]
            if not isinstance(text, str) or not isinstance(label, int):
                raise ValueError("Bad AG News row")
            x.append(tuple(tok.encode(text, add_special_tokens=False, verbose=False)))
            y.append(label)
        if set(y) != {0, 1, 2, 3}:
            raise ValueError("Expected four labels")
        return select(x, y, quota, used)

    def save(name: str, examples: list[Item]) -> None:
        a, b, c = pack(examples)
        with (root / "news" / f"{name}.npz").open("xb") as f:
            np.savez(f, x=a.numpy(), n=b.numpy(), y=c.numpy())
        print(name, len(examples), digest([a, b, c]), flush=True)

    save("held", draw("test", 256, 2048))
    train = draw("train", 1024, 6144)
    groups = [[item for item in train if item[1] == label] for label in range(4)]
    for j in range(8):
        data = [item for group in groups for item in group[j * 128 : (j + 1) * 128]]
        random.Random(2041 + j).shuffle(data)
        save(str(41 + j), data)


def pool(h: Tensor, n: Tensor) -> Tensor:
    mask = torch.arange(h.shape[1])[None, :] < n[:, None]
    return (h * mask[:, :, None]).sum(dim=1) / n[:, None]


def logits(state: Branch, x: Tensor, n: Tensor) -> Tensor:
    hidden = state.model.get_submodule("gpt_neox")(x, use_cache=False).last_hidden_state
    return state.model.get_submodule("head")(pool(hidden, n))


def evaluate(state: Branch, held: Batch) -> tuple[float, float]:
    state.mode(FULL)
    x, n, y = held
    with torch.no_grad():
        pred = torch.cat(
            [logits(state, x[i : i + 16], n[i : i + 16]) for i in range(0, len(y), 16)]
        )
        return F.cross_entropy(pred, y).item(), (pred.argmax(1) == y).float().mean().item()


def fit(state: Branch, train: Batch, route: int) -> None:
    state.mode(route)
    x, n, y = train
    for i in range(0, len(y), 8):
        pred = logits(state, x[i : i + 8], n[i : i + 8])
        cast(Backprop, F.cross_entropy(pred, y[i : i + 8])).backward()
        nn.utils.clip_grad_norm_(state.model.parameters(), 1.0, error_if_nonfinite=True)
        cast(Optimiser, state.opt).step()
        state.opt.zero_grad(set_to_none=True)


def read_batch(path: Path, quota: int) -> Batch:
    with np.load(path, allow_pickle=False) as f:
        x, n, y = (torch.as_tensor(f[k]) for k in ("x", "n", "y"))
    if (
        x.shape != (4 * quota, 32)
        or n.shape != (4 * quota,)
        or y.shape != (4 * quota,)
        or any(arr.dtype != torch.int64 for arr in (x, n, y))
        or n.min() < 1
        or n.max() > 32
        or any((y == i).sum() != quota for i in range(4))
    ):
        raise ValueError("Unexpected data dimensions or balance")
    return x, n, y


def run(base: Path, root: Path, seed: int, dest: Path) -> None:
    source, _ = load_inputs(base)
    trunk = source.model.get_submodule("gpt_neox")
    torch.default_generator.manual_seed(1000 + seed)
    head = nn.Linear(128, 4)
    net = nn.ModuleDict({"gpt_neox": trunk, "head": head})
    opt = torch.optim.AdamW(
        [{"params": trunk.parameters(), "lr": 0.0001}, {"params": head.parameters(), "lr": 0.002}],
        betas=(0.9, 0.95),
        weight_decay=0.1,
    )
    initial = Branch(net, source.layers, opt)
    del source
    train = read_batch(root / "news" / f"{seed}.npz", 128)
    held = read_batch(root / "news" / "held.npz", 256)
    start = digest(net.parameters())
    original = evaluate(initial, held)
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "seed",
                "layer",
                "start",
                "train",
                "test",
                "initial_ce",
                "initial_acc",
                "weights",
                "ce",
                "accuracy",
            ]
        )
        for route in (FULL, LOW, *range(6)):
            state = initial.fork()
            if digest(state.model.parameters()) != start or state.opt.state:
                raise ValueError("Mismatched target starting point")
            fit(state, train, route)
            out.writerow(
                [
                    seed,
                    route,
                    start,
                    digest(train),
                    digest(held),
                    *original,
                    digest(state.model.parameters()),
                    *evaluate(state, held),
                ]
            )
            f.flush()
            print(seed, route, flush=True)
            del state


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    if sys.argv[1] == "prepare":
        prepare(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        s = int(sys.argv[3])
        run(Path(sys.argv[1]), Path(sys.argv[4]), s, Path(sys.argv[2]) / f"{s}.csv")
