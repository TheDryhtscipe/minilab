"""Compare sustained and single update precision changes on fresh classification streams."""

import csv
import random
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import cast

import numpy as np
import torch
from allocation.policy import FULL, LOW, Branch, load_inputs
from qkv.train import digest
from torch import nn
from transfer.collect import check
from transfer.target import Batch, Item, evaluate, fit, pack, read_batch, select

SEEDS = range(51, 59)


def prefixes(data: Batch) -> set[tuple[int, ...]]:
    x, n, _ = data
    return {
        tuple(int(t.item()) for t in row[: int(end.item())]) for row, end in zip(x, n, strict=True)
    }


def partition(items: list[Item], streams: int, training: int, calibration: int) -> list[list[Item]]:
    groups = [[item for item in items if item[1] == label] for label in range(4)]
    size = training + calibration
    if any(len(group) != size * streams for group in groups):
        raise ValueError("Unbalanced examples")
    return [
        [item for group in groups for item in group[j * size + a : j * size + b]]
        for j in range(streams)
        for a, b in ((0, training), (training, size))
    ]


def prepare(base: Path, prior: Path, dest: Path) -> None:
    import pyarrow.parquet as pq
    from precision.capture import Encoder, LocalLoader
    from transformers import AutoTokenizer

    check(prior, "news")
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        base / "14", local_files_only=True, trust_remote_code=False
    )
    # Validate the exclusion list against the preceding study's tracked digests.
    with (Path(__file__).parents[1] / "transfer/results/target.csv").open() as f:
        old = list(csv.DictReader(f))
    stamps = {row["seed"]: row["train"] for row in old}
    stamps["held"] = old[0]["test"]
    used: set[tuple[int, ...]] = set()
    for name, stamp in stamps.items():
        batch = read_batch(prior / "news" / f"{name}.npz", 256 if name == "held" else 128)
        if digest(batch) != stamp:
            raise ValueError("Prior data changed")
        used.update(prefixes(batch))
    if len(used) != 5120:
        raise ValueError("Unexpected prior prefix count")

    def draw(part: str, quota: int, count: int) -> list[Item]:
        with pq.ParquetFile(prior / "news" / f"{part}.parquet") as file:
            data = file.read(columns=["text", "label"])
            texts: Sequence[object] = data["text"].to_pylist()
            labels: Sequence[object] = data["label"].to_pylist()
        rows = random.Random(5500 + quota).sample(range(len(texts)), count)
        x: list[tuple[int, ...]] = []
        y: list[int] = []
        for i in rows:
            text, label = texts[i], labels[i]
            if not isinstance(text, str) or not isinstance(label, int):
                raise ValueError("Malformed AG News record")
            x.append(tuple(tok.encode(text, add_special_tokens=False, verbose=False)))
            y.append(label)
        if set(y) != set(range(4)):
            raise ValueError("Expected four classes")
        return select(x, y, quota, used)

    def save(name: str, items: list[Item], seed: int) -> None:
        random.Random(seed).shuffle(items)
        x, n, y = pack(items)
        with (dest / f"{name}.npz").open("xb") as f:
            np.savez(f, x=x.numpy(), n=n.numpy(), y=y.numpy())
        print(name, len(items), digest((x, n, y)), flush=True)

    save("held", draw("test", 256, 3072), 5500)
    blocks = partition(draw("train", 1280, 9216), len(SEEDS), 128, 32)
    for j, seed in enumerate(SEEDS):
        save(f"train{seed}", blocks[2 * j], 6100 + seed)
        save(f"cal{seed}", blocks[2 * j + 1], 7100 + seed)
    if len(used) != 11264:
        raise ValueError("Unexpected union of input prefixes")


def chunks(layer: int, pulse: bool) -> list[tuple[int, int, int]]:
    ends = (1, 2, 4, 8, 16) if pulse else (1, 2, 4, 8, 16, 32, 56)
    return [
        (a, b, LOW if pulse and a else layer) for a, b in zip((0, *ends[:-1]), ends, strict=True)
    ]


def batches(data: Batch, a: int, b: int) -> Batch:
    x, n, y = data
    if not 0 <= a < b <= len(y) // 8:
        raise ValueError("Invalid batch indices")
    return x[8 * a : 8 * b], n[8 * a : 8 * b], y[8 * a : 8 * b]


def run(base: Path, root: Path, seed: int) -> None:
    if seed not in SEEDS:
        raise ValueError("Unknown stream")
    data = root / "streams"
    train = read_batch(data / f"train{seed}.npz", 128)
    cal = read_batch(data / f"cal{seed}.npz", 32)
    held = read_batch(data / "held.npz", 256)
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
    start = digest(net.parameters())
    fit(initial, batches(train, 0, 8), LOW)
    warm = digest(net.parameters())
    if start == warm or not opt.state:
        raise ValueError("Missing warmup")
    stamps = [seed, start, warm, digest(train), digest(cal)]
    hdr = ["seed", "start", "warm", "train", "cal", "layer", "weights", "ce", "accuracy"]
    with (
        (root / "cal" / f"{seed}.csv").open("x") as f,
        (root / "test" / f"{seed}.csv").open("x") as g,
    ):
        obs = csv.writer(f, lineterminator="\n")
        end = csv.writer(g, lineterminator="\n")
        obs.writerow([*hdr, "policy", "offset"])
        end.writerow([*hdr, "held"])
        for layer in (LOW, FULL, *range(6)):
            state = initial.fork()
            if digest(state.model.parameters()) != warm:
                raise ValueError("Unpaired start")
            for a, b, route in chunks(layer, False):
                fit(state, batches(train, 8 + a, 8 + b), route)
                row = [*stamps, layer, digest(state.model.parameters()), *evaluate(state, cal)]
                obs.writerow([*row, "sustained", b])
                if layer >= 0 and b == 1:
                    obs.writerow([*row, "pulse", 1])
                    trial = state.fork()
                    for left, right, other in chunks(layer, True)[1:]:
                        fit(trial, batches(train, 8 + left, 8 + right), other)
                        obs.writerow(
                            [
                                *stamps,
                                layer,
                                digest(trial.model.parameters()),
                                *evaluate(trial, cal),
                                "pulse",
                                right,
                            ]
                        )
                    if digest(state.model.parameters()) != row[6]:
                        raise ValueError("Fork changed the sustained state")
                    del trial
            end.writerow(
                [
                    *stamps,
                    layer,
                    digest(state.model.parameters()),
                    *evaluate(state, held),
                    digest(held),
                ]
            )
            f.flush()
            g.flush()
            del state
            print(seed, layer, flush=True)
    if digest(net.parameters()) != warm:
        raise ValueError("Experiment changed the common state")


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    if sys.argv[1] == "prepare":
        prepare(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]))
    else:
        run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
