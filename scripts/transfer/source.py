"""Collect two disjoint sensitivity panels at the same warm AdamW state."""

import csv
import sys
from pathlib import Path

import torch
from allocation.policy import DEPTH, FULL, LOW, Branch, distance, load_inputs
from qkv.train import digest
from torch import Tensor


def panels(train: Tensor, held: Tensor, seed: int) -> tuple[Tensor, Tensor, Tensor]:
    if seed not in range(41, 49):
        raise ValueError("Expected seed 41 through 48")
    gen = torch.Generator().manual_seed(seed)

    def draw(stream: Tensor, count: int) -> Tensor:
        # Partition whole windows between replicates before shuffling within each one.
        pool = torch.arange(seed - 41, len(stream) // 65, 8)
        if len(pool) < count:
            raise ValueError("Too few disjoint source windows")
        starts = pool[torch.randperm(len(pool), generator=gen)[:count]] * 65
        return stream[starts[:, None] + torch.arange(65)]

    x = draw(train, 64)
    return (
        x[:32].reshape(16, 2, 65),
        x[32:].reshape(2, 8, 2, 65),
        draw(held, 32).reshape(2, 8, 2, 65),
    )


def sensitivity(
    local: list[float], baseline: float, loss: float, distances: list[float], losses: list[float]
) -> dict[str, list[float]]:
    if baseline <= 0:
        raise ValueError("Cannot normalise a zero update distance")
    return {
        "local": local,
        "update": [1 - d / baseline for d in distances],
        "loss": [loss - z for z in losses],
    }


def sample(state: Branch, x: Tensor, y: Tensor) -> dict[str, list[float]]:
    ref = state.fork()
    ref.advance(x, FULL)
    low = state.fork()
    local = low.advance(x, LOW, True)
    base = distance(ref.model, low.model)
    score = low.evaluate(y)
    del low
    gaps: list[float] = []
    losses: list[float] = []
    for layer in range(DEPTH):
        trial = state.fork()
        trial.advance(x, layer)
        gaps.append(distance(ref.model, trial.model))
        losses.append(trial.evaluate(y))
        del trial
    return sensitivity(local, base, score, gaps, losses)


def run(root: Path, seed: int, dest: Path) -> None:
    state, data = load_inputs(root)
    warm, train, probe = panels(data[0], data[3], seed)
    start = digest(state.model.parameters())
    for batch in warm:
        state.advance(batch, LOW)
    anchor = digest(state.model.parameters())
    if start == anchor:
        raise RuntimeError("Warmup left the model unchanged")
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "seed",
                "panel",
                "batch",
                "layer",
                "local",
                "update",
                "loss",
                "start",
                "anchor",
                "warm",
                "train",
                "selection",
            ]
        )
        for i, panel in enumerate(("A", "B")):
            for j, (x, y) in enumerate(zip(train[i], probe[i], strict=True)):
                row = sample(state, x, y)
                hashes = [start, anchor, digest([warm]), digest([x]), digest([y])]
                for k in range(DEPTH):
                    out.writerow(
                        [
                            seed,
                            panel,
                            j,
                            k,
                            row["local"][k],
                            row["update"][k],
                            row["loss"][k],
                            *hashes,
                        ]
                    )
                f.flush()
                print(seed, panel, j, flush=True)
    if digest(state.model.parameters()) != anchor:
        raise RuntimeError("Calibration changed the anchor")


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    s = int(sys.argv[3])
    torch.default_generator.manual_seed(s)
    run(Path(sys.argv[1]), s, Path(sys.argv[2]) / f"{s}.csv")
