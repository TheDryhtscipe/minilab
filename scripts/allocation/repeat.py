"""Repeat the recorded schedules and score an additional disjoint validation slice."""

import csv
import json
import sys
from pathlib import Path
from typing import TypedDict, cast

import torch
from policy import REFRESH, load_inputs, samples
from qkv.train import digest
from torch import Tensor


class Result(TypedDict):
    route: str
    schedule: list[int]
    weights: str
    ce: float


class Record(TypedDict):
    init: str
    streams: list[str]
    results: list[Result]


def extra_windows(held: Tensor) -> Tensor:
    return held[4096 + torch.arange(64)[:, None] * 64 + torch.arange(65)]


def random_schedule(seed: int) -> list[int]:
    g = torch.Generator().manual_seed(1000 + seed)
    return [int(i.item()) for i in torch.randint(6, (4,), generator=g)]


def run(base: Path, results: Path, seed: int, dest: Path) -> None:
    source = cast(Record, json.loads((results / f"{seed}.json").read_text()))
    initial, parts = load_inputs(base)
    batches = samples(parts, seed)
    if (
        digest(initial.model.parameters()) != source["init"]
        or [digest([x]) for x in batches] != source["streams"]
    ):
        raise ValueError("Mismatched initial state or data")
    held = extra_windows(parts[3])
    routes = {r["route"]: r["schedule"] for r in source["results"]}
    routes["random"] = random_schedule(seed)
    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            ["seed", "route", "schedule", "weights", "validation", "original", "additional"]
        )
        for route, schedule in routes.items():
            state = initial.fork()
            for i, batch in enumerate(batches[0]):
                state.advance(batch, schedule[i // REFRESH])
            weights = digest(state.model.parameters())
            original = state.evaluate(batches[3])
            if route != "random":
                saved = next(r for r in source["results"] if r["route"] == route)
                if weights != saved["weights"] or original != saved["ce"]:
                    raise ArithmeticError("Replay diverged")
            additional = state.evaluate(held)
            out.writerow(
                [
                    seed,
                    route,
                    " ".join(map(str, schedule)),
                    weights,
                    digest([held]),
                    original,
                    additional,
                ]
            )
            f.flush()
            print(seed, route, additional, flush=True)
            del state


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    seed = int(sys.argv[3])
    torch.default_generator.manual_seed(seed)
    run(Path(sys.argv[1]), Path(sys.argv[2]), seed, Path(sys.argv[4]) / f"{seed}.csv")
