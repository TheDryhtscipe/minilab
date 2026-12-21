"""Periodic two step trials with fully charged sequential controls on AG News."""

import csv
import random
import sys
from dataclasses import dataclass
from math import isfinite
from pathlib import Path

import torch
from allocation.policy import LOW, Branch, load_inputs
from horizons.stream import batches
from qkv.train import digest
from torch import nn
from transfer.target import Batch, evaluate, fit, read_batch

type Span = tuple[int, int]


def schedule(round_id: int, online: bool) -> tuple[list[Span], Span]:
    start = 8 + round_id * (14 if online else 24)
    starts = [start] * 6 if online else list(range(start, start + 12, 2))
    end = starts[-1] + 2
    return [(j, j + 2) for j in starts], (end, end + 12)


def choose(scores: list[float]) -> int:
    if len(scores) != 6 or not all(isfinite(v) and v >= 0 for v in scores):
        raise ValueError("Expected six finite losses")
    return min(range(6), key=lambda i: (scores[i], i))


def action(policy: list[int], step: int) -> int:
    return policy[(step - 8) // 14]


def split_stream(policy: list[int], start: int, stop: int) -> list[tuple[int, int, int]]:
    out: list[tuple[int, int, int]] = []
    while start < stop:
        end = min(stop, start + 14 - (start - 8) % 14)
        out.append((start, end, action(policy, start)))
        start = end
    return out


@dataclass
class Ledger:
    updates: int = 8
    forks: int = 0
    cal_examples: int = 0
    test_examples: int = 0

    def train(self, model: Branch, data: Batch, span: Span, policy: list[int]) -> None:
        for a, b, layer in split_stream(policy, *span):
            batch = batches(data, a, b)
            fit(model, batch, layer)
            self.updates += len(batch[2]) // 8


def initial_state(base: Path, seed: int) -> Branch:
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
    return Branch(net, source.layers, opt)


def run(base: Path, root: Path, seed: int) -> None:
    if seed not in range(61, 69):
        raise ValueError("Unknown training stream")
    folder = root / "inputs"
    train = read_batch(folder / f"train{seed}.npz", 208)
    cal = read_batch(folder / f"cal{seed}.npz", 32)
    test = read_batch(folder / "test.npz", 256)
    initial = initial_state(base, seed)
    start = digest(initial.model.parameters())
    fit(initial, batches(train, 0, 8), LOW)
    warm = digest(initial.model.parameters())
    if warm == start or not initial.opt.state:
        raise ValueError("Missing warmup")
    stamps = [seed, start, warm, digest(train), digest(cal), digest(test)]
    rng = random.Random(10100 + seed)
    random_policy = [rng.randrange(6) for _ in range(7)]
    policies = {"online": [], "random": random_policy, **{str(i): [i] * 7 for i in range(6)}}
    with (
        (root / "events" / f"{seed}.csv").open("x") as f,
        (root / "scores" / f"{seed}.csv").open("x") as g,
    ):
        events = csv.writer(f, lineterminator="\n")
        scores = csv.writer(g, lineterminator="\n")
        events.writerow(
            [
                "seed",
                "policy",
                "round",
                "trial",
                "begin",
                "end",
                "layer",
                "ce",
                "picked",
                "tail_begin",
                "tail_end",
                "tail_layers",
            ]
        )
        scores.writerow(
            [
                "seed",
                "start",
                "warm",
                "train",
                "cal",
                "test",
                "policy",
                "kept",
                "paid",
                "forks",
                "monitor",
                "assess",
                "weights",
                "ce",
                "accuracy",
            ]
        )
        for name, policy in policies.items():
            online = name == "online"
            state = initial.fork()
            budget = Ledger()
            if digest(state.model.parameters()) != warm:
                raise ValueError("Unpaired state")

            def record(model: Branch, kept: int, budget: Ledger, name: str) -> None:
                ce, acc = evaluate(model, test)
                budget.test_examples += len(test[2])
                scores.writerow(
                    [
                        *stamps,
                        name,
                        kept,
                        budget.updates,
                        budget.forks,
                        budget.cal_examples,
                        budget.test_examples,
                        digest(model.model.parameters()),
                        ce,
                        acc,
                    ]
                )

            for block in range(4):
                probes, tail = schedule(block, online)
                validation = batches(cal, block * 4, block * 4 + 4)
                losses: list[float] = []
                labels: list[int] = []
                best: Branch | None = None
                for i, span in enumerate(probes):
                    candidate = state.fork()
                    budget.forks += 1
                    route = [i] * 7 if online else policy
                    labels.append(action(route, span[0]))
                    budget.train(candidate, train, span, route)
                    value, _ = evaluate(candidate, validation)
                    budget.cal_examples += len(validation[2])
                    if online:
                        if not losses or value < min(losses):
                            best = candidate
                    else:
                        state = candidate
                    losses.append(value)
                    if not online and span[1] == 64:
                        record(state, 64, budget, name)
                    del candidate
                pick = choose(losses)
                if online:
                    if best is None:
                        raise ValueError("Missing winning branch")
                    state = best
                    policy.append(pick)
                del best
                tail_layers = "".join(str(action(policy, j)) for j in range(*tail))
                for i, (a, b) in enumerate(probes):
                    events.writerow(
                        [
                            seed,
                            name,
                            block,
                            i,
                            a,
                            b,
                            labels[i],
                            losses[i],
                            pick if online else -1,
                            *tail,
                            tail_layers,
                        ]
                    )
                budget.train(state, train, tail, policy)
                if online and block == 1:
                    record(state, 36, budget, name)
            record(state, 64 if online else 104, budget, name)
            if budget != Ledger(104, 24, 768, 2048) or digest(initial.model.parameters()) != warm:
                raise ValueError("Unmatched cost or warm state drift")
            f.flush()
            g.flush()
            del state
            print(seed, name, budget, flush=True)


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
