"""Use a common trajectory to compare local error, actual AdamW steps and future loss."""

import copy
import hashlib
import json
import sys
from dataclasses import asdict, dataclass
from math import sqrt
from pathlib import Path
from typing import cast

import torch
from qkv.adapt import QKV, Routed, ce, route_layers
from qkv.train import Backprop, Linalg, Optimiser, digest, tile8
from torch import Tensor, nn

DEPTH = 6
REFRESH = 16
LOW = -1
FULL = -2


@dataclass(frozen=True)
class Candidate:
    distance: float
    selection: float


def choose(local: list[float], scores: list[Candidate]) -> dict[str, int]:
    if len(local) != len(scores) or not scores:
        raise ValueError("Expected a score for each layer")
    layers = range(len(scores))
    return {
        "local": max(layers, key=local.__getitem__),
        "update": min(layers, key=lambda i: scores[i].distance),
        "loss": min(layers, key=lambda i: scores[i].selection),
    }


def distance(a: nn.Module, b: nn.Module) -> float:
    """The common initial parameters cancel when comparing applied updates."""
    return sqrt(
        sum(
            (p.detach() - q.detach()).square().sum(dtype=torch.float64).item()
            for p, q in zip(a.parameters(), b.parameters(), strict=True)
        )
    )


@dataclass
class Branch:
    model: nn.Module
    layers: dict[str, Routed]
    opt: torch.optim.AdamW

    def fork(self) -> "Branch":
        # Copy the tuple jointly so optimiser and wrappers refer to the new parameters.
        branch = copy.deepcopy(self)
        if any(branch.model.get_submodule(name) is not m for name, m in branch.layers.items()):
            raise RuntimeError("Lost the projection bindings")
        return branch

    def mode(self, target: int) -> None:
        for name, m in self.layers.items():
            if target == FULL:
                m.mode = "fp32"
            elif name == f"gpt_neox.layers.{target}.{QKV}":
                m.mode = "protect"
            else:
                m.mode = "low"
        if sum(m.mode == "protect" for m in self.layers.values()) != int(target >= 0):
            raise RuntimeError("Unexpected protection count")

    def advance(self, batch: Tensor, target: int, record: bool = False) -> list[float]:
        self.mode(target)
        outputs: list[Tensor] = []
        sites = [m for name, m in self.layers.items() if name.endswith(QKV)]
        if record:
            for m in sites:
                m.tape = outputs
        value = ce(self.model, batch)
        for y in outputs:
            y.retain_grad()
        cast(Backprop, value).backward()
        errors: list[float] = []
        if record:
            norm = cast(Linalg, torch.linalg).vector_norm
            for site, y in zip(sites, outputs, strict=True):
                site.tape = None
                assert y.grad is not None
                g, w = y.grad.flatten(0, 1), site.layer.weight.detach()
                ref = g @ w
                errors.append((norm(tile8(g) @ tile8(w) - ref) / norm(ref)).item())
        nn.utils.clip_grad_norm_(self.model.parameters(), 1.0, error_if_nonfinite=True)
        cast(Optimiser, self.opt).step()
        self.opt.zero_grad(set_to_none=True)
        return errors

    def evaluate(self, pairs: Tensor) -> float:
        if not len(pairs) or len(pairs) % 2:
            raise ValueError("Evaluation expects complete pairs of windows")
        self.mode(FULL)
        with torch.no_grad():
            return (
                sum(ce(self.model, pairs[i : i + 2]).item() for i in range(0, len(pairs), 2))
                * 2
                / len(pairs)
            )


@dataclass(frozen=True)
class Checkpoint:
    step: int
    anchor: str
    fp_step: float
    fp_audit: float
    low_distance: float
    low_selection: float
    low_audit: float
    local: list[float]
    scores: list[Candidate]
    audit: list[float]
    picks: dict[str, int]


def calibrate(
    state: Branch, step: int, batch: Tensor, selection: Tensor, audit: Tensor
) -> Checkpoint:
    anchor = digest(state.model.parameters())
    ref = state.fork()
    ref.advance(batch, FULL)
    size = distance(state.model, ref.model)
    scores: list[Candidate] = []
    checks: list[float] = []
    for layer in range(DEPTH):
        trial = state.fork()
        trial.advance(batch, layer)
        scores.append(Candidate(distance(ref.model, trial.model), trial.evaluate(selection)))
        checks.append(trial.evaluate(audit))
        del trial
    if digest(state.model.parameters()) != anchor or size == 0:
        raise RuntimeError("Invalid common starting point")
    local = state.advance(batch, LOW, True)
    picks = choose(local, scores)
    return Checkpoint(
        step,
        anchor,
        size,
        ref.evaluate(audit),
        distance(state.model, ref.model),
        state.evaluate(selection),
        state.evaluate(audit),
        local,
        scores,
        checks,
        picks,
    )


def samples(parts: tuple[Tensor, ...], seed: int) -> tuple[Tensor, Tensor, Tensor, Tensor]:
    train, select, audit, held = parts
    rng = torch.Generator().manual_seed(seed)
    starts = torch.randint(len(train) - 64, (64, 2, 1), generator=rng)

    def windows(data: Tensor) -> Tensor:
        start = int(torch.randint(len(data) - 1024, (1,), generator=rng).item())
        return data[start + torch.arange(16)[:, None] * 64 + torch.arange(65)].reshape(4, 4, 65)

    return (
        train[starts + torch.arange(65)],
        windows(select),
        windows(audit),
        held[torch.arange(32)[:, None] * 64 + torch.arange(65)],
    )


@dataclass(frozen=True)
class Result:
    route: str
    schedule: list[int]
    weights: str
    ce: float


def run(initial: Branch, parts: tuple[Tensor, ...], seed: int, dest: Path) -> None:
    train, select, audit, held = samples(parts, seed)
    state = initial.fork()
    start = state.evaluate(held)
    prefix = digest(initial.model.parameters())
    probes: list[Checkpoint] = []
    for i, batch in enumerate(train):
        if i % REFRESH == 0:
            j = i // REFRESH
            probes.append(calibrate(state, i, batch, select[j], audit[j]))
            print(seed, "refresh", i, probes[-1].picks, flush=True)
        else:
            state.advance(batch, LOW)

    def endpoint(s: Branch, name: str, schedule: list[int]) -> Result:
        return Result(name, schedule, digest(s.model.parameters()), s.evaluate(held))

    results = [endpoint(state, "low", [LOW] * 4)]
    del state
    for name in ("fixed", "local", "update", "loss"):
        schedule = [4 if name == "fixed" else p.picks[name] for p in probes]
        state = initial.fork()
        if digest(state.model.parameters()) != prefix or state.opt.state:
            raise RuntimeError("Expected an identical cold start")
        for i, batch in enumerate(train):
            state.advance(batch, schedule[i // REFRESH])
        results.append(endpoint(state, name, schedule))
        print(seed, name, results[-1].ce, flush=True)
        del state
    with dest.open("x") as f:
        json.dump(
            dict(
                seed=seed,
                init=prefix,
                initial_ce=start,
                streams=[digest([x]) for x in (train, select, audit, held)],
                probes=[asdict(p) for p in probes],
                results=[asdict(r) for r in results],
            ),
            f,
            indent=2,
            allow_nan=False,
        )
        f.write("\n")


def load_inputs(root: Path) -> tuple[Branch, tuple[Tensor, ...]]:
    from precision.capture import FILES, Encoder, LocalLoader
    from transformers import AutoTokenizer, GPTNeoXForCausalLM

    for name in ("14/model.safetensors", "shakespeare.txt"):
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != FILES[name]:
            raise ValueError(f"Input digest mismatch for {name}")
    tok = cast(LocalLoader[Encoder], AutoTokenizer).from_pretrained(
        root / "14", local_files_only=True, trust_remote_code=False
    )
    data = (root / "shakespeare.txt").read_bytes()
    cuts = [len(data) * n // 100 for n in (0, 80, 85, 90, 100)]
    parts = tuple(
        torch.tensor(tok.encode(data[a:b].decode(), add_special_tokens=False, verbose=False))
        for a, b in zip(cuts[:-1], cuts[1:], strict=True)
    )
    model = (
        cast(LocalLoader[GPTNeoXForCausalLM], GPTNeoXForCausalLM)
        .from_pretrained(
            root / "14",
            local_files_only=True,
            use_safetensors=True,
            dtype=torch.float32,
            attn_implementation="eager",
        )
        .eval()
    )
    # This checkpoint has zero dropout. Autograd remains active in evaluation mode.
    layers = route_layers(model)
    if len(layers) != 24:
        raise ValueError("Expected six blocks")
    for m in layers.values():
        m.token = True
    opt = torch.optim.AdamW(model.parameters(), lr=0.0001, betas=(0.9, 0.95), weight_decay=0.1)
    return Branch(model, layers, opt), parts


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    seed = int(sys.argv[3])
    torch.default_generator.manual_seed(seed)
    run(*load_inputs(Path(sys.argv[1])), seed, Path(sys.argv[2]) / f"{seed}.json")
