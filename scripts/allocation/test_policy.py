"""Offline controls for policy selection and exact branching of optimiser state."""

from typing import cast

import torch
from policy import Branch, Candidate, choose, distance, samples
from qkv.train import Optimiser
from torch import nn


def test_separate_objectives_and_no_access_to_audit() -> None:
    # The interface deliberately accepts no assessment outcomes.
    assert choose(
        [0.4, 0.5, 0.3], [Candidate(0.6, 0.2), Candidate(0.5, 0.3), Candidate(0.4, 0.8)]
    ) == {"local": 1, "update": 2, "loss": 0}
    assert choose([0.3] * 2, [Candidate(0.1, 0.2)] * 2) == dict(local=0, update=0, loss=0)


def test_fork_preserves_moments_and_isolates_updates() -> None:
    m = nn.Linear(2, 1)
    opt = torch.optim.AdamW(m.parameters(), lr=0.01)
    source = Branch(m, {}, opt)

    def advance(state: Branch, value: float) -> None:
        for par in state.model.parameters():
            par.grad = torch.full_like(par, value)
        cast(Optimiser, state.opt).step()
        state.opt.zero_grad(set_to_none=True)

    advance(source, 1.0)
    a, b = source.fork(), source.fork()
    advance(a, -0.4)
    assert distance(a.model, b.model) > 0
    assert distance(source.model, b.model) == 0
    advance(b, -0.4)
    assert distance(a.model, b.model) == 0
    # A cold restart with the opposite gradient moves the other way.
    cold = source.fork()
    cold.opt = torch.optim.AdamW(cold.model.parameters(), lr=0.01)
    advance(cold, -0.4)
    assert distance(a.model, cold.model) > 0.01
    advance(source, -0.4)
    assert distance(a.model, source.model) == 0


def test_sample_shapes_and_partition_isolation() -> None:
    sets = tuple(torch.arange(i * 100000, (i + 1) * 100000) for i in range(4))
    x, y, z, v = samples(sets, 31)
    assert x.shape == (64, 2, 65) and y.shape == z.shape == (4, 4, 65)
    assert v.shape == (32, 65)
    for i, t in enumerate((x, y, z, v)):
        assert t.min() >= 100000 * i and t.max() < 100000 * (i + 1)
        assert torch.equal(t[..., 1:], t[..., :-1] + 1)
    assert len({int(z.item()) for z in y[..., :-1].flatten()}) == 1024
    assert not torch.equal(x, samples(sets, 32)[0])


def test_rejects_incomplete_evaluation_pairs() -> None:
    from unittest import TestCase

    m = nn.Linear(2, 1)
    branch = Branch(m, {}, torch.optim.AdamW(m.parameters()))
    with TestCase().assertRaisesRegex(ValueError, "complete pairs"):
        branch.evaluate(torch.ones(3, 65, dtype=torch.long))
