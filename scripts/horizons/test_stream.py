"""Check disjoint sampling, offsets, and route schedules without a checkpoint."""

from unittest import TestCase

import torch
from stream import batches, chunks, partition, prefixes


def test_disjoint_ids_and_balance() -> None:
    data = [((i,), i % 4) for i in range(32)]
    blocks = partition(data, 2, 3, 1)
    assert [len(b) for b in blocks] == [12, 4, 12, 4]
    assert len({x for block in blocks for x, _ in block}) == 32
    for block in blocks:
        assert all(sum(y == i for _, y in block) == len(block) // 4 for i in range(4))
    with TestCase().assertRaises(ValueError):
        partition(data[:-1], 2, 3, 1)
    assert prefixes(
        (torch.tensor([[1, 2, 0], [3, 0, 0]]), torch.tensor([2, 1]), torch.tensor([0, 1]))
    ) == {(1, 2), (3,)}


def test_exact_consumption_and_protection() -> None:
    x = torch.arange(512)
    batch = (x[:, None], x, x)
    assert torch.equal(batches(batch, 0, 8)[2], x[:64])
    for pulse, final in ((False, 56), (True, 16)):
        blocks = chunks(3, pulse)
        steps = [(j, m) for a, b, m in blocks for j in range(a, b)]
        assert steps == [(i, -1 if pulse and i > 0 else 3) for i in range(final)]
        assert [b for _, b, _ in blocks] == (
            [1, 2, 4, 8, 16] if pulse else [1, 2, 4, 8, 16, 32, 56]
        )
        ids = torch.cat([batches(batch, 8 + a, 8 + b)[2] for a, b, _ in blocks])
        assert torch.equal(ids, x[64 : 64 + 8 * final])
    with TestCase().assertRaises(ValueError):
        batches(batch, 63, 65)
