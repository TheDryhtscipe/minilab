"""Offline checks for the downstream classification task."""

from pathlib import Path
from unittest import TestCase

import numpy as np
import torch
from target import pack, pool, read_batch, select


def test_selection_deduplicates_prefixes_and_balances_labels() -> None:
    used: set[tuple[int, ...]] = {(0,)}
    rows = [(0,), (0,), (1,), (1,), (2,), (3,), (4,), (5,)]
    labels = [0, 1, 0, 0, 1, 1, 0, 1]
    out = select(rows, labels, 2, used)
    assert out == [((1,), 0), ((2,), 1), ((3,), 1), ((4,), 0)]
    assert used == {(i,) for i in range(5)}
    with TestCase().assertRaisesRegex(ValueError, "quota"):
        select(rows, labels, 2, used)


def test_packing_and_pooling_omit_padding() -> None:
    pairs = [((1, 2), 0), ((3,), 1)]
    x, lengths, labels = pack(pairs)
    assert x.shape == (2, 32) and torch.equal(lengths, torch.tensor([2, 1]))
    assert torch.equal(labels, torch.tensor([0, 1]))
    h = torch.full((2, 32, 1), 9.0, requires_grad=True)
    h2 = h * 0.5 + torch.arange(32)[None, :, None]
    out = pool(h2, lengths)
    assert torch.equal(out, torch.tensor([[5.0], [4.5]]))
    (grad,) = torch.autograd.grad(out.sum(), (h,))
    assert grad[0, 1, 0] == 0.25 and grad[1, 0, 0] == 0.5
    assert grad[:, 2:].count_nonzero() == 0 and grad[1, 1, 0] == 0


def test_reject_invalid_lengths_before_pooling(tmp_path: Path) -> None:
    path = tmp_path / "examples.npz"
    for n in (np.ones(9, dtype=np.int64), np.ones(16, dtype=np.float32)):
        np.savez(path, x=np.zeros((16, 32), dtype=np.int64), n=n, y=np.arange(16) % 4)
        with TestCase().assertRaisesRegex(ValueError, "dimensions"):
            read_batch(path, 4)
    np.savez(
        path,
        x=np.zeros((16, 32), dtype=np.int64),
        n=np.ones(16, dtype=np.int64),
        y=np.arange(16) % 4,
    )
    assert read_batch(path, 4)[1].shape == (16,)
