"""Test ranking direction, nested averaging, and equal cost comparisons."""

import csv
from pathlib import Path

import pytest
from ranks import SEEDS, Row, decision, frozen, order, read, rho, target, transfer


def test_order_and_spearman() -> None:
    assert order([1.0, 2.0, 3.0, 3.0, 4.0, 0.0]) == (4, 2, 3, 1, 0, 5)
    a = (5, 3, 0, 1, 4, 2)
    assert rho(a, a) == 1.0
    assert rho(a, a[::-1]) == -1.0
    assert rho(a, (3, 5, 0, 1, 4, 2)) == 1 - 2 / 35


def test_independent_panels_only_first_selects() -> None:
    x = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    y = [0.0, 2.0, 0.0, 0.0, 0.0, 0.0]
    z = [0.0, 0.0, 4.0, 0.0, 0.0, 0.0]
    one = decision([x, y], [z, z], 1)
    two = decision([x, y], [z, z], 2)
    assert one[0][0] == 0 and two[0][0] == 1 and two[1][0] == 2
    assert two[0] == decision([x, y], [x, x], 2)[0]


def test_transfer_uses_loss_minimum_and_uniform_layer_expectation() -> None:
    vals = [2.0, 3.0, 4.0, 5.0, 6.0, 1.0]
    info = transfer((5, 0, 1, 2, 3, 4), vals)
    assert info["rho"] == 1 and info["choice"] == 1 and info["random"] == 3.5
    assert info["regret"] == 0 and info["hit"] == 1


def save(path: Path, rows: list[Row]) -> None:
    with path.open("w") as f:
        out = csv.DictWriter(f, fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)


@pytest.mark.parametrize(
    ("key", "value"),
    [("initial_ce", "nan"), ("initial_acc", "inf"), ("start", "same"), ("weights", "unchanged")],
)
def test_unpaired_training(tmp_path: Path, key: str, value: str) -> None:
    path = tmp_path / "target.csv"
    rows = [
        dict(
            seed=str(s),
            layer=str(i),
            start=str(s),
            train=f"d{s}",
            test="held",
            weights=f"{s}w{i}",
            initial_ce="1.2",
            initial_acc="0.3",
            ce="0.8",
            accuracy="0.7",
        )
        for s in SEEDS
        for i in range(-2, 6)
    ]
    save(path, rows)
    assert len(target(path)) == 64
    if key == "weights":
        rows[0][key] = rows[0]["start"]
    else:
        for row in rows:
            row[key] = value
    save(path, rows)
    with pytest.raises(ValueError, match="target"):
        target(path)


@pytest.mark.parametrize("key", ["anchor", "warm"])
def test_unpaired_source(tmp_path: Path, key: str) -> None:
    path = tmp_path / "source.csv"
    rows = read(Path(__file__).parent / "results/source.csv")
    save(path, rows)
    assert len(frozen(path)) == 96
    for row in rows:
        row[key] = row["start"] if key == "anchor" else "same"
    save(path, rows)
    with pytest.raises(ValueError, match="warm"):
        frozen(path)


def test_reassignment_keeps_choice_counts() -> None:
    from ranks import assignments

    losses = [[0.2, 0.9], [0.3, 0.9], [0.8, 0.4], [0.9, 0.4]]
    assert assignments([0, 0, 1, 1], losses) == (1, 6)
    assert assignments([0, 1, 1, 1], losses) == (1, 4)
    assert assignments([0, 0, 0, 0], losses) == (1, 1)
