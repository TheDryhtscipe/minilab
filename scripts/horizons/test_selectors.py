"""Check calibration direction, matched horizons, and input separation."""

import pytest
from choose import assignment, grid, validate


def test_mean_is_before_ranking_and_late_loss_is_excluded() -> None:
    batches = {i: [1.0, 1.2, 2.0, 3.0, 4.0, 5.0] for i in (1, 2, 4, 8, 16, 32, 56)}
    batches[16][0] = 2.0
    batches[56][0] = 0.01
    assert assignment(batches, (4, 8, 16)) == (1, 0, 2, 3, 4, 5)
    assert assignment(batches, (1,)) == tuple(range(6))
    with pytest.raises(KeyError):
        assignment(batches, (4, 8, 24))


def test_validation_and_fork_consistency() -> None:
    rows = [
        dict(
            seed="51",
            start="initial",
            warm="warm",
            train="data",
            cal="val",
            layer=str(i),
            policy=m,
            offset=str(h),
            weights=f"{i}.{h}.{m if h > 1 else 'first'}",
            ce="0.45",
            accuracy="0.4",
        )
        for i, m, h in grid()
    ]
    assert len(rows) == 86
    assert len(validate(rows, 51)) == 86
    with pytest.raises(ValueError, match="grid"):
        validate(rows[:-1], 51)
    one = next(
        r for r in rows if r["layer"] == "0" and r["offset"] == "1" and r["policy"] == "pulse"
    )
    one["weights"] = "changed"
    with pytest.raises(ValueError, match="fork"):
        validate(rows, 51)
    one["weights"] = "0.1.first"
    one["ce"] = "nan"
    with pytest.raises(ValueError, match="score"):
        validate(rows, 51)
