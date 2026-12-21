"""Check pairing, rejection of incomplete runs and uncertainty across seeds."""

import pytest
from analyse import ARMS, compare, paired


def test_pairs_are_checked_by_seed() -> None:
    rows = [
        dict(
            seed=str(s),
            route=r,
            init=f"start{s}",
            train=f"train{s}",
            val="held",
            step=str(k),
            ce=str(s if not k else s + idx),
            weights=f"end{s}{idx}" if k else f"start{s}",
        )
        for s in (1, 2)
        for idx, r in enumerate(ARMS)
        for k in (0, 100)
    ]
    result = paired(rows[::-1], range(1, 3), (0, 100))
    assert result[2, "final", 100]["ce"] == "4"
    with pytest.raises(ValueError, match="grid"):
        paired(rows[:-1], range(1, 3), (0, 100))
    with pytest.raises(ValueError, match="duplicate"):
        paired(rows + rows[:1], range(1, 3), (0, 100))
    with pytest.raises(ValueError, match="pair"):
        paired(rows[:-1] + [dict(rows[-1], train="different")], range(1, 3), (0, 100))


def test_compare_subtracts_within_seed() -> None:
    # With paired differences 0, 1, 2 the standard error is 1/sqrt(3).
    mean, lo, hi, wins = compare([10.0, 105.0, 1.0], [10.0, 104.0, -1.0])
    assert mean == 1 and wins == 0
    assert lo == pytest.approx(1 - 4.30265273 / (3**0.5))
    assert hi == pytest.approx(1 + 4.30265273 / (3**0.5))


def test_only_control_receives_shared_reference() -> None:
    from analyse import reuse_reference

    initial = [dict(route=arm, state="base") for arm in ARMS]
    token = [dict(route=arm, state="token") for arm in ARMS[1:]]
    assert reuse_reference(initial, token) == [initial[0], *token]
    with pytest.raises(ValueError, match="FP32"):
        reuse_reference(initial, initial)
