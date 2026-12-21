"""Exercise the independent budget and selection checks on artificial schedules."""

import pytest
from compare import audit_cost, audit_round


def test_all_candidate_updates_are_charged() -> None:
    scores = dict(policy="online", kept="64", paid="104", forks="24", monitor="768", assess="2048")
    assert audit_cost(scores) == 40
    assert audit_cost({**scores, "policy": "random", "kept": "104"}) == 0
    for key in ("paid", "forks", "monitor", "assess"):
        with pytest.raises(ValueError, match="budget"):
            audit_cost({**scores, key: "0"})
    with pytest.raises(ValueError, match="budget"):
        audit_cost({**scores, "paid": "64"})


def test_forks_must_begin_together_and_take_best() -> None:
    rows = [
        dict(
            policy="online",
            round="1",
            trial=str(i),
            begin="22",
            end="24",
            layer=str(i),
            ce=str(abs(i - 2) + 0.1),
            picked="2",
            tail_begin="24",
            tail_end="36",
            tail_layers="2" * 12,
        )
        for i in range(6)
    ]
    assert audit_round(rows, 61, "online", 1) == 2
    for key in ("layer", "begin", "tail_layers", "picked"):
        changed = [*rows[:2], {**rows[2], key: "4"}, *rows[3:]]
        with pytest.raises(ValueError, match="schedule"):
            audit_round(changed, 61, "online", 1)
    rows[4]["ce"] = "0.05"
    with pytest.raises(ValueError, match="schedule"):
        audit_round(rows, 61, "online", 1)
