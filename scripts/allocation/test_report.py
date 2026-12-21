"""Ensure scoring uses the assessment stream and pairs the right experimental unit."""

import pytest
from report import Forecast, Probe, Trial, grade


def test_disjoint_selection_and_assessment() -> None:
    scores = [Trial(distance=float(i + 1), selection=float(6 - i)) for i in range(6)]
    p = Probe(
        step=16,
        anchor="A",
        fp_step=1.0,
        fp_audit=4.0,
        low_distance=7.0,
        low_selection=4.5,
        low_audit=5.0,
        local=[0.0, 1.0, 2.0, 1.0, 0.0, 1.0],
        scores=scores,
        audit=[4.0, 4.1, 4.2, 4.3, 4.4, 4.5],
        picks=dict(local=2, update=0, loss=5),
    )
    assert p.values("audit")["loss"] == 4.5
    assert p.values("selection")["loss"] == 1
    assert p.values("audit")["random"] == pytest.approx(4.25)
    assert p.values("distance")["update"] == pytest.approx(1 / 7)
    p.picks["loss"] = 0
    with pytest.raises(ValueError, match="selection"):
        p.values("audit")


def test_misses_are_checked_even_if_bits_are_overpredicted() -> None:
    a = Forecast(tolerance=0.1, predicted=2, observed=1, at_prediction=0.11, with_guard=0.04)
    b = Forecast(tolerance=0.01, predicted=1, observed=3, at_prediction=0.025, with_guard=0.012)
    result = grade([a, b])
    assert result["short"] == 1 and result["high"] == 1 and result["miss"] == 2
    assert result["guard_miss"] == 1 and result["worst_short"] == 2


@pytest.mark.parametrize(
    "field,value",
    [
        ("at_prediction", float("nan")),
        ("with_guard", float("inf")),
        ("at_prediction", -0.5),
        ("predicted", -1),
    ],
)
def test_reject_invalid_forecasts(field: str, value: float) -> None:
    from dataclasses import replace

    with pytest.raises(ValueError, match="Invalid forecast"):
        replace(Forecast(0.1, 1, 1, 0.02, 0.03), **{field: value})


def test_rejects_duplicate_stream_in_extra_position() -> None:
    from report import Run

    with pytest.raises(ValueError, match="4 items"):
        Run(
            seed=32,
            init="start",
            initial_ce=2.0,
            streams=["T", "A", "B", "H", "H"],
            probes=[],
            results=[],
        )


def test_rejects_divergent_replay() -> None:
    from report import Endpoint, verify_repeat

    result = Endpoint(route="loss", schedule=[1, 2, 3, 4], weights="original", ce=1.25)
    row = dict(
        route="loss", schedule="1 2 3 4", weights="original", original="1.25", additional="1.45"
    )
    assert verify_repeat(row, result) == 1.45
    with pytest.raises(ValueError, match="replay"):
        verify_repeat(dict(row, weights="different"), result)
