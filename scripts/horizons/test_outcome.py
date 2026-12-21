"""Check held out endpoints match the chosen trajectories."""

import pytest
from outcome import matched


def test_score_must_reference_final_weights() -> None:
    row = dict(
        seed="51",
        layer="0",
        train="train",
        cal="cal",
        start="start",
        warm="warm",
        ce="1.23",
        accuracy="0.34",
        weights="final",
        held="held",
    )
    old = {**row, "ce": "1.4", "accuracy": "0.45"}
    matched(row, old)
    for key in ("weights", "warm", "cal", "start", "train", "seed", "layer"):
        with pytest.raises(ValueError, match="pair"):
            matched({**row, key: "unpaired"}, old)
    with pytest.raises(ValueError, match="score"):
        matched({**row, "ce": "nan"}, old)
