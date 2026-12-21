"""Verify cost and failure lengths over the original prediction band."""

import pytest
from coverage_report import segment, validate_curve


def test_either_branch_can_fail() -> None:
    t = segment(0.004, 0.008, 0.005, 0.006, 0.002)
    assert (t.width, t.spent, t.failed) == pytest.approx((0.004, 0.001, 0.001))
    t = segment(0.004, 0.008, 0.006, 0.005, 0.0045)
    assert t.failed == pytest.approx(0.0005)
    clipped = segment(0.0009, 0.0015, 0.002, 0.003, 0.0014)
    assert (clipped.width, clipped.spent, clipped.failed) == pytest.approx((0.0005, 0.0005, 0.0004))
    assert segment(0.2, 0.4, 0.22, 0.3, 0.13).width == 0


def test_match_neighbour_levels() -> None:
    rows = [
        dict(
            bits=str(p),
            base="1",
            rms=str(2.0**-p),
            previous=str(2.0 ** (1 - p)),
            error=str(2.0**-p),
            extra=str(2.0 ** (-p - 1)),
            lattice=str(2.0**-p),
            energy=str(2.0**-p),
        )
        for p in (4, 5, 6)
    ]
    assert len(validate_curve(rows)) == 3
    rows[0]["extra"] = "0.09"
    with pytest.raises(ValueError, match="level"):
        validate_curve(rows)
    rows[0]["extra"] = rows[1]["error"]
    rows[2]["energy"] = "nan"
    with pytest.raises(ValueError, match="finite"):
        validate_curve(rows)


def test_inconsistent_base_and_duplicate_digest() -> None:
    from pathlib import Path

    from coverage_report import validate
    from transfer.ranks import read

    rows = read(Path(__file__).parent / "results/panel.csv")
    validate(rows)
    key = rows[0]["case"]
    for r in rows:
        if r["case"] == key:
            r["base"] = "1e-30"
    with pytest.raises(ValueError, match="base"):
        validate(rows)
    rows = read(Path(__file__).parent / "results/panel.csv")
    for r in rows:
        if r["case"] == key:
            r["source"] = rows[-1]["source"]
    with pytest.raises(ValueError, match="digest"):
        validate(rows)
