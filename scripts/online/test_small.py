"""Check the exact second moment inside a nearest rounding cell."""

import numpy as np
import pytest
from small import adjust


def test_small_gradient_terms_only() -> None:
    g = np.array([[0.0, 0.25], [0.5, 2.0]])
    u = np.zeros((1, 1), dtype=np.int64)
    corrected, share = adjust(g, u, 0, 2)
    np.testing.assert_allclose(corrected, [0.25, 0.25**2 + 1 / 12])
    assert share == pytest.approx(0.75)
    smaller, rate = adjust(g, u, 1, 2)
    np.testing.assert_allclose(smaller, [1 / 48, 0.25**2 + 1 / 48])
    assert rate == pytest.approx(0.5)


def test_paired_summary_rejects_missing_or_repeated_rows() -> None:
    from small import paired

    source = dict(
        case="tiny", plan="joint", changed="0", bits="5", rms="3", lattice="2.5", error="2"
    )
    extra = dict(case="tiny", plan="joint", inside="0.25", adjusted="1.75")
    values = paired([source], [extra])
    assert values[0].continuous == 0.5
    assert values[0].lattice == 0.25
    assert values[0].adjusted == 0.125
    for rows in ([], [extra, extra], [{**extra, "plan": "tile"}], [{**extra, "inside": "nan"}]):
        with pytest.raises(ValueError):
            paired([source], rows)
