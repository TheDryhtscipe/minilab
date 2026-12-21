"""Check all unordered disjoint pairs without counting complementary panels twice."""

from splits import agreement


def test_disjoint_reversed_and_tied() -> None:
    up = [float(i) for i in range(6)]
    data = [up] * 8 + [up[::-1]] * 8
    single, half = agreement(data)
    assert single.pairs == 120 and half.pairs == 6435
    assert abs(single.rho - (56 - 64) / 120) < 1e-12
    assert abs(single.hits - 56 / 120) < 1e-12
    # When both panels have four of each, both choose layer zero by tie break.
    assert abs(half.hits - 2450 / 6435) < 1e-12
    assert abs(half.rho - (2 * half.hits - 1)) < 1e-12
    assert agreement([up] * 16)[1].rho == 1
