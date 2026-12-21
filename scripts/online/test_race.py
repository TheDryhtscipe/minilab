"""Check the online control schedule, data order, and branch charges."""

from unittest import TestCase

from race import action, choose, schedule, split_stream


def test_charge_and_data_continuity() -> None:
    for online, stop in ((True, 64), (False, 104)):
        seen: list[int] = []
        paid = 8
        for round_id in range(4):
            probes, tail = schedule(round_id, online)
            assert len(probes) == 6
            assert all(b - a == 2 for a, b in probes)
            assert len(set(probes)) == (1 if online else 6)
            seen.extend(i for a, b in (probes[:1] if online else probes) for i in range(a, b))
            seen.extend(range(*tail))
            paid += sum(b - a for a, b in probes) + tail[1] - tail[0]
        assert seen == list(range(8, stop))
        assert paid == 104
    assert schedule(2, False)[0][3] == (62, 64)
    assert choose([1.0, 0.0, 3.0, 0.0, 1.0, 1.0]) == 1
    with TestCase().assertRaises(ValueError):
        choose([0.0, 0.0, float("nan"), 0.0, 1.0, 0.0])


def test_random_control_keeps_the_same_layer_for_14_retained_steps() -> None:
    policy = [2, 3, 4, 5, 0, 1, 2]
    assert [action(policy, i) for i in (8, 21, 22, 49, 50, 63, 64, 103)] == [2, 2, 3, 4, 5, 5, 0, 2]
    assert split_stream(policy, 20, 32) == [(20, 22, 2), (22, 32, 3)]
    assert split_stream(policy, 92, 104) == [(92, 104, 2)]
