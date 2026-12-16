"""Exact differential checks of the periodic five-state product."""

from itertools import product

from five_fold import solve


def direct(masks: list[str], n: int) -> tuple[int, ...]:
    out: list[int] = []
    for start in range(5):
        y = start
        for k in range(n):
            for mask in masks:
                y = (y + 1) % 5
                if mask[k % len(mask)] == "1" and y in (2, 3):
                    y = 5 - y
        out.append(y)
    return tuple(out)


def check() -> None:
    words = ["0", "1", "01", "10", "100", "1101", "10110"]
    wrong = count = 0
    for left, right in product(words, repeat=2):
        masks = [left, right]
        for n in [*range(10), 17, 30, 63, 129]:
            want = direct(masks, n)
            assert solve(masks, n).action == want
            wrong += want != direct(masks[::-1], n)
            count += 1
    assert wrong
    print(count, "comparisons;", wrong, "changed under slot reversal")


def swap_word(test: str, j: int) -> list[str]:
    # ClockedFive.switches, indexed by the lower endpoint of the swap
    return [test if i == (1, 0, 4, 3)[j] else "0" for i in range(5)]


def easy(primes: list[int], n: int) -> None:
    # H(k+1) s^parity(k) H(k)^-1. H alternates between id and rotation.
    masks: list[str] = []
    for j in range(4):
        masks.extend(swap_word("01", j))
    for p in primes:
        masks.extend(swap_word("1" + "0" * (p - 1), 0))
    for j in reversed(range(4)):
        masks.extend(swap_word("10", j))
    answer = solve(masks, n, limit=200_000)
    parity = sum((n + p - 1) // p for p in primes) % 2
    want = tuple(((1 - i if parity and i < 2 else i) + n % 2) % 5 for i in range(5))
    assert answer.action == want
    if n < 1000:
        assert direct(masks, n) == want
    print(
        "noncommuting",
        primes,
        n,
        "m",
        len(masks),
        "bits",
        sum(map(len, masks)),
        "action",
        answer.action,
        "peak slot",
        max(answer.slot_orders),
        "peak block",
        max(answer.block_orders),
        "max D",
        answer.max_bound,
    )


def promised() -> None:
    from five_fold import nor_product

    unit = tuple(range(5))
    cycle = (1, 2, 3, 4, 0)
    codes = {unit: ""}
    for _ in range(13):
        codes = {
            tuple((5 - j if b and j in (2, 3) else j) for j in ((i + 1) % 5 for i in perm)): word
            + str(b)
            for perm, word in codes.items()
            for b in (0, 1)
        }
    assert len(codes) == 120

    def compile_word(leaves: tuple[bool, ...]) -> list[tuple[int, ...]]:
        if len(leaves) == 1:
            return [cycle if leaves[0] else unit]
        mid = len(leaves) // 2
        x = compile_word(leaves[:mid])
        y = compile_word(leaves[mid:])

        def pad(p: tuple[int, ...]) -> list[tuple[int, ...]]:
            return [p] + [unit] * (len(x) - 1)

        return (
            pad(unit)
            + pad((0, 2, 1, 4, 3))
            + x * 4
            + pad((1, 3, 4, 2, 0))
            + y * 4
            + pad((0, 3, 1, 2, 4))
            + x
            + pad((0, 1, 3, 4, 2))
            + y
            + pad((4, 0, 2, 3, 1))
        )

    checked = broken = 0
    for h in range(4):
        for leaves in product([False, True], repeat=2**h):
            w = compile_word(leaves)
            masks = ["".join(col) for col in zip(*(codes[f] for f in w), strict=True)]
            want = direct(masks, 16**h)
            assert nor_product(masks, h) == (want, 2**h)
            for coins in range(2**h):
                got, cost = nor_product(masks, h, coins)
                assert got == want and 1 <= cost <= 2**h
            checked += 1
            if h:
                # A different first letter violates the promise at an unread frame.
                corrupt = [bit + s[1:] for bit, s in zip(codes[cycle], masks, strict=True)]
                assert nor_product(corrupt, h)[0] != direct(corrupt, 16**h)
                broken += 1
    print(checked, "tree examples;", broken, "promise violations detected by comparison")


def pulse(primes: list[int]) -> None:
    from math import lcm

    def bank(ps: list[int]) -> list[str]:
        if len(ps) == 1:
            return ["0" * (ps[0] - 1) + "1"] * 4 + ["0"]
        mid = len(ps) // 2
        x, y = bank(ps[:mid]), bank(ps[mid:])
        return (
            list("1001")
            + x
            + list("010010")
            + list("11")
            + y
            + list("11")
            + list("0011")
            + x
            + list("11000")
            + list("0101")
            + y
            + list("001010")
        )

    masks = bank(primes)
    period = lcm(*primes)
    assert len(masks) + 11 == 16 * len(primes) ** 2
    for n in [period - 1, period, 2 * period + 1, 10**45 + 39]:
        got = solve(masks, n, limit=1000)
        assert got.block_orders[0] == period
        assert got.action == tuple((i + n // period) % 5 for i in range(5))
        if n < 1000:
            assert got.action == direct(masks, n)
    print("pulse", primes, "m", len(masks), "order", period)


if __name__ == "__main__":
    check()
    easy([3, 5, 7], 97)
    easy([3, 5, 7, 11, 13, 17, 19, 23, 29], 10**9 + 7)
    pulse([2, 3, 5, 7])
    promised()
