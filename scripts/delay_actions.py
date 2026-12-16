"""Reproduce finite screens and negative controls for the delay-action proofs."""

from itertools import product
from math import prod

type Word = tuple[int, ...]


def tick(d: int, z: int, symbol: int, taps: tuple[int, int] | None = None) -> int:
    u, v = taps or (1, 1 << (d - 1))
    a = (z & u).bit_count() ^ (symbol >> 1)
    b = (z & v).bit_count() ^ symbol
    return ((z << 1) % (1 << d)) | (a & b & 1)


def run(d: int, z: int, word: Word) -> int:
    for c in word:
        z = tick(d, z, c)
    return z


def orbit(d: int, word: Word) -> Word:
    seen: list[int] = []
    z = 0
    while z not in seen:
        seen.append(z)
        z = run(d, z, word)
    return tuple(seen[seen.index(z) :])


def group(points: Word, gens: list[Word]) -> set[Word]:
    pending = [points]
    seen = {points}
    for x in pending:
        for g in gens:
            y = tuple(g[points.index(i)] for i in x)
            if y not in seen:
                seen.add(y)
                pending.append(y)
    return seen


def discover(d: int) -> tuple[Word, int]:
    # No supplied subset or coordinate map. Try all words of length < d,
    # choose a longest cycle through zero, then look for return permutations.
    words = [w for k in range(1, d) for w in product(range(4), repeat=k)]
    cycles = [orbit(d, w) for w in words]
    points = max((x for x in cycles if x[0] == 0), key=len)
    gens = [tuple(run(d, z, w) for z in points) for w in words]
    return points, len(group(points, [g for g in gens if set(g) == set(points)]))


def check_frame(flags: tuple[bool, ...]) -> None:
    frame = (2, 3) + tuple(c for ok in flags for c in (2 if ok else 0, 2)) + (3, 0)
    for s in (0, 1):
        assert run(2, s * 2, frame) == (0 if all(flags) else 2 * s)


def simulate(words: list[Word], horizon: int) -> tuple[int, list[int]]:
    # The two candidate block paths are restarted at EVERY cut, even after a collision.
    a = b = prev = 0
    cuts: list[int] = []
    for t in range(horizon):
        symbol = 0
        for w in words:
            symbol ^= w[t % len(w)]
        if symbol < 2:
            if a % 2 == b % 2:
                cuts.append(t)
            a, b = 0, 2 + (symbol ^ 1 ^ prev)
        else:
            a, b = tick(2, a, symbol), tick(2, b, symbol)
        prev = symbol >> 1
    assert cuts[0] == 1
    z = 0
    for t in range(horizon):
        c = 0
        for w in words:
            c ^= w[t % len(w)]
        z = tick(2, z, c)
    return z, cuts[1:]


def bank(p: Word, scopes: list[Word], masks: Word) -> list[Word]:
    width = 4 + 2 * len(scopes)
    words: list[Word] = [(3, 0, 2, 3) + (2, 2) * len(scopes)]
    for j, scope in enumerate(scopes):
        word = [0] * (width * prod(p[i] for i in scope))
        for t in range(4 + 2 * j, len(word), width):
            index = sum((t // width % p[i] == 1) << b for b, i in enumerate(scope))
            word[t] = 0 if (masks[j] >> index) & 1 else 2
        words.append(tuple(word))
    return words


def check_clocks() -> None:
    p = (2, 3, 5)
    wrong = 0
    for u, v in product(range(16), repeat=2):

        def ok(x: bool, y: bool, z: bool, *, u: int = u, v: int = v) -> bool:
            return bool((u >> (x + 2 * y)) & (v >> (y + 2 * z)) & 1)

        solutions = [k for k in range(prod(p)) if ok(*(k % q == 1 for q in p))]
        sat = any(ok(*x) for x in product((False, True), repeat=3))
        words = bank(p, [(0, 1), (1, 2)], (u, v))
        state, hits = simulate(words, 8 * prod(p) + 2)
        assert hits == [8 * (k + 1) + 1 for k in solutions]
        assert (state == 0) == sat
        wrong += ((state & 1) == 0) != sat
    assert wrong > 0
    print("256 local systems, wrong-cell disagreements", wrong)
    assert simulate(bank((2, 2), [(0,), (1,)], (1, 2)), 34)[0] == 2
    assert simulate(bank((2, 3), [(0,), (1,)], (1, 2)), 50)[0] == 0


def test_five() -> None:
    # Independently synthesise equal-length words by forward products.
    points = orbit(4, (3, 0, 0))
    codes: dict[Word, Word] = {points: ()}
    for _ in range(20):
        codes = {
            tuple(run(4, z, (3, 0, b)) for z in x): w + (b,)
            for x, w in codes.items()
            for b in (0, 1)
        }
        if len(codes) == 120:
            break
    assert len(codes) == 120
    n = len(codes[points])
    # All ordered pairs of permutations over all five incoming states.
    for u, v in product(codes, repeat=2):
        for i, z in enumerate(points):
            seq = codes[u] + codes[v]
            y = run(4, z, tuple(c for b in seq for c in (3, 0, b)))
            assert y == v[points.index(u[i])]
    # Distinct clocks drive the slots. Compare all 30 frames at each boundary.
    masks = [(1, 0), (0, 1, 1), (1, 0, 0, 0, 1)]
    w = 3 * len(masks)
    registers: list[Word] = []
    for j, mask in enumerate(masks):
        arr = [0] * (w * len(mask))
        for k, b in enumerate(mask):
            start = k * w + 3 * j
            arr[start : start + 3] = [3, 0, b]
        registers.append(tuple(arr))
    wrong = 0
    for z in points:
        y = bad = z
        i = points.index(z)
        for k in range(30):
            for t in range(w * k, w * (k + 1)):
                c = 0
                for reg in registers:
                    c ^= reg[t % len(reg)]
                y = tick(4, y, c)
                bad = tick(4, bad, c, (1, 4))
            for mask in masks:
                i = (i + 1) % 5
                if mask[k % len(mask)] and i in (2, 3):
                    i = 5 - i
            assert y == points[i]
            wrong += y != bad
    assert wrong > 0
    print("S5 common block count", n, "wrong-delay disagreements", wrong)


def main() -> None:
    for d in range(2, 6):
        points, size = discover(d)
        assert len(points) == d + 1
        assert size == (6, 24, 120, 720)[d - 2]
        print(d, points, size)
    for m in range(9):
        for flags in product((False, True), repeat=m):
            check_frame(flags)
    check_clocks()
    test_five()


if __name__ == "__main__":
    main()
