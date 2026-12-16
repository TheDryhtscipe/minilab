"""Exact ordered ClockedFive products by dyadic folding over GF(2).

Mask strings start at frame zero. The work depends on intermediate common
recurrence orders. No bound polynomial in the input alone is assumed.
"""

from dataclasses import dataclass
from math import gcd, lcm

type Planes = tuple[int, ...]  # 25 bit vectors, time zero in the low bit
type Action = tuple[int, ...]
IDENTITY = tuple(range(5))
ROT = (1, 2, 3, 4, 0)
CHANGED = (1, 3, 2, 4, 0)


def bits(x: int) -> list[int]:
    positions: list[int] = []
    while x:
        positions.append((x & -x).bit_length() - 1)
        x &= x - 1
    return positions


def times(a: Planes, b: Planes) -> Planes:
    """Compose a then b in parallel at every sampled frame."""
    out = [0] * 25
    for i in range(5):
        for j in range(5):
            for k in range(5):
                out[5 * i + j] ^= b[5 * i + k] & a[5 * k + j]
    return tuple(out)


@dataclass(frozen=True)
class Stream:
    order: int
    lags: tuple[int, ...]
    seed: Planes
    period: int  # a known multiple, never expanded by itself

    def samples(self, n: int) -> Planes:
        if n <= self.order:
            return tuple(x & ((1 << n) - 1) for x in self.seed)
        # Q = 1 + sum x^lag. Multiply the seed by Q modulo x^order to
        # get the numerator, then use 1/Q = Q(x) Q(x^2) Q(x^4) ... in GF(2).
        take = (1 << n) - 1
        head = (1 << self.order) - 1
        out: list[int] = []
        for x in self.seed:
            if not x:
                out.append(0)
                continue
            num = x
            for lag in self.lags:
                num ^= x << lag
            acc = num & head
            step = 1
            while step < n:
                prev = acc
                for lag in self.lags:
                    if lag * step < n:
                        acc ^= prev << (lag * step)
                acc &= take
                step *= 2
            out.append(acc)
        return tuple(out)

    def first(self) -> Action:
        return tuple(next(i for i in range(5) if self.seed[5 * i + j] & 1) for j in range(5))


def compress(data: Planes, bound: int, period: int) -> Stream:
    """First dependence among shifts restricted to bound consecutive rows.

    Called with 2*bound samples and a proved upper bound on the common order.
    FiveFold.certify makes this a test for the entire infinite stream.
    """
    take = (1 << bound) - 1
    basis: dict[int, tuple[int, int]] = {}
    active = [x for x in data if x]
    for d in range(bound + 1):
        row = 0
        for x in active:
            row = (row << bound) | ((x >> d) & take)
        coeff = 1 << d
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row, coeff
                break
            old, combination = basis[pivot]
            row ^= old
            coeff ^= combination
        else:
            assert d > 0  # permutation matrices cannot be the zero stream
            lags = tuple(d - i for i in bits(coeff ^ (1 << d)))
            return Stream(d, lags, tuple(x & ((1 << d) - 1) for x in data), period)
    raise ArithmeticError("inconsistent order bound")


def instruction(mask: str) -> Stream:
    if not mask or set(mask) - {"0", "1"}:
        raise ValueError("expected nonempty binary masks")
    p = len(mask)
    one = int(mask[::-1], 2)
    one |= one << p
    zero = ((1 << (2 * p)) - 1) ^ one
    return compress(
        tuple(
            (zero if ROT[j] == i else 0) | (one if CHANGED[j] == i else 0)
            for i in range(5)
            for j in range(5)
        ),
        p,
        p,
    )


def every_other(x: int, n: int) -> int:
    """Pack bits 0, 2, ..., 2n-2 into n consecutive positions."""
    return int(format(x, "b")[::-2][:n][::-1], 2)


@dataclass(frozen=True)
class Result:
    action: Action
    slot_orders: tuple[int, ...]
    block_orders: tuple[int, ...]
    max_bound: int


def solve(masks: list[str], n: int, *, limit: int | None = None) -> Result:
    """Compute the complete five-point action at frame n. Optional work guard."""
    if n < 0 or not masks:
        raise ValueError("expected n >= 0 and at least one instruction")
    peak = 0

    def guard(bound: int) -> int:
        nonlocal peak
        peak = max(peak, bound)
        if limit is not None and bound > limit:
            raise OverflowError(f"sample bound {bound} exceeds budget {limit}")
        return bound

    stream = Stream(1, (1,), tuple(int(i == j) for i in range(5) for j in range(5)), 1)
    slots: list[int] = []
    for mask in masks:
        guard(len(mask))
        b = instruction(mask)
        period = lcm(stream.period, b.period)
        d = guard(min(period, stream.order * b.order))
        stream = compress(times(stream.samples(2 * d), b.samples(2 * d)), d, period)
        slots.append(stream.order)
    orders = [stream.order]
    result = IDENTITY
    while n:
        # For an odd length consume the earliest block, then pair the rest.
        skip = n % 2
        if skip:
            first = stream.first()
            result = tuple(first[i] for i in result)
        n //= 2
        if not n:
            break
        period = stream.period // gcd(stream.period, 2)
        d = guard(min(period, stream.order**2))
        seq = stream.samples(4 * d + skip)
        even = tuple(every_other(x >> skip, 2 * d) for x in seq)
        odd = tuple(every_other(x >> (skip + 1), 2 * d) for x in seq)
        stream = compress(times(even, odd), d, period)
        orders.append(stream.order)
    return Result(result, tuple(slots), tuple(orders), peak)


def nor_product(masks: list[str], height: int, coins: int | None = None) -> tuple[Action, int]:
    """ONLY for frames equal to ClockedFive.compile of some tree of this height.

    No promise test. With no coins visit both children. With an h-bit string,
    use bit h-1 to choose the first child at height h and short-circuit NOR.
    Returns the whole product and the number of leaf frames read.
    """
    if height < 0 or not masks or any(not s or set(s) - {"0", "1"} for s in masks):
        raise ValueError("invalid masks or height")
    if coins is not None and (coins < 0 or coins.bit_length() > height):
        raise ValueError("expected one coin per level")

    def visit(base: int, h: int) -> tuple[bool, int]:
        if not h:
            j = 3
            for mask in masks:
                j = (ROT if mask[base % len(mask)] == "0" else CHANGED)[j]
            return j == 4, 1
        size = 1 << (4 * (h - 1))
        a, b = (7, 2) if coins is not None and (coins >> (h - 1)) & 1 else (2, 7)
        x, count = visit(base + a * size, h - 1)
        if coins is not None and x:
            return False, count
        y, extra = visit(base + b * size, h - 1)
        return not (x or y), count + extra

    ok, reads = visit(0, height)
    return (ROT if ok else IDENTITY), reads
