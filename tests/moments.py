"""Check the centred increment and its binomial estimate with exact integers."""

from itertools import product

N = 3
SIZE = 1 << N
POWERS = (0, 1, 2, 3, 4, 7, 8, 64)
SIGNS = tuple(
    tuple(1 - 2 * (((a & w).bit_count() + b) % 2) for w in range(SIZE))
    for a, b in product(range(SIZE), (0, 1))
)


def check(g):
    # An increment is Delta multiplied by SIZE. The starting value is
    # (1 + E g) multiplied by the same number.
    steps = [sum(u * v for u, v in zip(g, row)) for row in SIGNS]
    start = SIZE + sum(g)
    assert max(map(abs, steps)) <= sum(g)
    assert sum(steps) == 0
    squares = sum(t * t for t in steps)
    assert squares == len(steps) * sum(u * u for u in g)
    for r in POWERS:
        coefficient = (1 << r) - 1 - r
        before = start**r
        after = 0
        for t in steps:
            value = (start + t)**r
            assert start**2 * value <= before * (
                start**2 + r * start * t + coefficient * t**2
            )
            after += value
        assert start**2 * after <= before * (len(steps) * start**2 + coefficient * squares)


if __name__ == "__main__":
    count = 0
    for weights in product((0, 1, 2), repeat=SIZE):
        check(weights)
        count += 1
    print("weight_functions", count)
    print("steps", count * len(SIGNS))
    print("pointwise_checks", count * len(SIGNS) * len(POWERS))
    print("average_checks", count * len(POWERS))
