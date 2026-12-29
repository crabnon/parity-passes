"""Exhaustive check of projected solutions and the pair charge, using integer bit vectors."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from operator import xor

N, K, D = 3, 2, 3
VECTORS = range(1 << N)
BLOCKS = range(1 << K)
COEFFICIENTS = list(product(BLOCKS, repeat=D))


def dot(a, x):
    return (a & x).bit_count() & 1


def mul(matrix, x):
    return sum(dot(row, x) << j for j, row in enumerate(matrix))


def powers(matrix, x):
    result = [x]
    for _ in range(2 * D):
        result.append(mul(matrix, result[-1]))
    return result


def project(x):
    return x & ((1 << K) - 1)


def check(matrix):
    counts = Counter(matrices=1)
    orbit = [powers(matrix, x) for x in VECTORS]
    observe = [tuple(map(project, orbit[x][:D])) for x in VECTORS]
    images = [reduce(xor, (orbit[t][j] for j, t in enumerate(z))) for z in COEFFICIENTS]
    if len(set(images)) < len(VECTORS) or len(set(observe)) < len(VECTORS):
        return counts

    counts["both_ranks"] = 1
    counts["singular_with_both_ranks"] = int(any(mul(matrix, x) == 0 for x in VECTORS if x))
    # Each table row is applied to a block variable by linearity.
    blocks = [[project(orbit[t][i + 1]) for t in BLOCKS] for i in range(2 * D)]
    left = [tuple(reduce(xor, (blocks[i + j][t] for j, t in enumerate(z))) for i in range(D))
            for z in COEFFICIENTS]
    for extra in VECTORS:
        bottom = [[dot(extra, orbit[t][j]) for t in BLOCKS] for j in range(2 * D)]
        lookup = {}
        for h, z in enumerate(COEFFICIENTS):
            g = reduce(xor, (bottom[j][t] for j, t in enumerate(z)))
            key = (left[h], g)
            y = images[h]
            assert key == (observe[mul(matrix, y)], dot(extra, y))
            lookup.setdefault(key, h)
        labels = [(mul(matrix, x), dot(extra, x)) for x in VECTORS]
        charges = set()
        for x, (b, g) in enumerate(labels):
            key = (observe[b], g)
            assert key in lookup
            z = COEFFICIENTS[lookup[key]]
            state = 0
            block = list(BLOCKS)
            for t in z:
                state ^= block[t]
                block = [mul(matrix, v) for v in block]
            assert labels[state] == labels[x]
            if state != x:
                pair = tuple(sorted((x, state)))
                assert pair not in charges
                charges.add(pair)
        counts["compressed_systems"] += len(labels)
        collisions = sum(labels[x] == labels[y] for x, y in combinations(VECTORS, 2))
        assert len(charges) == len(VECTORS) - len(set(labels)) <= collisions
        counts["wrong_on_good_rows"] += len(charges)
        counts["collisions_on_good_rows"] += collisions
    return counts


def best_success(n, m):
    rows = range(1 << n)
    correct = sum(len({mul(matrix, x) for x in rows}) for matrix in product(rows, repeat=m))
    return Fraction(correct, len(rows) ** (m + 1))


if __name__ == "__main__":
    counts = Counter()
    for A in product(VECTORS, repeat=N):
        counts.update(check(A))
    assert counts["singular_with_both_ranks"] and counts["wrong_on_good_rows"]
    for key in sorted(counts):
        print(key, counts[key])
    for n in (1, 2, 3):
        at_n, extra = best_success(n, n), best_success(n, n + 1)
        print("dimension", n, "best at n and n+1", at_n, extra)
        assert (at_n >= Fraction(2, 3)) == (n < 3)
        assert extra >= Fraction(3, 4)
