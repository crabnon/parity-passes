"""Exact counts for uniform binary matrices in Section 3.1."""

from fractions import Fraction


def rank_counts(n: int, m: int) -> list[int]:
    """Count ordered lists of m rows in F₂ⁿ by rank."""
    if n < 0 or m < 0:
        raise ValueError("Dimensions must be nonnegative")
    counts = [1] + [0] * n
    for _ in range(m):
        # Exactly 2^r choices lie in the span. All others raise the rank.
        following = [0] * (n + 1)
        for r, count in enumerate(counts):
            following[r] += count * (1 << r)
            if r < n:
                following[r + 1] += count * ((1 << n) - (1 << r))
        counts = following
    return counts


def optimal_success(n: int, m: int) -> Fraction:
    """With unrestricted storage, guess one secret per distinct label string."""
    correct = sum(count << r for r, count in enumerate(rank_counts(n, m)))
    return Fraction(correct, 1 << (n * (m + 1)))
