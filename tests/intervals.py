"""Exact finite checks of (2) and (3), with a small cutoff to trigger deletion."""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

N, M, P = 2, 4, 3
ROWS = range(1 << N)
PAIRS = range(2 << N)
# Half-open intervals [a, b) in chronological order. Passes start at 1.
CHECKS = [(p, b, a) for p in range(1, P + 1) for b in range(1, M + 1) for a in range(b)]


def label(a, w):
    return (a << 1) + ((a & w).bit_count() & 1)


def run(seed, cutoff):
    random = Random(seed)
    F = {(j, i, z, y): random.randrange(2)
         for j, i, z, y in product(range(P), range(M), range(2), PAIRS)}

    def path(tape):
        z, path_rows = 0, []
        for j in range(P):
            states = [z]
            for i, y in enumerate(tape):
                z = F[j, i, z, y]
                states.append(z)
            path_rows.append(states)
        return path_rows

    def transcript(path_rows, p, b, a):
        return tuple(tuple(row[i] for row in path_rows[:p]) for i in (0, a, b))

    def pieces(check, tau):
        _, b, a = check
        u, v, z = tau
        return (0, a, u, v), (a, b, v, z), (b, M, z[:-1], u[1:])

    # q counts all reference strings. good counts correctly labelled strings
    # still alive on arrival. The denominators are 8^length and 4^length.
    def bad(q, good, length):
        return (good << length) > cutoff * q

    @cache
    def law(a, b, start, w):
        q = good = Counter({start: 1})
        for i in range(a, b):
            q_next, good_next = Counter(), Counter()
            for z, count in q.items():
                alive = not bad(count, good[z], i - a)
                for y in PAIRS:
                    t = tuple(F[j, i, s, y] for j, s in enumerate(z))
                    q_next[t] += count
                    if alive and y == label(y >> 1, w):
                        good_next[t] += good[z]
            q, good = q_next, good_next
        return q, good

    # One direct simulation per full reference tape, including all rereads.
    ref = Counter()
    for tape in product(PAIRS, repeat=M):
        visits = path(tape)
        for c in CHECKS:
            ref[c, transcript(visits, *c)] += 1

    # Keep every tied interval at the first failing step.
    first, stats = Counter(), Counter()
    for w in ROWS:
        for rows in product(ROWS, repeat=M):
            visits = path([label(a, w) for a in rows])
            alarms = 0
            for c in CHECKS:
                p, b, a = c
                if alarms and a == 0:
                    break
                tau = transcript(visits, *c)
                _, v, z = tau
                q, good = law(a, b, v, w)
                if bad(q[z], good[z], b - a):
                    first[c, tau, w] += 1
                    alarms += 1
                    stats["later_interior"] += int(p > 1 and 0 < a and b < M)
            stats["ties"] += int(alarms > 1)
            stats["tapes_with_alarm"] += int(alarms > 0)

    assert sum(ref.values()) == len(CHECKS) * len(PAIRS) ** M
    for (c, tau), observed in ref.items():
        for w in ROWS:
            ref_product = surviving = 1
            for i, j, enter, leave in pieces(c, tau):
                q, good = law(i, j, enter, w)
                ref_product *= q[leave]
                surviving *= good[leave]
            _, b, a = c
            _, v, z = tau
            q, good = law(a, b, v, w)
            bound = surviving if bad(q[z], good[z], b - a) else 0
            assert ref_product == observed, (seed, cutoff, c, tau)
            assert first[c, tau, w] <= bound, (seed, cutoff, c, tau, w)
            stats["strict"] += int(first[c, tau, w] < bound)
    assert all((c, tau) in ref for c, tau, w in first)
    stats["reference_classes"] = len(ref)
    stats["secret_classes"] = len(ref) * len(ROWS)
    stats["alarm_events"] = sum(first.values())
    return stats


if __name__ == "__main__":
    counts = Counter()
    for s, k in product(range(4), (1, 2)):
        counts.update(run(s, k))
    assert counts["later_interior"] and counts["ties"] and counts["strict"]
    for key in sorted(counts):
        print(key, counts[key])
