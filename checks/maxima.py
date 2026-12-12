"""Test the short proof against direct forward BFS on the original labels."""

from math import gcd
from signal import alarm

from check import bfs, coordinate, proposed


def maximizers(n):
    d = max(x for x in range(1, n // 2 + 1) if gcd(n, x) == 1)
    pairs = set()
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            p = coordinate(i)
            step = (coordinate(j) - p) % n
            if step not in (d, n - d):
                continue
            start = 4 * p - 1 if step == d else 4 * p - 1 - 2 * d
            if 0 < (-start) % (2 * n) < 2 * d:
                pairs.add((i, j))
    return d, pairs


def check_maxima(n):
    thresholds = {}
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i != j:
                val = bfs(n, i, j)
                if val is not None:
                    thresholds[i, j] = val
    best = max(thresholds.values())
    actual = {pair for pair, cost in thresholds.items() if cost == best}
    d, predicted = maximizers(n)
    left = {(i, 2 * d + 1 - i) for i in range(1, d + 1)}
    right = {(n + 1 - i, n + 1 - j) for i, j in left}
    if (
        actual != left | right
        or predicted != actual
        or len(actual) != 2 * d
        or 2 * best != n * n - 1 - (n - 1 - 2 * d) ** 2
    ):
        raise ValueError((n, d, best, actual, predicted))
    if n >= 5 and n != 6:
        i, j, value = proposed(n)
        if (i, j) not in actual or value != best:
            raise ValueError((n, i, j, best, value))
    print(
        n,
        n * (n - 1),
        d,
        best,
        len(actual),
        " ".join(f"{i}->{j}" for i, j in sorted(actual)),
        flush=True,
    )


if __name__ == "__main__":
    alarm(27)
    print("n tested d_max threshold count maximizing_ordered_pairs")
    for n in range(3, 14):
        check_maxima(n)
