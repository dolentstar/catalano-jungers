"""Independent forward subset BFS against the proposed closed formula, Python 3.10+."""

import signal
from collections import deque
from math import gcd


def coordinate(x):
    return x // 2 if x % 2 == 0 else -(x // 2)


def R(n, c):
    return min((2 * c - 1) % (2 * n), (1 - 2 * c) % (2 * n))


def formula(n, i, j):
    a = coordinate(i)
    delta = (coordinate(j) - a) % n
    if gcd(n, delta) != 1:
        return None
    d = min(delta, n - delta)
    score = (
        n
        - 1
        + 2 * d * (n - d)
        - min(2 * d, R(n, 2 * a))
        - min(2 * d, R(n, 2 * a + delta))
    )
    assert score == n - 1 + sum(
        min(2 * d, R(n, 2 * a + k * delta)) for k in range(2, n)
    )
    return score


def proposed(n):
    if n % 2:
        return (n - 1) // 2, (n + 1) // 2, (n * n - 1) // 2
    if n % 4 == 0:
        return 1, n - 2, (n * n - 2) // 2
    return 1, n - 4, (n * n - 10) // 2


def letters(n, i, j):
    # Original 1-based labels, no dihedral relabelling.
    a = list(range(1, n + 1))
    b = a.copy()
    c = a.copy()
    for p in range(1, n - 1, 2):
        a[p], a[p + 1] = a[p + 1], a[p]
    for p in range(0, n - 1, 2):
        b[p], b[p + 1] = b[p + 1], b[p]
    c[i - 1] = j
    return a, b, c


def bfs(n, i, j):
    ops = letters(n, i, j)
    start = frozenset(range(1, n + 1))
    seen = {start}
    q = deque([(start, 0)])
    while q:
        s, l = q.popleft()
        if len(s) == 1:
            return l
        for op in ops:
            y = frozenset(op[u - 1] for u in s)
            if y not in seen:
                seen.add(y)
                q.append((y, l + 1))
    return None


def check(n):
    maximum = -1
    count = 0
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i == j:
                continue
            val = bfs(n, i, j)
            if val != formula(n, i, j):
                raise ValueError((n, i, j, val, formula(n, i, j)))
            if val is not None:
                maximum = max(maximum, val)
                count += 1
    i, j, target = proposed(n)
    if maximum != target or formula(n, i, j) != target:
        raise ValueError((n, maximum, target))
    print(n, n * (n - 1), count, maximum, i, j, flush=True)


if __name__ == "__main__":
    signal.alarm(27)
    print("n ordered_pairs synchronizing maximum i j")
    for n in range(5, 14):
        if n != 6:
            check(n)
