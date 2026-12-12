"""Unrestricted shortest paths from the singleton sets. No use of interval pruning."""

import signal
from collections import deque

from check import formula, letters, proposed


def length(n, i, j):
    rows = letters(n, i, j)
    rev = [
        [sum(1 << p for p, t in enumerate(row) if t == x) for x in range(1, n + 1)]
        for row in rows
    ]
    half = n // 2
    low = (1 << half) - 1

    def tab(row):
        out = [0]
        for x in row:
            out.extend([y | x for y in out])
        return out

    tables = [(tab(row[:half]), tab(row[half:])) for row in rev[:2]]
    source = 1 << (i - 1)
    target = 1 << (j - 1)
    top = (1 << n) - 1
    queue = deque([(1 << a, 0) for a in range(n)])
    seen = {x for x, _ in queue}
    while queue:
        x, d = queue.popleft()
        if x == top:
            return d
        for y in (
            tables[0][0][x & low] | tables[0][1][x >> half],
            tables[1][0][x & low] | tables[1][1][x >> half],
            x | source if x & target else x & ~source,
        ):
            if y and y not in seen:
                queue.append((y, d + 1))
                seen.add(y)
    return None


if __name__ == "__main__":
    signal.alarm(27)
    print("n ordered_pairs synchronizing maximum i j")
    for n in range(5, 21):
        if n == 6:
            continue
        count = 0
        maximum = -1
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                if i == j:
                    continue
                ans = length(n, i, j)
                if ans != formula(n, i, j):
                    raise ValueError((n, i, j, ans))
                if ans is not None:
                    maximum = max(ans, maximum)
                    count += 1
        i, j, value = proposed(n)
        if value != maximum or length(n, i, j) != value:
            raise ValueError((n, i, j, value))
        print(n, n * (n - 1), count, maximum, i, j, flush=True)
