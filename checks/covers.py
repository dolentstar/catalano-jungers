"""Check subset costs on original labels by reverse BFS in the power automaton."""

from collections import defaultdict, deque
from math import gcd


def distances(n, i, j):
    def swap(x, parity):
        y = x + (1 if x % 2 == parity else -1)
        return y if 1 <= y <= n else x

    letters = [lambda x: swap(x, 0), lambda x: swap(x, 1), lambda x: j if x == i else x]
    edges = defaultdict(list)
    for mask in range(1, 1 << n):
        for f in letters:
            target = 0
            for x in range(1, n + 1):
                if mask & (1 << (x - 1)):
                    target |= 1 << (f(x) - 1)
            edges[target].append(mask)
    dist = {1 << x: 0 for x in range(n)}
    queue = deque(dist)
    while queue:
        v = queue.popleft()
        for w in edges[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def check(n):
    xi = {x: ((x // 2) * (-1) ** x) % n for x in range(1, n + 1)}
    bit = {v: 1 << (x - 1) for x, v in xi.items()}
    checked = 0
    for i, p in xi.items():
        for j, q in xi.items():
            u = (q - p) % n
            if gcd(u, n) != 1:
                continue
            dist = distances(n, i, j)

            def reflection(c):
                return min((2 * c - 1) % (2 * n), (1 - 2 * c) % (2 * n))

            def translation(v):
                return 2 * min(v % n, -v % n)

            costs = [n * n + 1] * (1 << n)
            price = 1
            for k in range(2, n + 1):
                for x in range(n):
                    mask = sum(bit[(x + r * u) % n] for r in range(k))
                    value = price + min(
                        translation(x - p), reflection(x + p + (k - 1) * u)
                    )
                    costs[mask] = min(costs[mask], value)
                price += 1 + min(translation(u), reflection(2 * p + k * u))
            for mask in range((1 << n) - 1, 0, -1):
                m = mask.bit_count()
                if m == 1:
                    continue
                q = (n + m - 1) // m
                bound = (n - 1) ** 2 - (q - 1) * (2 * n - m * q - 1)
                assert costs[mask] == dist[mask] <= bound, (n, i, j, mask)
                checked += 1
                for flag in bit.values():
                    if mask & flag:
                        costs[mask ^ flag] = min(costs[mask ^ flag], costs[mask])
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    print("n  subsets across synchronizing choices")
    for n in range(3, 11):
        print(n, check(n))
