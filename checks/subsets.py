"""Exhaustive comparison with the full graph of nonempty subsets."""

import signal
from collections import deque
from math import gcd

from check import R, coordinate, letters


def exact(n, i, j):
    edges = [[] for _ in range(1 << n)]
    for row in letters(n, i, j):
        images = [0]
        for x in row:
            images.extend([y | (1 << (x - 1)) for y in images])
        for s, t in enumerate(images):
            edges[t].append(s)
    dist = [None] * (1 << n)
    q = deque(1 << h for h in range(n))
    for x in q:
        dist[x] = 0
    while q:
        s = q.popleft()
        for t in edges[s]:
            if dist[t] is None:
                dist[t] = dist[s] + 1
                q.append(t)
    return dist


def predict(n, i, j):
    p = coordinate(i)
    delta = (coordinate(j) - p) % n
    d = min(delta, n - delta)
    bits = {coordinate(x) % n: 1 << (x - 1) for x in range(1, n + 1)}
    cost = [float("inf")] * (1 << n)
    for x in bits.values():
        cost[x] = 0
    prefix = 1
    for k in range(2, n + 1):
        for x in range(n):
            gap = (x - p) % n
            tail = (
                min(2 * min(gap, n - gap), R(n, x + p + (k - 1) * delta))
                if k < n
                else 0
            )
            mask = sum(bits[(x + h * delta) % n] for h in range(k))
            cost[mask] = min(cost[mask], prefix + tail)
        prefix += 1 + min(2 * d, R(n, 2 * p + k * delta))
    for bit in bits.values():
        for s in range(1, 1 << n):
            cost[s] = min(cost[s], cost[s | bit])
    return cost


if __name__ == "__main__":
    signal.alarm(27)
    print("n automata subsets_checked")
    for n in range(3, 13):
        count = 0
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                if gcd(n, coordinate(i) - coordinate(j)) != 1:
                    continue
                a, b = exact(n, i, j), predict(n, i, j)
                for s in range(1, 1 << n):
                    m = s.bit_count()
                    q = (n + m - 1) // m
                    bound = (n - 1) ** 2 - (q - 1) * (2 * n - m * q - 1)
                    if a[s] != b[s] or a[s] > bound:
                        raise ValueError((n, i, j, s, a[s], b[s], bound))
                count += 1
        print(n, count, count * ((1 << n) - 1), flush=True)
