"""Count shortest reset words by forward BFS on the original labels. Python 3.10+."""

from collections import deque
from math import gcd


def shortest(n, i, j):
    letters = [list(range(n)) for _ in range(3)]
    for perm, start in zip(letters, (1, 0)):
        for x in range(start, n - 1, 2):
            perm[x], perm[x + 1] = x + 1, x
    letters[2][i - 1] = j - 1
    full = frozenset(range(n))
    distance, count, queue = {full: 0}, {full: 1}, deque([full])
    best, total = None, 0
    while queue:
        s = queue.popleft()
        k = distance[s]
        if best is not None and k > best:
            break
        if len(s) == 1:
            best, total = k, total + count[s]
            continue
        for perm in letters:
            t = frozenset(perm[x] for x in s)
            if t not in distance:
                queue.append(t)
                distance[t], count[t] = k + 1, 0
            if distance[t] == k + 1:
                count[t] += count[s]
    return best, total


def check(n):
    def xi(i):
        return (-1 if i % 2 else 1) * (i // 2)

    lengths = {}
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i == j:
                continue
            length, words = shortest(n, i, j)
            p, u = xi(i), xi(j) - xi(i)
            if gcd(n, u) != 1:
                assert length is None and words == 0
                continue
            d = min(u % n, -u % n)

            def cost(c, d=d):
                return min(2 * d, (2 * c - 1) % (2 * n), (1 - 2 * c) % (2 * n))

            expected = n - 1 + 2 * d * (n - d) - cost(2 * p) - cost(2 * p + u)
            assert (length, words) == (expected, 1), (n, i, j, length, words)
            lengths[i, j] = length
    d = max(x for x in range(1, (n + 1) // 2) if gcd(n, x) == 1)
    pairs = {(x, 2 * d + 1 - x) for x in range(1, d + 1)}
    pairs |= {(n + 1 - x, n + 1 - y) for x, y in pairs}
    maximum = max(lengths.values())
    assert maximum == n - 1 + 2 * d * (n - 1 - d)
    assert pairs == {ij for ij, length in lengths.items() if length == maximum}
    return len(lengths)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    print("n  pairs  synchronizing")
    for n in range(3, 15):
        print(n, n * (n - 1), check(n))
