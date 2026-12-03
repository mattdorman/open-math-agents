"""Verify the exhibited integer sharpness family through a chosen polygon size."""
from itertools import combinations
import sys


def area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def chart(n):
    base = [(0, 0), (1, 2), (2, 1), (3, -2), (4, 0)]
    return base + [(j, (j - 4) * (j + 6)) for j in range(5, n)]


def pair_ranks(points):
    left, right = {}, {}
    for j in range(len(points)):
        for i in range(j):
            left[i, j] = max([2] + [
                left[k, i] + 1 for k in range(i)
                if area(points[k], points[i], points[j]) > 0
            ])
    for i in reversed(range(len(points))):
        for j in range(i + 1, len(points)):
            right[i, j] = max([2] + [
                right[j, k] + 1 for k in range(j + 1, len(points))
                if area(points[i], points[j], points[k]) > 0
            ])
    return left, right


def verify(n):
    h = (0, 8)
    x = chart(n)
    assert all(area(h, x[i], x[j]) > 0 for i, j in combinations(range(n), 2))
    points = [h] + x
    turns = {t: area(*(points[i] for i in t)) for t in combinations(range(n + 1), 3)}
    assert all(turns.values())
    for i, j, k in combinations(range(n), 3):
        if k >= 5:
            assert area(x[i], x[j], x[k]) > 0
    for p in combinations(range(n + 1), n):
        assert any(
            turns[i, j, k] * turns[i, j, l] * turns[i, k, l] * turns[j, k, l] < 0
            for i, j, k, l in combinations(p, 4)
        )
    p = [i for i in range(n) if i != 3]
    assert area(x[p[0]], x[3], x[p[-1]]) > 0
    left, right = pair_ranks(x)
    ranks = [left[i, j] + right[j, k] for i, j, k in zip(p, p[1:], p[2:])]
    assert min(ranks) == n - 1
    assert left[p[-2], p[-1]] == n - 2
    return ranks


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    assert top >= 5
    for n in range(5, top + 1):
        ranks = verify(n)
        print(f"n={n}, minimum {min(ranks)}, ordered sums {ranks}")
