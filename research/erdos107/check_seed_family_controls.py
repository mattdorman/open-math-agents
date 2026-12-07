"""Replay the stationary mutation cube and its 13 shared old points in integer arithmetic."""
from itertools import combinations, product
from math import gcd
from functools import reduce
from collections import Counter
from pathlib import Path
import json


def turn(points, i, j, k):
    a, b, c = points[i], points[j], points[k]
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def quartets(points):
    good, bad = 0, set()
    for quartet in combinations(range(len(points)), 4):
        value = 1
        for triple in combinations(quartet, 3):
            value *= turn(points, *triple)
        assert value, "collinear triple"
        if value > 0:
            good += 1
        else:
            bad.add(quartet)
    for seven in combinations(range(len(points)), 7):
        assert any(part in bad for part in combinations(seven, 4)), "unblocked pure seven"
    return good


def fingerprint(points):
    degrees = [Counter() for _ in points]
    for i, j in combinations(range(len(points)), 2):
        left = sum(turn(points, i, j, k) > 0 for k in range(len(points)))
        level = min(left, len(points) - 2 - left)
        degrees[i][level] += 1
        degrees[j][level] += 1
    return sum(d[k] ** 2 for d in degrees for k in (4, 5))


def run(path):
    seed = json.loads(path.read_text())["points"][:19]
    divisor = reduce(gcd, (abs(x) for p in seed for x in p))
    seed = [tuple(x // divisor for x in p) for p in seed]
    old_data = [(1, 116), (3, 96), (4, 65), (5, 78), (11, 122), (10, 107), (7, 64),
                (9, 82), (12, 79), (13, 81), (6, -23), (8, -101), (2, -56)]
    old = [(3 * 10**15 * k + d, 10**15 * k) for k, d in old_data]
    quartets(old)
    seven = [3, 6, 7, 23, 29, 31, 19]
    signatures, convex_counts = set(), []
    for u, v, w in product(range(2), repeat=3):
        points = [(x - u * (i == 4) - v * (i == 7), y - 22 * w * (i == 9))
                  for i, (x, y) in enumerate(seed)]
        switched = {t for t in combinations(range(19), 3) if turn(points, *t) * turn(seed, *t) < 0}
        expected = {triple for bit, triple in zip((u, v, w), [(4, 6, 12), (2, 7, 8), (8, 9, 18)]) if bit}
        assert switched == expected
        val = fingerprint(points)
        assert val == 256 + 8 * u + 20 * v - 4 * w and val not in signatures
        signatures.add(val)
        convex_counts.append(quartets(points))
        cloud = points + old
        assert all(turn(cloud, *t) for t in combinations(range(32), 3))
        assert all(turn(cloud, 0, 1, r) > 0 for r in range(2, 19))
        assert all(turn(cloud, 0, 1, z) < 0 for z in range(19, 32))
        assert all(turn(cloud, 0, a, b) > 0 for a, b in combinations(range(19, 32), 2))
        crossed = {(r, z) for r in range(2, 19) for z in range(19, 32)
                   if turn(cloud, 0, r, z) < 0 < turn(cloud, 1, r, z)}
        assert crossed == {(2, 29), (2, 30), (2, 31)}
        assert all(turn(cloud, *t) > 0 for t in combinations(seven, 3))
    print("Checked eight inequivalent seed corners, three nonexceptional crossings per full example,")
    print("no pure seven on either side, and common cyclic order", seven)
    print("Positive-quartet counts in binary (u,v,w) order:", convex_counts)


if __name__ == "__main__":
    run(Path(__file__).with_name("seed_family_ranked.json"))
