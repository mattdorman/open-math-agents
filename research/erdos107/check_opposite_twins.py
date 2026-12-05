"""Replay the sharp four-observer test on exact integer splits of the 32-point control."""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json

from check_angular_exceptions import adjacent_swap, angular_word
from check_controls import convex_subsets, determinant, subset_mask
from check_local_swap_windows import admits_cuts


def split_point(after, before, root, left, right):
    """Put a nearby twin on the line from the chosen vertex to the chord midpoint."""
    dx = after[left][0] + after[right][0] - 2 * after[root][0]
    dy = after[left][1] + after[right][1] - 2 * after[root][1]
    scale = 1
    for points in (after, before):
        for i, j in combinations((k for k in range(len(points)) if k != root), 2):
            x, y = points[i]
            u, v = points[j]
            change = (u - x) * dy - (v - y) * dx
            base = determinant(points[i], points[j], points[root])
            scale = max(scale, 1 + abs(change) // abs(base))

    def extend(points):
        result = [(scale * x, scale * y) for x, y in points]
        x, y = result[root]
        return [*result, (x + dx, y + dy)]

    return extend(after), extend(before)


def window_counts(points, left, right, order, slot, cache):
    def splits(four):
        frame = [points[i] for i in (left, right, *four)]
        signs = tuple(determinant(*tri) > 0 for tri in combinations(frame, 3))
        if signs not in cache:
            cache[signs] = admits_cuts(frame)
        return cache[signs]

    twin_pair = tuple(order[slot:slot + 2])
    counts = Counter()
    for before in combinations(order[:slot], 2):
        for after in combinations(order[slot + 2:], 2):
            six = before + twin_pair + after
            counts[tuple(splits(six[i:i + 4]) for i in range(3))] += 1
    return counts


def verify(directory):
    data = json.loads((Path(directory) / 'mutation_saturation.json').read_text())
    points = [tuple(p) for p in data['points']]
    left, moving, right = (data['source_labels'].index(i) for i in (9, 11, 12))
    before = points.copy()
    before[moving] = points[moving][0], -908315554
    n = len(points)
    assert max(s.bit_count() for s in convex_subsets(points)) == 6
    sides = [i for i in range(n) if i not in (left, moving, right)
             and determinant(points[right], points[left], points[i]) > 0]
    old = [i for i in range(n) if i not in (left, moving, right, *sides)]
    order = sorted(sides, key=lambda k: sum(determinant(points[right], points[i], points[k]) > 0 for i in sides))
    assert len(order) == 16 and angular_word(points, right, left, order) == list(range(16))
    assert old == [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15]
    cliques = (old[:6], old[6:9], old[9:])
    pairs = {subset_mask(pair) for block in cliques for pair in combinations(block, 2)}
    assert len(pairs) == 24
    old_mask = subset_mask(old)
    anchors = subset_mask((left, right))
    masks = {}
    hard = []
    for slot in range(2, 14):
        root = order[slot]
        post, pre = split_point(points, before, root, left, right)
        changed = []
        for tri in combinations(range(n + 1), 3):
            start = determinant(*(pre[i] for i in tri))
            end = determinant(*(post[i] for i in tri))
            assert start != 0 and end != 0
            if (start > 0) != (end > 0):
                changed.append(set(tri))
        assert changed == [{left, moving, right}]
        rays = [*order, n]
        directed = sorted(rays, key=lambda k: sum(determinant(post[right], post[i], post[k]) > 0 for i in rays))
        assert angular_word(post, right, left, directed) == adjacent_swap(17, slot)
        windows = window_counts(post, right, left, directed, slot, masks)
        assert sum(windows.values()) == comb(slot, 2) * comb(15 - slot, 2)

        family = convex_subsets(post)
        stationary = [m for m in family if not m & (1 << moving)]
        assert not any(m.bit_count() == 6 and m & anchors == anchors and not m & old_mask for m in stationary)
        sevens = [m for m in stationary if m.bit_count() == 7]
        assert sevens and all(m & (1 << root) and m & (1 << n) for m in sevens)
        supports = {m & old_mask for m in sevens}
        minimal = {m for m in supports if not any(h != m and h & m == h for h in supports)}
        if minimal == {0}:
            continue
        hard.append(slot + 1)
        assert windows[True, True, True] == 0 and minimal == pairs
        for four in combinations(old, 4):
            available = subset_mask(four)
            assert any(h & available == h for h in minimal)
        for k in cliques[0]:
            for l in cliques[1]:
                for m in cliques[2]:
                    selected = subset_mask((k, l, m))
                    assert not any(h & selected == h for h in minimal)

    assert hard == [7, 8, 9, 11, 12, 14]
    print(f'All twelve interior splits are legal. Six failed-window positions require observers: {hard}.')
    print('At each, all 715 observer quartets force a stationary seven. The 72 triples meeting all three groups miss every seven.')


if __name__ == '__main__':
    verify(Path(__file__).resolve().parent)
