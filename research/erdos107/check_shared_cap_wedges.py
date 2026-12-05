"""Replay unique shared caps and a 17-plus-13 drawing requiring both sides."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from check_angular_exceptions import adjacent_swap, angular_word, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_local_swap_windows import admits_cuts


def shared_caps(points, slot):
    # The first two points are the anchors. The side labels follow the first
    # anchor's angular order, so all negative consecutive turns define a cap.
    labels = [i for i in range(2, len(points)) if i not in (2 + slot, 3 + slot)]
    return [
        six for six in combinations(labels, 6)
        if all(determinant(*(points[i] for i in triple)) < 0 for triple in combinations(six, 3))
    ]


def side_avoids(points):
    family = convex_subsets(points)
    return all(mask.bit_count() < 7 and (mask.bit_count() != 6 or mask & 3 != 3)
               for mask in family)


def all_windows_fail(points, slot):
    twins = (slot + 2, slot + 3)

    @cache
    def passes(labels):
        return admits_cuts(points[:2] + [points[i] for i in labels])

    tested = 0
    for left in combinations(range(2, twins[0]), 2):
        for right in combinations(range(twins[1] + 1, len(points)), 2):
            labels = (*left, *twins, *right)
            assert not all(passes(labels[i:i + 4]) for i in range(3))
            tested += 1
    return tested


def main():
    positions, cases = set(), 0
    for reflect_six, reflect_all in product((False, True), repeat=2):
        base = sixteen_points(reflect_six, reflect_all)
        for slot in range(2, 14):
            points = split_point(base, slot)
            if side_avoids(points):
                assert len(shared_caps(points, slot)) == 1
                positions.add(slot)
                cases += 1
    assert cases == 24 and positions == set(range(2, 14))

    slot = 7
    side = split_point(sixteen_points(False, False), slot)
    a, c = side[:2]
    labels = range(2, 19)
    assert all(determinant(a, c, side[i]) > 0 for i in labels)
    assert all(determinant(a, side[i], side[j]) > 0 for i, j in combinations(labels, 2))
    assert angular_word(side, 0, 1, labels) == adjacent_swap(17, slot)
    assert side_avoids(side)
    assert all_windows_fail(side, slot) == 588
    cap_indices, = shared_caps(side, slot)
    assert cap_indices == tuple(range(13, 19))

    # Removing the last cap vertex keeps the swap interior but destroys
    # every six-cap avoiding both exceptional labels.
    short = side[:-1]
    assert angular_word(short, 0, 1, range(2, 18)) == adjacent_swap(16, slot)
    assert side_avoids(short) and not shared_caps(short, slot)

    cap = [side[i] for i in cap_indices]
    rise = min((q[1] - p[1]) // (q[0] - p[0]) for p, q in zip(cap, cap[1:]))
    length = 100 * a[1]
    height = (50 * rise - 140) * length // 50
    # One affine image of thirteen vertices of the same known construction.
    # The gap in the source indices separates the last two visibility classes.
    old = [(length + x + 1, height + 29 * length * x // 50 + y + 3)
           for i, (x, y) in enumerate(sixteen_points(False, False)) if i <= 8 or i >= 12]
    assert len(old) == 13 and all(determinant(a, c, z) < 0 for z in old)
    assert all(determinant(*triple) for triple in combinations(side + old, 3))
    assert max(mask.bit_count() for mask in convex_subsets([a, c, *old])) == 6

    def edge_mask(z):
        return sum(1 << e for e in range(6) if determinant(cap[e], cap[(e + 1) % 6], z) > 0)

    masks = [edge_mask(z) for z in old]
    assert Counter(masks) == {32: 5, 48: 4, 28: 4}
    lowest = min(range(6), key=lambda i: determinant(a, c, cap[i]))
    assert lowest == 5
    populations = []
    for edge in (lowest - 2, lowest - 1, lowest):
        pair = (1 << (edge % 6)) | (1 << ((edge + 1) % 6))
        populations.append(sum((mask & pair) == pair for mask in masks))
    assert populations == [4, 4, 0]
    individual = [127 in convex_subsets([*cap, z]) for z in old]
    assert individual == [mask.bit_count() == 1 for mask in masks]
    assert sum(individual) == 5
    print('All 24 one-sided obstructions have exactly one shared six-cap across all twelve interior slots.')
    print('At slot 8, all 588 flank choices fail. Dropping one cap vertex leaves no shared six-cap.')
    print('With 13 opposite points the three wedge counts are 4, 4, 0. Exactly five complete the cap.')
    print('Each side with both anchors has convex size at most six.')


if __name__ == '__main__':
    main()
