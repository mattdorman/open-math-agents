"""Replay the one-cut capacity formula on two real 33-point witnesses."""

from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_controls import convex_subsets, determinant, subset_mask
from check_nineteen_seed_cut import coordinates
from check_opposite_pair_lines import radial_order


def envelope(values):
    """Maximum over all submasks, keeping lexical index order."""
    result = values.copy()
    n = (len(result) - 1).bit_length()
    for i in range(n):
        bit = 1 << i
        for mask in range(len(result)):
            if mask & bit:
                result[mask] = max(result[mask], result[mask ^ bit])
    return result


def old_ranks(points, sign):
    size = 1 << len(points)
    forbidden = [0] * size
    for i, j, k in combinations(range(len(points)), 3):
        value = determinant(points[i], points[j], points[k])
        assert value
        if sign * value < 0:
            forbidden[subset_mask((i, j, k))] = 1
    forbidden = envelope(forbidden)
    return envelope([0 if forbidden[mask] else mask.bit_count() for mask in range(size)])


def seed_rank(points):
    """Length of the longest cup in one fixed ray order."""
    lengths = {}
    best = min(1, len(points))
    for i, j in combinations(range(len(points)), 2):
        lengths[i, j] = max([2] + [lengths[k, i] + 1 for k in range(i)
                                   if determinant(points[k], points[i], points[j]) > 0])
        best = max(best, lengths[i, j])
    return best


def check_restrictions(points, seed_order, cut):
    seed = [points[i] for i in seed_order]
    old = points[len(seed):]
    old_full = (1 << len(old)) - 1
    assert all(radial_order(z, points[:len(seed)]) == seed_order for z in old)
    for i, p in enumerate(seed):
        order = list(range(len(old)))
        assert radial_order(p, old) == (order if i < cut else order[::-1])

    rising, falling = old_ranks(old, 1), old_ranks(old, -1)
    sevens = [(mask & ((1 << len(seed)) - 1), mask >> len(seed)) for mask in convex_subsets(seed + old)
              if mask.bit_count() == 7]
    only_old = [0] * (old_full + 1)
    for seed_mask, old_mask in sevens:
        if not seed_mask:
            only_old[old_mask] = 1
    only_old = envelope(only_old)

    # Cover all prefix/suffix splits with one block empty, and restrict the
    # two blocks together so that every possible capacity test is exercised.
    seed_full = (1 << len(seed)) - 1
    left = (1 << cut) - 1
    right = seed_full ^ left
    selections = {0, left, right, seed_full}
    for i in range(len(seed)):
        selections.add(seed_full ^ (1 << i))
    for p in range(cut + 1):
        for q in range(len(seed)-cut + 1):
            selections.add(((1 << p)-1) | (((1 << q)-1) << cut))

    for chosen in sorted(selections):
        block = [p for i, p in enumerate(seed) if chosen & (1 << i)]
        lo = [p for i, p in enumerate(seed) if chosen & left & (1 << i)]
        hi = [p for i, p in enumerate(seed) if chosen & right & (1 << i)]
        rank, front, back = map(seed_rank, (block, lo, hi))
        available = [0] * (old_full + 1)
        for support, old_mask in sevens:
            if (support & ~chosen) == 0:
                available[old_mask] = 1
        actual = envelope(available)
        pure_seed = available[0]
        for mask in range(old_full + 1):
            predicted = bool(pure_seed or only_old[mask] or (mask and rank >= 6)
                             or front + rising[mask] >= 7 or back + falling[mask] >= 7)
            assert bool(actual[mask]) == predicted
    return len(selections), old_full+1


def main():
    first, _, _ = coordinates()
    old_reference = json.loads(Path(check_controls.__file__).with_name('thin_observer_points.json').read_text())
    first_order = radial_order(first[19], first[:19])
    for pts, order, cut in ((first, first_order, 2),
                            (old_reference['stationary'], old_reference['seed_order'], old_reference['cut'])):
        groups, masks = check_restrictions(pts, order, cut)
        print(f'{cut}|{len(order)-cut} cut: checked {groups} seed restrictions against all {masks} old subsets.')


if __name__ == '__main__':
    main()
