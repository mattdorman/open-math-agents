"""A zero-crossing wall with a sharp five-observer guarantee in a common cap wedge."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

from check_angular_exceptions import sixteen_points, split_point
from check_controls import convex_subsets, determinant, subset_mask
from check_failed_windows import chart
from check_opposite_pair_lines import radial_order
from check_shared_cap_wedges import shared_caps
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall


SEED_ORDER = (1, 0, 4, 3, 2, 6, 7, 5, 9, 10, 11, 8, 12, 14, 15, 13, 16, 17, 18)
LEFT = (1, 4, 6)
MIDDLE = (7, 5, 9, 11)
RIGHT = (15, 13, 18)


def coordinates():
    seed = chart(split_point(sixteen_points(False, False), 7), 0, 1)
    height = -Fraction(1, 10**6)
    # Restrict the horizontal location of the observer to the cell with this seed order.
    lower, upper = [], []
    for i, j in combinations(SEED_ORDER, 2):
        a, b = seed[i], seed[j]
        if a[1] != b[1]:
            event = a[0] + (height - a[1]) * (b[0] - a[0]) / (b[1] - a[1])
            (lower if a[1] > b[1] else upper).append(event)
    lo, hi = max(lower), min(upper)
    assert lo < hi
    center = (Fraction(lo.numerator + hi.numerator, lo.denominator + hi.denominator), height)
    assert tuple(radial_order(center, seed)) == SEED_ORDER

    def direction(cut):
        p, q = (seed[SEED_ORDER[i]] for i in (cut-1, cut))
        return tuple(2*c - u - v for c, u, v in zip(center, p, q))

    first, second = direction(6), direction(11)
    assert determinant((0, 0), first, second) > 0
    spread, scale = 10**23, 10**69
    old = []
    # Pair lines between groups cut after the sixth seed ray; within-group
    # pair lines cut after the eleventh. Both cuts occur in the same wedge.
    groups = (([-4, 3, -7, 7, -5], 0), ([-7, 4, -4, -1, -3], -12), ([0, 1, 4], 0))
    for g, (offsets, base) in enumerate(groups):
        for i, offset in enumerate(offsets):
            u = g*spread + Fraction(offset, spread)
            v = base + i
            old.append(tuple(c + (u*d + v*e)/scale for c, d, e in zip(center, first, second)))
    fixed, before, after = wall(seed + old)
    return {'stationary': fixed, 'before': before, 'after': after}


def positive(points):
    return all(determinant(*t) > 0 for t in combinations(points, 3))


def main():
    data = coordinates()
    text = Path(__file__).with_name('five_wedge_frame_points.json').read_text()
    assert json.dumps(data, separators=(',', ':')) + '\n' == text
    fixed = data['stationary']
    old = fixed[19:]
    cap, = shared_caps(fixed[:19], 7)
    assert cap == tuple(range(13, 19))
    assert min(range(6), key=lambda i: determinant(fixed[0], fixed[1], fixed[cap[i]])) == 5
    assert all(determinant(fixed[cap[i]], fixed[cap[i+1]], z) > 0 for z in old for i in (3, 4))
    assert all(tuple(radial_order(z, fixed[:19])) == SEED_ORDER for z in old)
    mid_order = (*range(10, 13), *range(5, 10), *range(5))
    for frame, order in ((LEFT, tuple(range(13))), (MIDDLE, mid_order), (RIGHT, tuple(reversed(range(13))))):
        vertices = [fixed[i] for i in frame]
        assert positive(vertices)
        assert all(all(determinant(z, p, q) > 0 for p, q in combinations(vertices, 2)) for z in old)
        assert all(tuple(radial_order(p, old)) == order for p in vertices)
    hist = Counter()
    for i, j in combinations(range(13), 2):
        signs = [determinant(old[i], old[j], fixed[k]) > 0 for k in SEED_ORDER]
        cut = sum(signs)
        assert signs == [True]*cut + [False]*(19-cut)
        hist[cut] += 1
    assert hist == {6:55, 11:23}

    example = (0, 1, 5, 6, 10)
    assert not any(positive([old[i] for i in t]) or positive([old[i] for i in reversed(t)])
                   for t in combinations(example, 4))
    audit = audit_flip(fixed, data['before'], data['after'], range(2, 19), range(19, 32))
    assert window_failure_count(fixed, range(2, 19), audit['slot']) == (588, 588)
    assert audit['slot'] == 7 and audit['crossings'] == audit['one_old'] == 0
    assert audit['new_sevens'] == audit['old_sevens'] == audit['new_supported'] == audit['gained'] == 0
    assert (audit['before'],audit['after'],audit['lost'],audit['stationary']) == (4013,3907,106,3382)
    family = convex_subsets(fixed)
    old_parts = {s >> 19 for s in family if s.bit_count() == 7}
    assert len([s for s in family if s.bit_count()==7]) == audit['stationary']

    def works(t):
        bits = subset_mask(t)
        return any(mask & ~bits == 0 for mask in old_parts)

    assert all(works(t) for t in combinations(range(13),5))
    assert sum(not works(t) for t in combinations(range(13),4)) == 150
    assert not works((0,1,5,10)) and not works((0,1,6,10))
    assert works(example)
    print('All 13 observers share a six-cap wedge; 55 old-pair lines cut after ray 6 and 23 after ray 11.')
    print('All 1,287 old five-subsets force a stationary heptagon; 150 old four-subsets fail.')
    print('The legal zero-crossing flip loses 106 sevens, gains zero, and preserves 3,382 stationary sevens.')


if __name__ == '__main__':
    main()
