"""A sharp five-observer example for two backward seeds and seventeen forward seeds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_angular_exceptions import sixteen_points, split_point
from check_controls import convex_subsets, determinant, subset_mask
from check_failed_windows import chart
from check_opposite_pair_lines import radial_order
from check_shared_cap_wedges import shared_caps
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall


def coordinates():
    seed = chart(split_point(sixteen_points(False, False), 2), 0, 1)
    center = (-Fraction(1, 1909), -Fraction(1, 10**6))
    order = radial_order(center, seed)
    assert order[:2] == [1, 0]
    # Put the two anchors on one side of every old-pair line. The other
    # seventeen seed rays lie on the opposite side of the cut.
    left, right = seed[order[1]], seed[order[2]]
    dx = 2*center[0] - left[0] - right[0]
    dy = 2*center[1] - left[1] - right[1]
    source = Path(check_controls.__file__).with_name('halving_points.json')
    base = json.loads(source.read_text())[:13]
    old = [(center[0] + (10**23*x*dx - y*dy) / 10**39,
            center[1] + (10**23*x*dy + y*dx) / 10**39) for x, y in base]
    return wall(seed + old)


def containing(parts):
    available = [False] * (1 << 13)
    for part in parts:
        available[part] = True
    for i in range(13):
        bit = 1 << i
        for mask in range(1 << 13):
            if mask & bit:
                available[mask] |= available[mask ^ bit]
    return available


def check():
    fixed, before, after = coordinates()
    seed, old = fixed[:19], fixed[19:]
    seen = radial_order(old[0], seed)
    assert seen[:2] == [1, 0] and all(radial_order(p, seed) == seen for p in old)
    forward = list(range(13))
    assert all(radial_order(seed[j], old) == (forward if i < 2 else forward[::-1])
               for i, j in enumerate(seen))

    cap_indices, = shared_caps(seed, 2)
    cap = [seed[i] for i in cap_indices]
    low = min(range(6), key=lambda j: determinant(seed[0], seed[1], cap[j]))
    populations = []
    for edge in (low-2, low-1, low):
        a, b, c = [cap[j % 6] for j in (edge, edge+1, edge+2)]
        populations.append(sum(determinant(a, b, z) > 0 and determinant(b, c, z) > 0 for z in old))
    assert populations == [13, 0, 0]

    side = list(range(2, 19))
    result = audit_flip(fixed, before, after, side, range(19, 32))
    assert result['slot'] == 2 and window_failure_count(fixed, side, 2) == (78, 78)
    assert result['crossings'] == result['new_supported'] == result['new_sevens'] == result['old_sevens'] == 0
    assert (result['before'], result['after'], result['lost'], result['gained']) == (54072, 54039, 33, 0)
    assert result['stationary'] == 54039 and result['old_supported'] == 33

    all_old = (1 << 13) - 1
    after_sevens = [s for s in convex_subsets([*fixed, after]) if s.bit_count() == 7]
    assert all(s < (1 << 32) for s in after_sevens)
    old_parts = [(s >> 19) & all_old for s in after_sevens]
    assert Counter(p.bit_count() for p in old_parts) == {3:12483, 4:37204, 5:4352}
    available = containing(old_parts)
    triples = [subset_mask(t) for t in combinations(range(13), 3)
               if determinant(*(old[i] for i in t)) < 0]
    assert len(triples) == 171
    assert available == containing(triples)
    fails = Counter(s.bit_count() for s, yes in enumerate(available) if not yes)
    assert fails == {0:1, 1:13, 2:78, 3:115, 4:33}
    assert sum(available) == 7952
    chosen = [19, 20, 21, 22]
    stationary = [*seed, *(fixed[i] for i in chosen)]
    pre_count, post_count = [sum(s.bit_count() == 7 for s in convex_subsets([*stationary, b]))
                             for b in (before, after)]
    assert (pre_count, post_count) == (1, 0)
    print('Zero crossings, all thirteen in one wedge, and a 17+2 seed split.')
    print('Every choice of five old labels forces a survivor. Exactly 33 old four-sets fail.')
    print('The selected four-old flip loses its only heptagon; the full flip loses 33 and retains 54,039.')


if __name__ == '__main__':
    check()
