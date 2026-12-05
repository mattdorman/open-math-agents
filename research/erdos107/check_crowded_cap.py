"""Check cap visibility, the sharp five-observer cut, and an essential flank."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_angular_exceptions import sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_failed_windows import chart
from check_opposite_pair_lines import radial_order
from check_shared_cap_wedges import shared_caps, side_avoids
from check_thin_observers import population
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall


def cross(p, q):
    return p[0]*q[1] - p[1]*q[0]


def diff(p, q):
    return p[0] - q[0], p[1] - q[1]


def cell_center(seed, order):
    """Find a rational opposite-side point in this open cell of the seed secants."""
    for exponent in range(32):
        height = -Fraction(1, 10**exponent)
        lower, upper = [], []
        for i, j in zip(order, order[1:]):
            const = determinant((0, height), seed[i], seed[j])
            slope = seed[i][1] - seed[j][1]
            if slope > 0:
                lower.append(-const/slope)
            elif slope < 0:
                upper.append(-const/slope)
            elif const <= 0:
                break
        else:
            lo = max(lower) if lower else min(upper) - 2
            hi = min(upper) if upper else lo + 2
            if lo < hi:
                z = ((lo + hi)/2, height)
                assert radial_order(z, seed) == order
                return z
    raise AssertionError('No sample in the stated observer cell')


def pow_above(value):
    bound = 1
    while bound <= value:
        bound *= 10
    return bound


def fixture(flags, order, cut):
    seed = chart(split_point(sixteen_points(*flags), 7), 0, 1)
    z = cell_center(seed, order)
    left, right = seed[order[cut-1]], seed[order[cut]]
    d = (2*z[0]-left[0]-right[0], 2*z[1]-left[1]-right[1])
    e = (-d[1], d[0])
    old = json.loads(Path(check_controls.__file__).with_name('halving_points.json').read_text())[:13]
    # Flatten the old set along d until every limiting old secant separates
    # the same two ray blocks. Then shrink it into the cell of z, retaining
    # every mixed orientation, including those involving both old points.
    span = pow_above(max(abs(cross(diff(z, p), e)*(y1-y0) /
                             (cross(diff(z, p), d)*(x1-x0)))
                         for p in seed for (x0,y0),(x1,y1) in combinations(old, 2)))
    delta = [(span*x*d[0]+y*e[0], span*x*d[1]+y*e[1]) for x,y in old]
    scale = pow_above(max(
        max(abs(cross(diff(q, p), v)/determinant(p, q, z))
            for p,q in combinations(seed, 2) for v in delta),
        max(abs(cross(u, v)/cross(diff(z, p), diff(v, u)))
            for p in seed for u,v in combinations(delta, 2))))
    placed = [(z[0]+u/scale, z[1]+v/scale) for u,v in delta]
    return wall(seed + placed)


def cap_test(points, expected_edges):
    seed, old = points[:19], points[19:]
    ids, = shared_caps(seed, 7)
    cap = [seed[i] for i in ids]
    low = min(range(6), key=lambda i: determinant(*seed[:2], cap[i]))
    starts = {(low-2) % 6, (low-1) % 6, low}
    assert any(e in expected_edges and (e+1) % 6 in expected_edges for e in starts)
    for o in old:
        visible = {i for i in range(6) if determinant(cap[i], cap[(i+1) % 6], o) > 0}
        assert visible == set(expected_edges)
        family = convex_subsets(cap + [o])
        assert max(mask.bit_count()-1 for mask in family if mask & (1 << 6)) == 7-len(visible)
    return ids


def check_case(flags, order, cut, edges, first, second, forward, expected_stationary, kind):
    fixed, before, after = fixture(flags, order, cut)
    seed, old = fixed[:19], fixed[19:]
    assert side_avoids(seed)
    assert window_failure_count(seed, list(range(2, 19)), 7) == (588, 588)
    assert all(radial_order(o, seed) == order for o in old)
    for i, j in enumerate(order):
        assert radial_order(seed[j], old) == (list(range(13)) if i<cut else list(reversed(range(13))))
    cap = cap_test(fixed, edges)
    results = audit_flip(fixed, before, after, range(2, 19), range(19, 32))
    assert results['new_sevens'] == results['old_sevens'] == results['new_supported'] == results['one_old'] == 0
    assert results['lost'] == 33 and results['gained'] == 0
    assert results['stationary'] == expected_stationary
    y = old if forward else list(reversed(old))
    frame = [seed[i] for i in first]; pair = [seed[i] for i in second]
    assert all(determinant(*q)>0 for q in combinations(frame, 3))
    assert all(determinant(z, p, q)>0 for z in old for p,q in combinations(frame, 2))
    assert all(determinant(z, *pair)>0 for z in old)
    assert all(determinant(p, a, b)>0 for p in frame for a,b in combinations(y, 2))
    assert all(determinant(p, a, b)<0 for p in pair for a,b in combinations(y, 2))
    witnesses = Counter()
    for subset in combinations(y, 5):
        up = next((triple for triple in combinations(subset, 3) if determinant(*triple)>0), None)
        if up:
            seven = frame + list(up)
            witnesses[3] += 1
        else:
            seven = pair + list(reversed(subset))
            witnesses[5] += 1
        assert all(determinant(*triple)>0 for triple in combinations(seven, 3))
    assert sum(witnesses.values()) == 1287

    if kind == 'sharp':
        counts, available = population(fixed)
        assert counts == {3:14720, 4:9339, 5:32}
        assert sum(not ok and m.bit_count()==4 for m,ok in enumerate(available)) == 142
        assert all(ok for m,ok in enumerate(available) if m.bit_count()>=5)
        assert not any(available[m] for m in range(len(available)) if m.bit_count()<3)
        assert witnesses[5] > 0
    if kind == 'flank':
        assert tuple(first) == (5, 4, 3, 2) and tuple(second) == (16, 6)
        assert len(set(first+second).difference(cap)) == 1
    if kind == 'essential':
        flank = 2
        def mixed_four(four):
            turns = [determinant(*(old[i] for i in triple)) for triple in combinations(four, 3)]
            return min(turns) < 0 < max(turns)
        chosen = next(s for s in combinations(range(13), 5) if all(map(mixed_four, combinations(s, 4))))
        previous = [seed[i] for i in (0, 1, *cap)] + [old[i] for i in chosen]
        assert max(mask.bit_count() for mask in convex_subsets(previous)) == 6
        extended = previous + [seed[flank]]
        added = {mask for mask in convex_subsets(extended) if mask.bit_count()==7}
        assert added and all(mask & (1 << len(previous)) for mask in added)
        print('Essential flank:', flank, 'five old indices:', chosen, 'new sevens on this support:', len(added))
    print(f'{kind}: {len(edges)} visible edges, {results["crossings"]} crossings, '
          f'{results["stationary"]} stationary sevens; all 1,287 five-sets yield the designated witness.')


def five_can_miss():
    """Keep the sharp case's seed, cell, and observer order; move the common secant cut by one ray."""
    order = [1,0,13,14,15,16,17,18,9,8,10,11,12,5,4,3,6,2,7]
    fixed, before, after = fixture((True, True), order, 18)
    assert cap_test(fixed, (3, 4)) == (2, 3, 4, 5, 6, 7)
    assert all(radial_order(z, fixed[:19]) == order for z in fixed[19:])
    result = audit_flip(fixed, before, after, range(2, 19), range(19, 32))
    assert result['crossings'] == result['one_old'] == result['gained'] == 0
    assert result['lost'] == 33
    counts, available = population(fixed)
    assert counts == {3:14835, 4:10461} and result['stationary'] == sum(counts.values())
    assert sum(not ok and m.bit_count() == 5 for m, ok in enumerate(available)) == 32
    assert all(ok for m, ok in enumerate(available) if m.bit_count() >= 6)
    five = (1, 2, 5, 7, 8)
    kept = fixed[:19] + [fixed[19+i] for i in five]
    assert max(m.bit_count() for m in convex_subsets(kept + [after])) == 6
    print('The same two visible edges admit 32 failing five-sets; all six-sets work. '
          'One named five leaves convex size six even with every seed vertex and the moved point.')


def main():
    check_case((True, True), [1,0,13,14,15,16,17,18,9,8,10,11,12,5,4,3,6,2,7], 17,
               (3,4), (5,4,3,6), (2,7), True, 24091, 'sharp')
    check_case((False, True), [1,0,16,17,18,14,15,13,11,12,9,10,8,6,7,5,4,3,2], 14,
               (4,5), (5,4,3,2), (16,6), False, 16739, 'flank')
    check_case((False, False), [1,0,4,3,7,6,2,5,11,12,9,10,8,15,16,14,17,13,18], 15,
               (2,3,4), (1,2,15,16), (14,17), True, 17902, 'essential')
    five_can_miss()


if __name__ == '__main__':
    main()
