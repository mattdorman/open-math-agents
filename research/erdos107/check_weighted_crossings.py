"""Replay old-side incidence covers in exact 33-point failed-window drawings."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_angular_exceptions import integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant, subset_mask
from check_failed_windows import chart
from check_total_crossings import audit_flip, window_failure_count


def angular_seed():
    return chart(split_point(sixteen_points(False, False), 7), 0, 1)


def wall(points):
    """Choose distinct abscissae, then cross at an interior point of the anchor chord."""
    pts = integer_scale(points)
    shear = 1
    while len({x + shear*y for x, y in pts}) != len(pts):
        shear += 1
    fixed = [(-x - shear*y, -y) for x, y in pts]
    assert fixed[0] == (0, 0) and fixed[1][0] < 0 and fixed[1][1] == 0
    xs = {x for x, _ in fixed}
    pairs = [p for p in combinations(range(32), 2) if p != (0, 1)]
    for denominator in range(2, len(xs) + len(pairs) + 4):
        middle = (Fraction(fixed[1][0], denominator), 0)
        if middle[0] not in xs and all(determinant(fixed[i], fixed[j], middle) for i, j in pairs):
            break
    else:
        raise AssertionError('No ordinary chord point found')
    eps = Fraction(1)
    while True:
        before, after = (middle[0], -eps), (middle[0], eps)
        if all(determinant(fixed[i], fixed[j], before) * determinant(fixed[i], fixed[j], after) > 0
               for i, j in pairs):
            break
        eps /= 2
    scaled = integer_scale([*fixed, before, after])
    return scaled[:-2], scaled[-2], scaled[-1]


# The multiplicities add to thirteen. Each of the thirteen old labels occurs four times.
COVER = (
    (1, (0, 1, 10, 11)), (3, (0, 1, 10, 12)), (2, (2, 3, 5, 8)),
    (1, (2, 4, 6, 8)), (1, (2, 4, 6, 9)), (2, (3, 4, 7, 11)),
    (2, (5, 6, 7, 9)), (1, (8, 9, 11, 12)),
)


def regular_cover():
    seed = angular_seed()
    source = json.loads(Path(check_controls.__file__).with_name('halving_points.json').read_text())
    base = [source[i] for i in (0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)]
    new = [(-x/y, (1-x)/y) for x, y in seed[2:]]
    gap = min(abs(a[0]-b[0]) for a, b in combinations(new, 2))
    scale = gap / (2 * (1 + max(x for x, _ in base) - min(x for x, _ in base)))
    events = sorted(u - scale*x for u, _ in new for x, _ in base)
    assert len(events) == len(set(events)) == 221
    shift = (events[110] + events[111]) / 2
    ux = [shift + scale*x for x, _ in base]
    heights = [60*x - 7*y for x, y in base]
    unit = 1 + max(heights) - min(heights)
    floor = min(min(ux), min(v for _, v in new)) - 2
    old = []
    for u, h in zip(ux, heights, strict=True):
        v = floor + Fraction(h-min(heights), unit)
        old.append((-u/(v-u), 1/(v-u)))
    family = convex_subsets(seed[:2] + old)
    freq = Counter()
    for weight, four in COVER:
        assert subset_mask([0, 1, *(i+2 for i in four)]) in family
        for i in four:
            freq[i] += weight
    assert sum(weight for weight, _ in COVER) == 13
    assert freq == {i:4 for i in range(13)}
    return seed + old


def two_disjoint_fours():
    seed = angular_seed()
    source = json.loads(Path(check_controls.__file__).with_name('mutation_saturation.json').read_text())['points']
    lower = chart(source, 6, 0)
    old = [lower[i] for i in (2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15)]
    stretch = 10**7
    # As the old points move by x -> x+s*y, each cross segment has one
    # open interval of shear values for which it meets the open anchor edge.
    events = []
    for u, v in seed[2:]:
        for x, y in old:
            lo, hi = stretch*(u-1)/v - (x-1)/y, stretch*u/v - x/y
            assert lo < hi
            events += [(lo, 1), (hi, -1)]
    events.sort()
    count = 0
    for (lower, delta), (upper, _) in zip(events, events[1:]):
        count += delta
        if count == 154 and lower < upper:
            shear = (lower + upper) / 2
            break
    else:
        raise AssertionError('No 154-crossing interval')
    family = convex_subsets(seed[:2] + old)
    for four in ((0, 4, 6, 9), (1, 5, 7, 10)):
        assert subset_mask([0, 1, *(i+2 for i in four)]) in family
    return seed + [(x+shear*y, stretch*y) for x, y in old]


def check(points, total, common, support, degree_profile):
    fixed, before, after = wall(points)
    side = list(range(2, 19))
    result = audit_flip(fixed, before, after, side, range(19, 32))
    assert window_failure_count(fixed, side, result['slot']) == (588, 588)
    assert (result['crossings'], result['old_common'], result['old_supported']) == (total, common, support)
    assert result['degrees'] == degree_profile
    assert result['new_sevens'] == result['old_sevens'] == result['new_supported'] == result['gained'] == 0
    assert result['lost'] == support and result['stationary'] > 0
    print(f"{total} cross segments, longest old alignment {common}, {result['stationary']} stationary heptagons; "
          f"{result['one_old']} use exactly one old point.")
    return result


def main():
    perfect = check(regular_cover(), 111, 11, 55, [13]*8 + [7] + [0]*8)
    assert perfect['stationary'] == 18_287 and perfect['one_old'] == 0
    disjoint = check(two_disjoint_fours(), 154, 4, 96, [9]*16 + [10])
    assert disjoint['stationary'] == 126_282 and disjoint['one_old'] == 0


if __name__ == '__main__':
    main()
