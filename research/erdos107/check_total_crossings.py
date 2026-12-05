"""Replay a failed-window legal wall with exactly 188 cross-side incidences."""

from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json

import check_halving

from check_angular_exceptions import adjacent_swap, angular_word, sixteen_points, split_point
from check_controls import convex_subsets, determinant, labels
from check_local_swap_windows import admits_cuts
from check_short_swap_obstruction import chain_audit


def window_failure_count(seed, side_labels, slot, c=0, a=1):
    """Return the number of failing flank choices and the number of choices."""
    answers = {}
    side = list(side_labels)
    assert 2 <= slot <= len(side) - 4

    def window(indices):
        points = [seed[i] for i in [c, a, *indices]]
        signs = tuple(determinant(*t) > 0 for t in combinations(points, 3))
        if signs not in answers:
            answers[signs] = admits_cuts(points)
        return answers[signs]

    choices = failures = 0
    for left in combinations(side[:slot], 2):
        for right in combinations(side[slot+2:], 2):
            six = (*left, *side[slot:slot+2], *right)
            choices += 1
            failures += not all(window(six[i:i+4]) for i in range(3))
    return failures, choices


def nonconvex_quads(turns, n):
    result = set()
    for a, b, c, d in combinations(range(n), 4):
        first = turns[a, b, c] == turns[a, b, d]
        second = turns[a, c, d] == turns[b, c, d]
        if first != second:
            result.add((a, b, c, d))
    return result


def audit_flip(stationary, before_middle, after_middle, replacement_order, old_labels, anchor_c=0, anchor_a=1):
    """Count a legal vertical wall, with its moving label appended after the stationary ones."""
    p = list(stationary)
    r, o = list(replacement_order), list(old_labels)
    c, a, b = anchor_c, anchor_a, len(p)
    assert (len(r), len(o), b) == (17, 13, 32)
    assert set(r).isdisjoint(o) and {a, c, *r, *o} == set(range(b))
    assert before_middle[0] == after_middle[0] and before_middle[1] < after_middle[1]
    assert p[a][0] < before_middle[0] < p[c][0]
    before, after = p + [before_middle], p + [after_middle]

    def signs(points):
        data = {}
        for indices in combinations(range(len(points)), 3):
            value = determinant(*(points[i] for i in indices))
            assert value != 0
            data[indices] = value > 0
        return data

    previous, final = signs(before), signs(after)
    assert {t for t in previous if previous[t] != final[t]} == {tuple(sorted((a, b, c)))}
    assert determinant(p[a], before_middle, p[c]) > 0 > determinant(p[a], after_middle, p[c])
    assert all(determinant(p[c], p[a], p[i]) > 0 for i in r)
    assert all(determinant(p[c], p[a], p[j]) < 0 for j in o)
    assert all(determinant(p[c], p[i], p[j]) > 0 for i, j in combinations(r, 2))
    order = angular_word(p, c, a, r)
    swaps = [i for i in range(2, 14) if order == adjacent_swap(17, i)]
    assert len(swaps) == 1
    old_order = angular_word(p, c, a, o)
    lengths = []
    for j, value in enumerate(old_order):
        lengths.append(1 + max((lengths[k] for k in range(j) if old_order[k] < value), default=0))
    degrees = [sum(determinant(p[c], p[i], p[j]) < 0 < determinant(p[a], p[i], p[j])
                   for j in o) for i in r]

    before_bad = nonconvex_quads(previous, len(before))
    after_bad = nonconvex_quads(final, len(after))
    lost = gained = 0
    for core in combinations(r + o, 4):
        seven = sorted((a, b, c, *core))
        earlier = before_bad.isdisjoint(combinations(seven, 4))
        later = after_bad.isdisjoint(combinations(seven, 4))
        lost += earlier and not later
        gained += later and not earlier

    new_set = [c, a, *r]
    new_family = convex_subsets([p[i] for i in new_set])
    old_family = convex_subsets([p[i] for i in [c, a, *o]])
    new_hexagons = [mask for mask in new_family if mask.bit_count() == 6]
    one_old = 0
    for mask in new_hexagons:
        fixed = [new_set[i] for i in labels(mask)]
        for j in o:
            one_old += after_bad.isdisjoint(combinations(sorted(fixed + [j]), 4))

    pre_count, pre_max = chain_audit(before)
    post_count, post_max = chain_audit(after)
    stationary_count, stationary_max = chain_audit(p)
    assert pre_count - lost + gained == post_count
    return dict(crossings=sum(degrees), degrees=degrees, slot=swaps[0], old_common=max(lengths),
                before=pre_count, after=post_count, lost=lost, gained=gained,
                stationary=stationary_count, one_old=one_old,
                largest=(pre_max, post_max, stationary_max),
                new_sevens=sum(mask.bit_count() == 7 for mask in new_family),
                old_sevens=sum(mask.bit_count() == 7 for mask in old_family),
                new_supported=sum(mask & 3 == 3 for mask in new_hexagons),
                old_supported=sum(mask.bit_count() == 6 and mask & 3 == 3 for mask in old_family))


def fixture():
    """Separate the two groups using the chord from (0,0) to (1,0).

    In the chart u=-x/y, v=(1-x)/y, an opposite pair reaches the open
    chord if u_old > u_new and v_old < v_new. Place every old v below
    every new v and choose the old u translation at the 188th breakpoint.
    The old shape is an affine image of a known 13-point restriction.
    """
    raw = split_point(sixteen_points(False, False), 7)
    top = raw[0][1]
    new = [(Fraction(top-x-y, 2*top), Fraction(top+x-y, 2*top)) for x, y in raw]
    chart = [(-x/y, (1-x)/y) for x, y in new[2:]]
    old = json.loads(Path(check_halving.__file__).with_name('halving_points.json').read_text())[:13]
    gap = min(abs(p[0]-q[0]) for p, q in combinations(chart, 2))
    scale = gap / (2 * (max(x for x, _ in old) + 1))
    events = sorted(u - scale*x for u, _ in chart for x, _ in old)
    assert len(set(events)) == 221
    shift = (events[187] + events[188]) / 2
    heights = [x-y for x, y in old]
    height_scale = 2 * (1 + max(abs(z) for z in heights))
    other = []
    for (x, _), z in zip(old, heights):
        u = shift + scale*x
        v = -4 + Fraction(z, height_scale)
        assert v < u
        other.append((-u/(v-u), 1/(v-u)))

    all_points = new + other
    common = lcm(*(v.denominator for p in all_points for v in p))
    # A shear separates all abscissae; a dilation makes the wall movement integral.
    stationary = [(int(-2*common*(x+2*y)), int(-2*common*y)) for x, y in all_points]
    middle_x = (stationary[0][0] + stationary[1][0]) // 2
    return stationary, (middle_x, -1), (middle_x, 1)


def main():
    p, before, after = fixture()
    side = list(range(2, 19))
    result = audit_flip(p, before, after, side, range(19, 32))
    assert window_failure_count(p, side, result['slot']) == (588, 588)
    assert result['degrees'] == [13]*14 + [6, 0, 0] and result['crossings'] == 188
    assert result['old_common'] == 10 and result['old_supported'] == 24
    assert result['new_supported'] == result['new_sevens'] == result['old_sevens'] == 0
    assert (result['before'], result['after'], result['stationary']) == (70325, 70301, 42383)
    assert (result['lost'], result['gained']) == (24, 0)
    print('188 of 221 joining segments cross the anchor edge. All 588 flank choices fail.')
    print('The flip loses 24 sevens and gains zero. All 42,383 stationary sevens use both sides.')


if __name__ == '__main__':
    main()
