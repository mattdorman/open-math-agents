"""Replay an ordinary 33-point flip with one crossing and no two-observer repair."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path

import check_controls
from check_angular_exceptions import separated, sixteen_points, split_point
from check_controls import convex_subsets, determinant, labels, subset_mask
from check_failed_windows import chart
from check_short_swap_obstruction import chain_audit
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall
from check_wedge_insertion import points as ten_observer_control


def one_crossing_drawing():
    seed = chart(split_point(sixteen_points(False, False), 2), 0, 1)
    center = (Fraction(-1), Fraction(-1))
    assert determinant(seed[0], seed[2], center) == 0
    rays = sorted({(x-center[0])/(y-center[1]) for x, y in seed})
    slope = (rays[15] + rays[16])/2
    cup = [(i, i*i) for i in range(4)]
    cap = [(i, -i*i) for i in range(3)]
    side = separated(separated(cup, cup[:3]), separated(cup[:3], cap))
    # The first observer alone lies across the line from anchor 0 to flank 2.
    # The transverse quadratic-scale term gives the observer block its chosen order type.
    step = Fraction(1, 10**32)
    old = [(center[0] + (i-Fraction(1, 2))*slope*step + y*step**2,
            center[1] + (i-Fraction(1, 2))*step) for i, y in side]
    return wall(seed+old)


def sevens(pts):
    return {m for m in convex_subsets(pts) if m.bit_count() == 7}


def one_crossing():
    fixed, before, after = one_crossing_drawing()
    side = list(range(2, 19))
    flip = audit_flip(fixed, before, after, side, range(19, 32))
    assert window_failure_count(fixed, side, 2) == (78, 78)
    assert flip['slot'] == 2 and flip['degrees'] == [1] + [0]*16
    assert flip['old_common'] == 13 and flip['new_sevens'] == flip['old_sevens'] == 0
    assert flip['new_supported'] == flip['one_old'] == flip['gained'] == 0
    assert (flip['before'], flip['after'], flip['stationary'], flip['lost']) == (26235, 26160, 26160, 75)
    ready = sevens([*fixed, after])
    old_mask = ((1 << 13) - 1) << 19
    assert len(ready) == 26160 and min((m & old_mask).bit_count() for m in ready) == 3
    assert all(not m & (1 << 32) for m in ready)
    # This 24-point restriction still has the crossing and an actual disappearing heptagon.
    small = list(range(19)) + [19,28,30,31]
    small_fixed = [fixed[i] for i in small]
    assert (chain_audit(small_fixed+[before]),chain_audit(small_fixed+[after])) == ((1,7),(0,6))
    print('One crossing and 78 failed windows. The flip loses 75 heptagons. All 26,160 survivors use at least three old points.')
    print('The 24-point restriction with four old points loses its only heptagon.')


def three_crossings():
    data_dir = Path(check_controls.__file__).resolve().parent
    points, before = ten_observer_control(data_dir)
    fixed, after = points[:-1], points[-1]
    new = [21245254994457449*10**39, 7081751664820778*10**39]
    hits = [i for i in range(2, 19)
            if determinant(fixed[0], fixed[i], new) < 0 < determinant(fixed[1], fixed[i], new)]
    assert hits == [2, 3, 4]
    fixed = [*fixed, new]
    assert chain_audit(fixed) == (0, 6)
    old, current = sevens(fixed+[before]), sevens(fixed+[after])
    assert len(old) == 124 and len(current) == 82 and current <= old
    assert all(m & (1 << 29) and m & (1 << 30) for m in current)
    changed = []
    for triple in combinations(range(31), 3):
        signs = [determinant(*(drawing[i] for i in triple)) for drawing in (fixed+[before],fixed+[after])]
        assert all(signs)
        if (signs[0] > 0) != (signs[1] > 0):
            changed.append(triple)
    assert changed == [(0,1,30)]
    print('Three crossings on 31 points. Every one of the 82 surviving heptagons uses the moving point and the inserted point.')


if __name__ == '__main__':
    one_crossing()
    three_crossings()
