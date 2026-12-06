"""Realize all sixteen unique crossings by changing just the thirteenth old point."""

from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path

from check_angular_exceptions import integer_scale, separated
from check_controls import determinant
from check_failed_windows import chart
from check_short_swap_obstruction import chain_audit
from check_opposite_pair_lines import radial_order
from check_total_crossings import audit_flip, window_failure_count


def common_wall(source):
    data = json.loads(source.read_text())
    points = chart(data['seed'] + data['observers'], 0, 1)
    cup = [(i, i*i) for i in range(3)]
    cap = [(i, -i*i) for i in range(3)]
    six = separated(cup, cap)
    base = separated(six, six)
    step = Fraction(1, 10**32)
    cloud = [(-10**6 + 1000009*i*step + y*step*step, -1+i*step) for i, y in base]
    # A single signed perturbation, shear and integer dilation apply to all sixteen choices.
    mid = Fraction(1, 2)
    gap = Fraction(1, 10**68)
    raw = integer_scale([*points[:19], *cloud, *points[19:], (mid, gap), (mid, -gap)])
    shear = 1
    while len({x+shear*y for x, y in raw[:-2]}) != len(raw)-2:
        shear += 1
    stationary = [(-x-shear*y, -y) for x, y in raw[:-2]]
    old, new = raw[-2:]
    # Shear the common stationary drawing. Keep the moving label on a vertical line.
    return stationary[:31], stationary[31:], (-old[0], -old[1]), (-new[0], -new[1])


def check(source):
    common, alternatives, before, after = common_wall(source)
    side = list(range(2, 19))
    cases = [r for r in side if r != 5]
    assert len(common) == 31 and len(alternatives) == len(cases) == 16
    assert window_failure_count(common, side, 2) == (78, 78)
    for candidate in [*common[19:], *alternatives]:
        assert chain_audit([*common[:19], candidate, after]) == (0, 6)
    stationary_counts = []
    for r, q in zip(cases, alternatives):
        fixed = [*common, q]
        assert radial_order(fixed[0], fixed[19:])[-1] == 12
        result = audit_flip(fixed, before, after, side, range(19, 32))
        assert result['slot'] == 2 and result['degrees'] == [int(i==r) for i in side]
        hits = [(i,j) for i in side for j in range(19,32)
                if determinant(fixed[0],fixed[i],fixed[j]) < 0 < determinant(fixed[1],fixed[i],fixed[j])]
        assert hits == [(r,31)]
        assert result['new_supported'] == result['old_sevens'] == result['new_sevens'] == result['one_old'] == 0
        assert result['lost'] == 60 and result['gained'] == 0
        stationary_counts.append(result['stationary'])
    assert stationary_counts == [84682, 84862] + [84574]*14
    print('All 16 walls share 31 stationary points and the same moving point. Each loses 60 heptagons.')
    print('All 78 windows fail, both anchored sides are heptagon-free, and no single old observer suffices.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', type=Path, default=Path(__file__).with_name('single_crossing_examples.json'))
    check(parser.parse_args().input)
