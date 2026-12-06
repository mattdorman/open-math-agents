"""Replay 12 total crossings, and 10 with flank 4 active, at three nonexempt crossings."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import check_controls
from check_controls import determinant
from check_opposite_pair_lines import radial_order
from check_sixteen_one_crossing_walls import common_wall
from check_stationary_crossing_exceptions import unused_pairs
from check_total_crossings import audit_flip, window_failure_count
from check_wedge_two_insertions import insertion_atoms
from check_zero_crossing_segments import meets


CYCLE = (0, 27, 28, 29, 4, 6, 7)
TAIL = {(15, 27), (15, 30), (13, 31), (14, 31), (15, 31), (16, 31), (15, 32), (16, 32)}
FIRST = {10: {(3, 20), (4, 20)}, 12: {(r, 20) for r in range(11, 15)}}
PAID = {10: {(3, 20), (4, 20), (14, 31)}, 12: {(12, 20), (13, 20), (14, 31)}}


def capacity_wall(folder, total):
    """Return 32 stationary vertices in old-ray order, and both moving-point positions."""
    if total not in FIRST:
        raise ValueError('Expected 10 or 12 total crossings.')
    data = json.loads(Path(__file__).with_name('crossing_capacity_walls.json').read_bytes())
    shared, _, before, after = common_wall(Path(folder)/'single_crossing_examples.json')
    seed = [tuple(p) for p in data['seed']]
    assert seed == shared[:19] and [list(before), list(after)] == data['mover']
    c, a = seed[:2]
    dx, dy = a[0]-c[0], a[1]-c[1]
    old = []
    for u, v in data[str(total)]['slopes']:
        # In the chart taking the anchors to (0,0),(1,0), the two ray
        # slopes are U=-x/y and V=(1-x)/y, here recorded in units 10^-5.
        assert u > v
        x, y = Fraction(u, u-v), Fraction(-100000, u-v)
        old.append((round(c[0]+x*dx-y*dy), round(c[1]+x*dy+y*dx)))
    assert [list(z) for z in old] == data[str(total)]['old']
    return seed + old, before, after


def verify_capacity(folder, exemptions):
    """Verify the concrete walls against the segment ranks exempted by the source formula."""
    reference = json.loads((Path(folder)/'stationary_two_crossings.json').read_bytes())
    assert [1, *CYCLE] in reference['rules']
    for total, lost, saved in ((10, 17, 5269), (12, 8, 6162)):
        p, before, after = capacity_wall(folder, total)
        assert len(p) == 32 and radial_order(p[0], p[19:]) == list(range(13))
        assert all(determinant(*(p[i] for i in t)) * determinant(*(reference['points'][i] for i in t)) > 0
                   for t in combinations(range(19), 3))
        hits = {(r, i+20) for r in range(2, 19) for i, z in enumerate(p[19:]) if meets(*p[:2], p[r], z)}
        assert len(hits) == total and hits == TAIL | FIRST[total]
        assert hits-exemptions == PAID[total] and len(hits & exemptions) == total-3
        assert window_failure_count(p[:19], range(2, 19), 2) == (78, 78)
        stats = audit_flip(p, before, after, range(2, 19), range(19, 32))
        assert (stats['crossings'], stats['lost'], stats['gained'], stats['stationary']) == (total, lost, 0, saved)
        assert stats['old_sevens'] == stats['new_sevens'] == stats['one_old'] == 0
        for moved in (before, after):
            endpoint = p[:19]+[moved]+p[19:]
            assert all(determinant(*(endpoint[i] for i in t)) > 0 for t in combinations(CYCLE, 3))


def main():
    folder = Path(check_controls.__file__).resolve().parent
    formula = json.loads((folder/'stationary_two_crossings.json').read_bytes())['geometryCnf']
    exemptions = unused_pairs(formula, insertion_atoms(20, 33))
    assert len(exemptions) == 11
    verify_capacity(folder, exemptions)
    print('At three counted crossings the two walls realize twelve total, and ten with flank 4 active.')
    print('All 78 flank windows fail. Neither anchored side nor any single-old seed extension contains seven.')
    print('They respectively lose eight and seventeen, gain zero, and retain 6,162 and 5,269 stationary sevens.')
    print('Cycle 0,27,28,29,4,6,7 is convex before and after both moves.')


if __name__ == '__main__':
    main()
