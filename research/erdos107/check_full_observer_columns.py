"""Two and three full observer columns in neighboring ordinary 33-point walls."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_controls import convex_subsets, determinant
from check_opposite_pair_lines import radial_order
from check_total_crossings import audit_flip, window_failure_count
from check_zero_crossing_segments import meets


def full_columns(folder, count):
    """Return 32 stationary points in old-ray order, followed separately by both mover locations."""
    if count not in (2, 3):
        raise ValueError('The control has two or three active observers.')
    folder = Path(folder)
    seed = json.loads((folder/'thin_observer_points.json').read_bytes())['stationary'][:19]
    data = json.loads((folder/'wedge_ten_observers.json').read_bytes())
    kept = [0, *range(4, 13)]
    if count == 2:
        kept.insert(1, 1)
    x, y = -35427271139737016 * 10**44, 6 * 10**44
    old = [data['old'][i] for i in kept] + [[x+j*10**24, y-j*j] for j in range(count)]
    old = [old[i] for i in radial_order(seed[0], old)]
    return [tuple(p) for p in [*seed, *old]], tuple(data['before_middle']), tuple(data['after_middle'])


def check_control(folder):
    examples = []
    for k, lost, actual in ((2, 52, {(4, 0):3528, (0, 2):245}), (3, 41, {(0, 2):735, (0, 3):614})):
        fixed, before, after = full_columns(folder, k)
        old = fixed[19:]
        hits = {(r, j) for r in range(2, 19) for j in range(13) if meets(*fixed[:2], fixed[r], old[j])}
        active = {j for _, j in hits}
        assert len(active) == k and hits == {(r, j) for r in range(2, 19) for j in active}
        assert radial_order(fixed[0], old) == list(range(13))
        assert window_failure_count(fixed[:19], range(2, 19), 2) == (78, 78)
        numbers = audit_flip(fixed, before, after, range(2, 19), range(19, 32))
        assert (numbers['crossings'], numbers['lost'], numbers['gained']) == (17*k, lost, 0)
        assert numbers['old_sevens'] == numbers['new_sevens'] == numbers['one_old'] == 0
        a = sum(1 << (19+j) for j in active)
        other = (((1 << 13)-1) << 19) ^ a
        support = Counter(((m & other).bit_count(), (m & a).bit_count()) for m in convex_subsets(fixed)
                          if m.bit_count() == 7)
        assert support == actual and sum(support.values()) == numbers['stationary']
        z, w = sorted(active)[:2]
        for mover in (before, after):
            # Both active observers and five seed vertices form a heptagon.
            p = [*fixed[:19], mover, *old]
            cycle = (2, 3, 4, 0, 20+z, 20+w, 1)
            assert all(determinant(*(p[i] for i in t)) > 0 for t in combinations(cycle, 3))
        examples.append((set(fixed), before, after))
    assert len(examples[0][0] & examples[1][0]) == 31 and examples[0][1:] == examples[1][1:]
    print('Two or three old endpoints realize all 34 or 51 possible crossings. All 78 windows fail.')
    print('Both anchored sides and all one-old extensions avoid seven. The legal moves lose 52 and 41 and gain zero.')
    print('The 34-crossing wall retains 3,773 heptagons; every one of the 1,349 survivors at 51 crossings')
    print('uses at least two active observers and no clear observer.')


if __name__ == '__main__':
    check_control(Path(check_controls.__file__).resolve().parent)
