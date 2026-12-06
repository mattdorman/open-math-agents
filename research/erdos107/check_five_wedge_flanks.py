"""Replay the common-wedge drawing and its exact three-cup or five-cap criterion."""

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
from check_thin_observers import containing_subsets, population
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall


def coordinates():
    seed = chart(split_point(sixteen_points(False, False), 7), 0, 1)
    center = (-Fraction(1, 1909) - Fraction(2, 10**14), -Fraction(1, 10**14))
    order = radial_order(center, seed)
    left, right = seed[order[13]], seed[order[14]]
    # The long axis of the old cluster runs through the cut between the
    # fourteenth and fifteenth seed rays. The shorter transverse displacement
    # retains the internal old order type.
    dx = 2*center[0] - left[0] - right[0]
    dy = 2*center[1] - left[1] - right[1]
    base = json.loads(Path(check_controls.__file__).with_name('halving_points.json').read_text())[:13]
    spread, scale = 10**28, 10**65
    old = [(center[0] + (spread*x*dx - y*dy)/scale, center[1] + (spread*x*dy + y*dx)/scale)
           for x, y in base]
    fixed, before, after = wall(seed + old)
    return {'stationary': fixed, 'before': before, 'after': after, 'seed_order': order, 'cut': 14}


def verify():
    drawing = coordinates()
    saved = Path(__file__).with_name('wedge_asymmetric_points.json').read_text()
    assert json.dumps(drawing, separators=(',', ':')) + '\n' == saved
    fixed = drawing['stationary']
    before, after = drawing['before'], drawing['after']
    order, cut = drawing['seed_order'], drawing['cut']
    assert order == [1, 0, 4, 3, 2, 6, 7, 5, 9, 10, 11, 8, 12, 14, 13, 15, 16, 17, 18]
    old = fixed[19:]
    seed = [fixed[i] for i in order]
    assert all(radial_order(z, fixed[:19]) == order for z in old)
    for i, p in enumerate(seed):
        ascending = list(range(13))
        assert radial_order(p, old) == (ascending if i < cut else ascending[::-1])

    slot = 7
    caps = shared_caps(fixed[:19], slot)
    assert caps == [tuple(range(13, 19))]
    cap = [fixed[i] for i in caps[0]]
    lowest = min(range(6), key=lambda i: determinant(fixed[0], fixed[1], cap[i]))
    assert lowest == 5
    edge = lowest - 2
    assert all(determinant(cap[edge], cap[edge+1], z) > 0 and
               determinant(cap[edge+1], cap[edge+2], z) > 0 for z in old)
    flanks = (4, 3, 6, 7)
    assert set(flanks).isdisjoint({0, 1, slot+2, slot+3, *caps[0]})
    assert all(i in order[:cut] for i in flanks) and all(i in order[cut:] for i in (16,18))
    assert all(determinant(*(fixed[i] for i in triple)) > 0 for triple in combinations(flanks, 3))
    for block, length in ((seed[:cut], 5), (seed[cut:], 3), (seed, 6)):
        assert all(any(determinant(*triple) < 0 for triple in combinations(path, 3))
                   for path in combinations(block, length))

    side = list(range(2, 19))
    audit = audit_flip(fixed, before, after, side, range(19, 32))
    assert audit['crossings'] == audit['new_supported'] == audit['new_sevens'] == audit['old_sevens'] == 0
    assert window_failure_count(fixed, side, slot) == (588, 588)
    assert (audit['lost'],audit['gained'],audit['before'],audit['after'],audit['stationary']) == (33,0,26495,26462,20096)

    chains = []
    for size in (3, 5):
        for indices in combinations(range(13), size):
            signs = [determinant(*(old[i] for i in triple)) for triple in combinations(indices,3)]
            if (size == 3 and min(signs)>0) or (size == 5 and max(signs)<0):
                chains.append(subset_mask(indices))
    predicted = containing_subsets(chains)
    counts, observed = population(fixed)
    assert counts == {3:13110, 4:6666, 5:320}
    assert predicted == observed
    failed = Counter(mask.bit_count() for mask, good in enumerate(predicted) if not good)
    assert failed == {0:1, 1:13, 2:78, 3:171, 4:142}
    assert not predicted[subset_mask((1,3,4,5))]
    assert sum(mask.bit_count()==5 and good for mask, good in enumerate(predicted)) == 1287
    print('All 13 opposite vertices occupy one wedge. The zero-crossing slot-8 flip loses 33 heptagons and gains zero.')
    print('The 20,096 stationary sevens use three, four or five old vertices.')
    print('Across all 8,192 restrictions, a three-cup or five-cap is necessary and sufficient;')
    print('all 1,287 choices of five work and 142 choices of four fail.')


if __name__=='__main__':
    verify()
