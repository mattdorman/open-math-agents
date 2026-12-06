"""Replay a sharp ten-versus-eleven obstruction in one common six-cap wedge."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_angular_exceptions import adjacent_swap, angular_word, separated, sixteen_points, split_point
from check_controls import convex_subsets, determinant, subset_mask
from check_failed_windows import chart
from check_opposite_pair_lines import radial_order
from check_shared_cap_wedges import shared_caps
from check_short_swap_obstruction import chain_audit
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall


def integer_points():
    seed = chart(split_point(sixteen_points(False, False), 2), 0, 1)
    center = (-Fraction(1, 1909), -Fraction(1, 10**6))
    # The thin direction is in the open gap after the first three seed rays.
    order = radial_order(center, seed)
    assert order == [1, 0, 4, 2, 3, *range(5, 19)]
    left, right = seed[order[2]], seed[order[3]]
    dx = 2 * center[0] - left[0] - right[0]
    dy = 2 * center[1] - left[1] - right[1]
    cup4 = [(i, i*i) for i in range(4)]
    cup3 = cup4[:3]
    cap3 = [(i, -i*i) for i in range(3)]
    base = separated(separated(cup4, cup3), separated(cup3, cap3))
    old = [(center[0] + (10**22 * x * dx - y * dy) / 10**37,
            center[1] + (10**22 * x * dy + y * dx) / 10**37) for x, y in base]
    fixed, before, after = wall(seed + old)
    return {'old': fixed[19:], 'before_middle': before, 'after_middle': after}


def choices_with_witness(supports, count):
    valid = [False] * (1 << count)
    for support in supports:
        valid[support] = True
    for i in range(count):
        for subset in range(1 << count):
            if subset & (1 << i):
                valid[subset] |= valid[subset ^ (1 << i)]
    return valid


def main():
    origin = Path(check_controls.__file__).resolve().parent
    points = integer_points()
    stored = json.loads(Path(__file__).with_name('wedge_ten_observers.json').read_text())
    assert json.loads(json.dumps(points)) == stored
    seed = [tuple(p) for p in json.loads((origin / 'thin_observer_points.json').read_text())['stationary'][:19]]
    old = list(map(tuple, points['old']))
    fixed = seed + old
    before, after = points['before_middle'], points['after_middle']
    upper = list(range(2, 19))
    old_labels = list(range(19, 32))
    cap, = shared_caps(seed, 2)
    lowest = min(range(6), key=lambda e: determinant(*seed[:2], seed[cap[e]]))
    assert cap == (13,14,15,16,17,18) and lowest == 5
    assert all([determinant(seed[cap[e]], seed[cap[(e+1)%6]], z)>0 for e in range(6)] ==
               [True,True,True,True,True,False] for z in old)
    assert window_failure_count(seed, upper, 2) == (78, 78)
    assert angular_word(seed, 0, 1, upper) == adjacent_swap(17, 2)
    flip = audit_flip(fixed, before, after, upper, old_labels)
    assert (flip['crossings'],flip['lost'],flip['gained'],flip['before'],flip['after'],flip['stationary']) == (
        0,75,0,21243,21168,21168)
    assert flip['new_supported'] == flip['old_sevens'] == flip['new_sevens'] == 0

    first, second, third = range(4), range(4,7), range(7,13)
    cap_support = {subset_mask((*pair,j,k)) for pair in combinations(first,2) for j in second for k in third}
    ranks = [1, 32, 0, 4, 2, 3, *range(5,19)]
    order = fixed + [after]
    assert all(radial_order(z, [order[i] for i in ranks]) == list(range(20)) for z in old)
    assert all(radial_order(order[i], old) == (list(range(13)) if pos<4 else list(reversed(range(13))))
               for pos,i in enumerate(ranks))
    strong = {subset_mask(t) for t in combinations(ranks[4:],3)
              if determinant(*(fixed[i] for i in t))>0}
    assert len(strong)==196 and len(cap_support)==108
    expected = {t | (m << 19) for t in strong for m in cap_support}
    for drawing in (fixed, fixed+[after]):
        seven = {m for m in convex_subsets(drawing) if m.bit_count()==7}
        assert seven == expected
    available = choices_with_witness(cap_support, 13)
    missing = Counter()
    for subset,has_seven in enumerate(available):
        criterion = ((subset & 15).bit_count() >= 2 and (subset & (7<<4)) != 0 and (subset >> 7) != 0)
        assert has_seven == criterion
        if not criterion:
            missing[subset.bit_count()] += 1
    assert missing[10] == 5 and max(missing)==10

    flank_order = ranks[4:]
    flank_masks = [subset_mask(flank_order.index(i) for i in range(19) if mask & (1 << i)) for mask in strong]
    coverage = choices_with_witness(flank_masks, 16)
    failed_sixes = [m for m, seen in enumerate(coverage) if m.bit_count() == 6 and not seen]
    assert failed_sixes == [subset_mask(flank_order.index(i) for i in cap)]
    assert all(seen for m, seen in enumerate(coverage) if m.bit_count() >= 7)
    short = [fixed[i] for i in (0, 1, 4, *cap, *old_labels)]
    assert chain_audit(short + [before]) == (75, 7) and chain_audit(short + [after]) == (0, 6)

    core = [*range(4),*range(7,13)]
    for selected in (core, [0,1,2,3,7]):
        restrictions = [*seed, *(old[i] for i in selected)]
        pre,post = restrictions + [before], restrictions + [after]
        pf = {m for m in convex_subsets(pre) if m.bit_count()==7}
        qf = {m for m in convex_subsets(post) if m.bit_count()==7}
        assert chain_audit(post)==(0,6) and not qf
        assert len(pf) == (41 if len(selected)==10 else 1) and chain_audit(pre)==(len(pf),7)
        assert all(m & 3 == 3 and m >> (len(pre)-1) for m in pf)
    print('All thirteen old points see the same five cap edges and occupy the same wedge.')
    print('Exactly 196 flank triples join independently with 108 wedge quartets; 21,168 heptagons survive.')
    print('Eleven of the thirteen always suffice. Five selections of ten fail; the specified ten lose all 41.')
    print('Five old points also give a legal 1-to-0 flip with all seventeen flank-side labels retained.')
    print('Of the sixteen strong flanks, any seven suffice with any eleven old. The unique failing six')
    print('are the shared cap: with all thirteen old and all weak labels, the move then loses all 75.')


if __name__ == '__main__':
    main()
