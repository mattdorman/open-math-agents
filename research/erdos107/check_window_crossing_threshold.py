"""Reproduce four residual legal moves at the supported-four crossing bounds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_controls import convex_subsets, determinant, subset_mask
from check_failed_windows import chart
from check_residual_pentagon_frontier import residual_seeds
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import COVER, regular_cover
from check_zero_crossing_segments import meets


# Each transversal meets every supported four in that drawing. Together with the
# displayed disjoint packing it gives the exact maximum fractional packing size.
PACKINGS = {
    186: ((0,), ((0, 3, 4, 11),)),
    150: ((10, 11), ((0, 2, 8, 10), (3, 5, 7, 11))),
    114: ((0, 5, 8), ((3, 5, 7, 12), (4, 6, 8, 11), (0, 1, 9, 10))),
}


def slope_template(folder, target):
    if target == 105:
        return [(-x/y, (1-x)/y) for x,y in regular_cover()[19:]]
    source = json.loads((folder/'halving_points.json').read_bytes())
    slope = {186: Fraction(1,106), 150: Fraction(1,2), 114: Fraction(9)}[target]
    indices = [*range(12),13] if target == 114 else range(13)
    return [(source[i][0], slope*source[i][0]-source[i][1]) for i in indices]


def wall_at(frame, shape, target):
    """Slide the first old ray coordinates through exactly target breakpoints.

    The second old coordinates stay below every second flank coordinate.
    A strictly increasing change of scale on each coordinate preserves
    both old angular orders and every old triangle sign.
    """
    flanks = chart(frame,0,1)[2:]
    first, second = zip(*[(-x/y,(1-x)/y) for x,y in flanks])
    old_first, old_second = zip(*shape)
    order = sorted(first)
    gap = min(b-a for a,b in zip(order,order[1:]))
    stretch = gap/(3*(max(old_first)-min(old_first)))
    offsets = [stretch*(x-min(old_first)) for x in old_first]
    events = sorted(s-offset for s in first for offset in offsets)
    assert len(events) == len(set(events)) == 221
    translation = (events[target-1]+events[target])/2
    base = min(*first,*second)-2

    # Round in a common integer chart. All signs and counts are checked
    # again below on these actual integral coordinates.
    scale = 10**36
    a,b = frame[:2]
    dx,dy = b[0]-a[0], b[1]-a[1]
    points = [(x*scale,y*scale) for x,y in frame]
    for offset,t in zip(offsets,old_second,strict=True):
        u = translation+offset
        v = base+(t-min(old_second))/(max(old_second)-min(old_second))
        assert u > v
        x,y = u/(u-v),-1/(u-v)
        points.append((round(scale*(a[0]+dx*x-dy*y)),round(scale*(a[1]+dy*x+dx*y))))
    middle_x = points[1][0]//2
    return points, (middle_x,-1), (middle_x,1)


def supported_fours(points):
    family = convex_subsets(points[:2]+points[19:])
    assert max(m.bit_count() for m in family) == 6
    return {four for four in combinations(range(13),4)
            if subset_mask((0,1,*(i+2 for i in four))) in family}


def positive_cycle(points, subset):
    """Order the supplied convex set by rays at its lexicographically first vertex."""
    origin = min(subset,key=points.__getitem__)
    rest = [i for i in subset if i != origin]
    rest.sort(key=lambda j: sum(determinant(points[origin],points[i],points[j])>0
                                for i in subset if i!=origin and i!=j))
    cycle = [origin,*rest]
    assert all(determinant(*(points[i] for i in triple))>0 for triple in combinations(cycle,3))
    return cycle


def validate(frame, shape, target):
    points,before,after = wall_at(frame,shape,target)
    support = supported_fours(points)
    assert len(support) == {186:1,150:23,114:42,105:55}[target]
    if target == 105:
        weighted = Counter()
        assert sum(weight for weight,_ in COVER) == 13
        for weight,labels in COVER:
            assert labels in support
            weighted.update({i:weight for i in labels})
        assert weighted == {i:4 for i in range(13)}
    else:
        transversal,matching = PACKINGS[target]
        assert all(set(four) & set(transversal) for four in support)
        assert all(four in support for four in matching)
        assert len(matching) == len(transversal)
        assert all(set(first).isdisjoint(second) for first,second in combinations(matching,2))

    incidence = [[meets(*points[:2],r,z) for z in points[19:]] for r in points[2:19]]
    assert sum(sum(row) for row in incidence) == target
    four_counts = [sum(row[i] for row in incidence for i in four) for four in support]
    assert max(four_counts) >= 33
    result = audit_flip(points,before,after,range(2,19),range(19,32))
    assert window_failure_count(points[:19],range(2,19),result['slot']) == (78,78)
    assert result['crossings'] == target
    assert result['old_supported'] == result['lost'] == len(support)
    assert result['new_sevens'] == result['old_sevens'] == result['new_supported'] == result['gained'] == 0
    # Independent enumeration agrees with the upper/lower-chain count from audit_flip.
    stationary = [m for m in convex_subsets(points) if m.bit_count()==7]
    assert len(stationary) == result['stationary'] and stationary
    assert len([m for m in stationary if (m>>19).bit_count()==1]) == result['one_old']
    best = min(stationary)
    cycle = positive_cycle(points, [i for i in range(32) if best & (1<<i)])
    cycle = [i if i<19 else i+1 for i in cycle]
    current = [*points[:19],after,*points[19:]]
    assert all(determinant(*(current[i] for i in triple)) > 0 for triple in combinations(cycle,3))
    return points[:19], {'old':[list(z) for z in points[19:]],'before':list(before),
                         'after':list(after),'cycle':cycle}, result, max(four_counts)


def reproduce():
    directory = Path(check_controls.__file__).resolve().parent
    code,frame = next(residual_seeds(directory))
    assert code == 0
    controls = {}
    for target in (186,150,114,105):
        seed,control,counts,maximum = validate(frame,slope_template(directory,target),target)
        expected = {186:(1,28469,57),150:(23,23930,47),114:(42,18861,36),105:(55,18374,33)}
        assert (counts['lost'],counts['stationary'],maximum) == expected[target]
        assert counts['one_old'] == 0
        # All four controls also meet an earlier direct sufficient test:
        # a flank reaches every vertex of some supported four. The totals
        # demonstrate attainability of the numerical hypotheses.
        assert max(counts['degrees']) == 13
        assert control['cycle'] == [2,3,4,0,20,21,1]
        controls[str(target)] = control
        print(f"{target} crossings: {counts['lost']} lost, zero gained, {counts['stationary']:,} stationary; "
              f"old-four maximum {maximum}/68, one-old witnesses {counts['one_old']}.")
    return {'seed':[list(z) for z in seed],'controls':controls}


if __name__ == '__main__':
    assert reproduce() == json.loads(Path(__file__).with_name('window_crossing_threshold.json').read_bytes())
