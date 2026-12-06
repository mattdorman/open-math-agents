"""Realize the two clear anchor segments in a zero-crossing 33-point wall."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from check_angular_exceptions import integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_failed_windows import chart
from check_mandatory_cap_edges import line, negate, witness
from check_opposite_pair_lines import radial_order
from check_total_crossings import audit_flip
from check_twin_observer_frames import FRAMES, sees
from check_weighted_crossings import wall


def main():
    seed = split_point(sixteen_points(False, False), 2)
    orders = ([1,0,*range(2,19)], [2,3,5,4,*range(6,19),1,0])
    heights = ([46,30,-42,-12,45,-24,-11], [38,26,-36,47,23,1])
    # Each center belongs to a cell where the anchors are consecutive
    # and exactly one of the two four-point chains is visible in order.
    old = []
    step = Fraction(1, 2**80)
    for order, values in zip(orders, heights):
        x, y = witness([negate(line(*seed[:2])),
                        *(line(seed[i], seed[j]) for i,j in zip(order,order[1:]))])
        old.extend((x+i*step, y+i*step+v*step**2) for i,v in enumerate(values, 1))
    pts = integer_scale([*seed,*old])
    seed, old = pts[:19], pts[19:]
    assert all(determinant(*triple) for triple in combinations(pts,3))
    assert all(radial_order(z,seed) == orders[int(i>=7)] for i,z in enumerate(old))
    for i, z in enumerate(old):
        branch = int(i>=7)
        assert (determinant(seed[4],seed[5],z)<0) == bool(branch)
        assert sees(seed,z,FRAMES[branch]) and not sees(seed,z,FRAMES[1-branch])
    for (first, *_, last), group in zip(FRAMES, (old[:7],old[7:])):
        for u,v in combinations(group,2):
            assert determinant(seed[first],u,v)*determinant(seed[last],u,v)>0
    assert max(m.bit_count() for m in convex_subsets(seed)) == 6
    assert max(m.bit_count() for m in convex_subsets(old)) < 7
    layers = Counter((m>>19).bit_count() for m in convex_subsets(pts) if m.bit_count()==7)
    assert layers == {2:519, 3:10198, 4:15912}
    stationary, before, after = wall(chart(pts,0,1))
    flip = audit_flip(stationary,before,after,range(2,19),range(19,32))
    assert flip['crossings']==0 and flip['stationary']==26629 and flip['slot']==2
    print('Zero crossings with a 7–6 split and both anchor segments clear.')
    print('All 26,629 stationary heptagons are mixed; each uses two, three or four old points.')


if __name__=='__main__':
    main()
