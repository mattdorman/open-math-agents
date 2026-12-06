"""Realize all two-crossing patterns left by the protected-flank and one-observer tests."""

from itertools import combinations
from pathlib import Path

from check_controls import convex_subsets, determinant
from check_sixteen_one_crossing_walls import common_wall
from check_total_crossings import audit_flip, window_failure_count
from check_zero_crossing_segments import meets


def main():
    folder=Path(__file__).resolve().parent
    common,alternatives,before,after=common_wall(folder/'single_crossing_examples.json')
    flanks=range(2,19)
    residual=[i for i in flanks if i!=5]
    observer=dict(zip(residual,alternatives,strict=True))
    # Keep eleven clean old points and the observer of flank 4. A
    # one-unit translation makes the last observer distinct even for r=4.
    fixed=common[:30]+[observer[4]]
    stationary_counts=[71050,70423,70159,72634,72172,71710,71314,70984,
                       70654,70159,70159,70159,70159,70159,70159,70159]
    for r,expected in zip(residual,stationary_counts,strict=True):
        z=observer[r]
        points=[*fixed,(z[0]+1,z[1]+1)]
        assert all(determinant(*t) for t in combinations(points,3))
        pairs={(i,j) for i in flanks for j in range(19,32)
               if meets(points[0],points[1],points[i],points[j])}
        assert pairs=={(4,30),(r,31)}
        assert window_failure_count(points[:19],flanks,2)==(78,78)
        # The two crossing observers and all nineteen seed vertices
        # cannot supply a stationary heptagon on their own.
        assert max(m.bit_count() for m in convex_subsets(points[:19]+points[30:]))==6
        flip=audit_flip(points,before,after,flanks,range(19,32))
        assert (flip['crossings'],flip['lost'],flip['gained'],flip['stationary'])==(2,50,0,expected)
        assert (flip['old_sevens'],flip['new_sevens'],flip['one_old'])==(0,0,0)
    print('Realized all 16 remaining two-crossing flank choices on a common 31-point stationary set.')
    print('Each legal move loses 50 heptagons. Neither anchored side nor the seed plus both crossing observers contains seven.')


if __name__=='__main__':
    main()
