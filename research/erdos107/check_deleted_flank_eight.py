"""Replay the 31-point certificate after removing the named stationary flank."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import check_controls
from check_controls import convex_subsets, determinant
from check_crossing_capacity_walls import capacity_wall
from check_opposite_pair_lines import radial_order
from check_short_swap_obstruction import chain_audit
from check_wedge_two_insertions import insertion_atoms
from check_zero_crossing_segments import meets
from check_total_crossings import audit_flip, window_failure_count
from check_stationary_three_ranked import EXEMPT
from check_one_crossing_thirteen import check_capsule
from check_stationary_two_crossings import crossing_constraints as ordinary_two
from check_stationary_three_ranked import crossing_constraints as ranked_three


def constraints(atoms):
    """Use the eleven exempt flags from the three-bound and the ordinary two-prefix suffix."""
    count, two_rows = ordinary_two(atoms)
    _, ranked_rows = ranked_three(atoms)
    suffix = ranked_rows[:851] + two_rows[884:]
    assert count == 4977 and len(suffix) == 1948
    return count, suffix


def compact_wall(folder):
    """Start from the twelve-crossing control, change the first old ray, and remove flank 8."""
    whole, before, after = capacity_wall(folder, 12)
    anchor, other = whole[:2]
    u, v = -2383600, -6146111465
    x, y = Fraction(u, u-v), Fraction(-100000, u-v)
    dx, dy = other[0]-anchor[0], other[1]-anchor[1]
    first = round(anchor[0]+x*dx-y*dy), round(anchor[1]+x*dy+y*dx)
    old = [first, *whole[20:]]
    fixed = [*whole[:8], *whole[9:19]]
    return [*fixed, *old], before, after


def distinct_x(points):
    span = 1 + max(y for _,y in points)-min(y for _,y in points)
    return [(span*x+y,y) for x,y in points]


def check_restorations(folder, compact, before, after, cycle):
    """Restore the omitted point in two different real order types."""
    original, _, _ = capacity_wall(folder, 12)
    seed, old = original[:19], compact[18:]
    # Move only label 8 horizontally, between its crossings of two
    # seed secants. This changes exactly one of the 969 seed signs.
    q = seed[8]

    def step(i, j):
        a, b = seed[i], seed[j]
        return Fraction(determinant(a, b, q), b[1]-a[1])

    moved = (q[0]+round((step(9,18)+step(9,17))/2), q[1])
    restored = [*seed[:8], moved, *seed[9:]]
    assert [t for t in combinations(range(19),3)
            if determinant(*(seed[i] for i in t))*determinant(*(restored[i] for i in t)) < 0] == [(8,9,18)]
    stats = audit_flip(restored+old,before,after,range(2,19),range(19,32))
    assert window_failure_count(restored,range(2,19),stats['slot']) == (78,78)
    assert [stats[k] for k in ('crossings','lost','gained','stationary','old_sevens','new_sevens','one_old')] == [
        10,8,0,6125,0,0,0]
    print('Restoring flank 8 in the adjacent order type changes only triple (8,9,18). '
          'All 78 windows fail; the flip loses eight, gains zero, and preserves 6,125 stationary sevens.')

    # An unrestricted restored point may even cross all thirteen old
    # segments. Keep the original 31 fixed and choose a shorter wall move.
    assert seed[0] == (0,0) and seed[1][1] == 0
    extreme = (seed[1][0]//3,-1)
    assert all(meets(*seed[:2],extreme,z) for z in old)
    all_points = [*seed[:8],extreme,*seed[9:],*old]
    scaled = [(2*x,2*y) for x,y in all_points]
    endpoints = [scaled+[(2*before[0],h)] for h in (-1,1)]
    for triple in combinations(range(33),3):
        product = determinant(*(endpoints[0][i] for i in triple))*determinant(*(endpoints[1][i] for i in triple))
        assert product and (product<0)==(triple==(0,1,32))
    original_ids = [*range(8),*range(9,32)]
    assert all(determinant(*(scaled[original_ids[i]] for i in t))>0 for t in combinations(cycle,3))
    print('A second legal wall has 23 total crossings after restoration. The same certificate cycle persists.')



def check_example(folder, rules, rows):
    compact, before, after = compact_wall(folder)
    original_labels = [*range(8), *range(9,19), *range(20,33)]
    index = {label:i for i,label in enumerate(original_labels)}
    p = dict(zip(original_labels, compact, strict=True))
    reference = json.loads((folder/'stationary_three_ranked.json').read_bytes())['points']
    assert all(determinant(*(p[i] for i in tri))*determinant(*(reference[i] for i in tri))>0
               for tri in combinations(original_labels[:18],3))
    assert radial_order(p[0],compact[18:]) == list(range(13))
    assert all(determinant(p[0],p[1],p[i])>0 for i in original_labels[2:18])
    assert all(determinant(p[0],p[1],p[i])<0 for i in range(20,33))
    hits = {(r,z) for r in original_labels[2:18] for z in range(20,33) if meets(p[0],p[1],p[r],p[z])}
    assert hits - EXEMPT == {(12,20),(14,31)}
    assert hits & EXEMPT == {(11,20),(13,31),(15,27),(15,30),(15,31),(15,32),(16,31),(16,32)}
    atoms = insertion_atoms(20,33)
    truth = {value:determinant(*(p[j] for j in tri))>0 for tri,value in atoms.items()
             if 8 not in tri and 19 not in tri}
    assert hits == {(r,z) for r in original_labels[2:18] for z in range(20,33)
                    if truth[atoms[0,r,z]] != truth[atoms[1,r,z]]}
    violations = [r for r,row in zip(rules,rows,strict=True)
                  if all(truth[abs(lit)] != (lit>0) for lit in row)]
    assert violations and all(r[0]==1 for r in violations)
    source_cycle = min((r[1:] for r in violations), key=lambda c:(sum(i>=20 for i in c),c))
    cycle = [index[i] for i in source_cycle]
    assert any(i>=18 for i in cycle) and all(determinant(*(compact[i] for i in tri))>0
                                             for tri in combinations(cycle,3))
    a,b = [*compact,before],[*compact,after]
    for tri in combinations(range(32),3):
        product = determinant(*(a[i] for i in tri))*determinant(*(b[i] for i in tri))
        assert product and (product<0)==(tri==(0,1,31))
    families = [{s for s in convex_subsets(q) if s.bit_count()==7} for q in (compact,a,b)]
    stationary, prior, final = families
    assert all(chain_audit(distinct_x(q))[0] == len(f) for q,f in zip((compact,a,b),families,strict=True))
    assert (len(stationary),len(prior-final),len(final-prior))==(4857,8,0)
    assert min((s>>18).bit_count() for s in stationary)==2
    assert all(s & ((1<<18)-4) for s in stationary)
    obj={'points':[list(z) for z in compact],'before':list(before),'after':list(after),'cycle':cycle}
    assert obj == json.loads((Path(__file__).with_name('deleted_flank_eight_example.json')).read_bytes())
    print('The 31-point control has ten crossings, two charged. It has 4,857 stationary sevens, each '
          'using at least two old points. The adjacent wall loses eight and gains zero.')
    print('The violated cyclic rule selects the compact labels',cycle)
    check_restorations(folder,compact,before,after,cycle)



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('capsule', nargs='?', type=Path,
                        default=Path(__file__).with_name('deleted_flank_eight_two_ranked.json'))
    parser.add_argument('--rebuild', action='store_true', help='regenerate the pinned LRAT proof')
    args = parser.parse_args()
    sources = Path(check_controls.__file__).resolve().parent
    rules, rows = check_capsule(sources, args.capsule.resolve(), {0:15562, 1:2563, 3:438}, 67510,
                  counter=constraints, forbidden=(8, 19), rebuild=args.rebuild)
    check_example(sources,rules,rows)


if __name__ == '__main__':
    main()
