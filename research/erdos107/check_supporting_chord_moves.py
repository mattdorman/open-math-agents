"""An ordinary high-crossing wall exercising the three anchor-hexagon repairs."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from functools import reduce
from pathlib import Path
import json

from check_controls import convex_subsets, determinant
from check_opposite_pair_lines import radial_order
from check_stationary_three_ranked import EXEMPT
from check_zero_crossing_segments import meets
from check_guarded_seed_realizations import old_points


def endpoints(stationary):
    c, a = stationary[:2]
    assert c[1] == a[1] == 0 and a[0] < c[0]
    xs = {p[0] for p in stationary}
    assert len(xs) == 32
    for shift in range(512):
        x = (c[0] + a[0]) // 2 + shift
        if x in xs:
            continue
        heights = [Fraction(y * (v-x) + w * (x-u), v-u) for (u,y),(v,w) in combinations(stationary,2)
                   if y or w]
        if all(heights):
            e = min(Fraction(1), min(map(abs, heights)) / 2)
            scaled = [(u*e.denominator,y*e.denominator) for u,y in stationary]
            return scaled, (x*e.denominator,-e.numerator), (x*e.denominator,e.numerator)
    raise AssertionError('No regular wall position in the test interval')


def main():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder/'guarded_seed_realizations.json').read_bytes())
    variants = {row['word']:row['delta'] for row in data['realizations']}
    raw = json.loads((folder/'seed_family_ranked.json').read_bytes())['points'][:19]
    g = reduce(gcd,(abs(v) for p in raw for v in p))
    original = [(x//g,y//g) for x,y in raw]
    examples = [(6,(3,6,7,8)), (8,(2,9,10,11)), (9,(3,10,11,12))]
    for bit, inner in examples:
        seed = list(original)
        for i,x,y in variants[1<<bit]:
            seed[i] = (seed[i][0]+x,seed[i][1]+y)
        old = [(x-100,y) for x,y in old_points()]
        ordered = [old[j] for j in radial_order(seed[0],old)]
        p, before, after = endpoints(seed+ordered)
        assert all(determinant(*t) for t in combinations(p,3))
        hits = {(r,j+20) for r in range(2,19) for j in range(13)
                if meets(p[0],p[1],p[r],p[19+j])}
        assert len(hits-EXEMPT)>3 and len({z for _,z in hits})>3
        assert max(m.bit_count() for m in convex_subsets(p[:19]))<=6
        assert max(m.bit_count() for m in convex_subsets(p[19:]))<=6
        before_points = [*p[:19],before,*p[19:]]
        after_points = [*p[:19],after,*p[19:]]
        cycle = (0,19,1,*inner)
        assert all(determinant(*(after_points[i] for i in t))>0 for t in combinations(cycle,3))
        old_set = [before_points[i] for i in cycle]
        assert max(m.bit_count() for m in convex_subsets(old_set))<7
        changed = {t for t in combinations(range(33),3)
                   if determinant(*(before_points[i] for i in t))*determinant(*(after_points[i] for i in t))<0}
        assert changed=={(0,1,19)}
        print(f'Guard {bit} gives the new cycle {cycle} with {len(hits)} crossings, '
              f'{len(hits-EXEMPT)} counted and {len({z for _,z in hits})} active opposite points.')


if __name__ == '__main__':
    main()
