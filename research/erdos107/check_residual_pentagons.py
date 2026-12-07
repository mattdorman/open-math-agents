"""Replay the complete anchored-pentagon frontier and its old-pair test."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_angular_exceptions import integer_scale
from check_controls import convex_subsets, determinant
from check_failed_windows import chart
from check_guarded_seed_realizations import old_points, signs
from check_residual_pentagon_frontier import FRONT, dominates, residual_seeds, supported_chains
from check_total_crossings import audit_flip, window_failure_count
from check_opposite_pair_lines import radial_order
from check_zero_crossing_segments import meets


CANDIDATES = tuple(combinations(range(2, 19), 3))


def hull(points, selection):
    order = sorted(selection, key=points.__getitem__)

    def half(labels):
        stack = []
        for k in labels:
            while len(stack) >= 2 and determinant(points[stack[-2]], points[stack[-1]], points[k]) <= 0:
                stack.pop()
            stack.append(k)
        return stack

    return half(order)[:-1] + half(reversed(order))[:-1]


def positive(turns, cycle):
    return all(turns[a][b] & (1 << c) for a, b, c in combinations(cycle, 3))


def frontier(frame):
    turns = signs(frame)
    order_a = [i+2 for i in radial_order(frame[0], frame[2:])]
    order_b = [i+2 for i in radial_order(frame[1], frame[2:])]
    assert order_a == list(range(2,19)) and order_b == [2,3,5,4,*range(6,19)]
    chains = supported_chains(turns)
    exhaustive = [triple for triple in CANDIDATES if len(hull(frame, (0,1,*triple))) == 5]
    assert chains == exhaustive
    endpoints = {(u,w) for u,_,w in chains}
    maximal = {pair for pair in endpoints if not any(other != pair and dominates(turns,other,pair)
                                                      for other in endpoints)}
    assert len(endpoints) == 86 and [t for t in chains if (t[0],t[2]) in maximal] == list(FRONT)
    return chains


def old_from_slopes(frame, s, t):
    """Inverse of s=-x/y, t=(1-x)/y in the normalized anchor chart."""
    assert s > t
    x, y = s/(s-t), -1/(s-t)
    a, b = frame[:2]
    dx, dy = b[0]-a[0], b[1]-a[1]
    return round(a[0]+dx*x-dy*y), round(a[1]+dy*x+dx*y)


def unique_pair(frame, i):
    x = old_from_slopes(frame, -3+Fraction(i+1,10**12), Fraction(-7))
    v = Fraction(-2) if i == 0 else -1+Fraction((0,1,2,4)[i],10**9)
    y = old_from_slopes(frame, Fraction(2), v)
    return [x, y]


def negative_observers(frame, folder):
    """Projectively concentrate a known supported old side beyond every last ray."""
    source = json.loads((folder/'short_swap_obstruction.json').read_bytes())
    projected = chart(source['after_points'], source['outer_right'], source['outer_left'])
    a, b = frame[:2]
    dx, dy = b[0]-a[0], b[1]-a[1]
    result = []
    for i in source['old_labels']:
        x, y = projected[i]
        x, y = (x+4000*y)/(1-1000*y), 501*y/(1-1000*y)
        result.append((round(a[0]+dx*x-dy*y), round(a[1]+dy*x+dx*y)))
    return result


def compressed_observers(frame, template, s, t, pencil):
    """Flatten a hexagon-free set along the line from an anchor-axis point to its cell."""
    assert s > t
    x, y = s/(s-t), -1/(s-t)
    a, b = frame[:2]
    dx, dy = b[0]-a[0], b[1]-a[1]
    eps = Fraction(1,2**144)
    answer = []
    for i,j in template:
        u, v = x+eps*i*(x-pencil)+eps**2*j, y+eps*i*y
        answer.append((a[0]+dx*u-dy*v,a[1]+dy*u+dx*v))
    return answer


def inside_triangle(a, b, c, x):
    direction = determinant(a,b,c)
    return all(determinant(i,j,x)*direction > 0 for i,j in ((a,b),(b,c),(c,a)))


def check_nested_wall(folder, frame, old):
    p = integer_scale(frame+old)
    x = p[1][0]//3
    before, after = (x,-1), (x,1)
    full = p[:19]+[after]+p[19:]
    cycle = (2,3,5,1,20,21,22)
    obj = {'points':[list(z) for z in full],'before':list(before),'cycle':list(cycle)}
    assert obj == json.loads((folder/'nested_pentagon_wall.json').read_bytes())
    assert all(determinant(*(full[i] for i in t)) > 0 for t in combinations(cycle,3))
    assert all(inside_triangle(p[0],p[1],z,after) for z in p[19:])
    assert max(mask.bit_count() for mask in convex_subsets(p[19:])) == 5
    stats = audit_flip(p,before,after,range(2,19),range(19,32))
    assert window_failure_count(p[:19],range(2,19),stats['slot']) == (78,78)
    assert [stats[k] for k in ('before','after','stationary','crossings','lost','gained','one_old',
                               'old_sevens','new_sevens')] == [27628,27628,27596,182,0,0,0,0,0]
    assert not any(mask.bit_count()==7 and mask & 3 == 3 for mask in convex_subsets(full))
    print('The 182-crossing legal wall preserves 27,596 stationary heptagons. Its post drawing '
          'has no heptagon containing both anchors.')


def check_pairs(frame, old, chains, direct):
    pts = integer_scale(frame + old)
    turns = signs(pts)
    assert all(determinant(*pts[:2], z) < 0 for z in pts[19:])

    def accepts(chain, x, y):
        u, _, w = chain
        return bool(turns[0][x] & (1 << y) and turns[x][y] & 2 and
                    turns[0][x] & (1 << w) and turns[y][1] & (1 << u))

    pairs = list(combinations(range(19,len(pts)),2))
    winners = set()
    successful_pairs = 0
    for i, j in pairs:
        matching = {chain for chain in FRONT if accepts(chain,i,j) or accepts(chain,j,i)}
        winners.update(matching)
        successful_pairs += bool(matching)
        if not direct:
            continue
        witnessed = False
        for u, v, w in chains:
            forward = (0,i,j,1,u,v,w)
            backward = (0,j,i,1,u,v,w)
            yes, reverse = positive(turns, forward), positive(turns, backward)
            assert yes == accepts((u,v,w), i, j)
            assert reverse == accepts((u,v,w), j, i)
            boundary = hull(pts, forward)
            assert (yes or reverse) == (len(boundary) == 7)
            if yes or reverse:
                pivot = boundary.index(0)
                assert tuple(boundary[pivot:]+boundary[:pivot]) == (forward if yes else backward)
                witnessed = True
        assert witnessed == bool(matching)
    return winners, successful_pairs


def main():
    folder = Path(check_controls.__file__).resolve().parent
    cases = list(residual_seeds(folder))
    assert len(cases) == 48 and len(CANDIDATES) == 680
    hist = Counter()
    ref = cases[0][1]
    exclusive = [unique_pair(ref, i) for i in range(4)]
    negative = negative_observers(ref, folder)
    template = json.loads((folder/'halving_points.json').read_bytes())[:13]
    # Ordered v-thresholds in the chart of A,B. The same open gap between
    # the third and fourth rays at B is nonempty in all 48 realizations.
    bands = [sorted((1-x)/y for x,y in chart(frame,0,1)[2:]) for _,frame in cases]
    low, upper = max(a[2] for a in bands), min(a[3] for a in bands)
    assert low < upper
    nested = compressed_observers(ref,template,Fraction(1),(low+upper)/2,Fraction(1,2))
    high = compressed_observers(ref,template,Fraction(1),Fraction(-5),Fraction(-1))
    check_nested_wall(Path(__file__).resolve().parent,ref,nested)
    old_family = convex_subsets([*ref[:2],*negative])
    assert max(s.bit_count() for s in old_family) == 6
    assert sum(s.bit_count()==6 and s & 3 == 3 for s in old_family) == 147
    for j, (code, frame) in enumerate(cases):
        chains = frontier(frame)
        hist[len(chains)] += 1
        for k, points in enumerate(exclusive):
            assert check_pairs(frame, points, chains, True) == ({FRONT[k]},1), (code,k)
            assert check_pairs(frame, [*negative[:11],*points], chains, False) == ({FRONT[k]},1), (code,k)
        audit = j in (0, len(cases)-1)
        assert check_pairs(frame, negative, chains, audit) == (set(),0)
        assert check_pairs(frame, high, chains, audit) == (set(FRONT),78)
        assert check_pairs(frame, nested, chains, audit) == (set(),0)
        cloud = integer_scale(frame+nested)
        assert all(sum(meets(*cloud[:2],r,z) for r in cloud[2:19])==14 for z in cloud[19:])
        assert all(determinant(cloud[0],x,y)*determinant(cloud[1],x,y)<0
                   for x,y in combinations(cloud[19:],2))
        assert not any(meets(*frame[:2], r, z) for r in frame[2:] for z in negative)
        assert all(meets(*frame[:2], r, z) for r in frame[2:] for z in high)
        if audit:
            check_pairs(frame, old_points(), chains, True)
            # Unlike the fully nested high-crossing control, this one also
            # has disappearing sevens at the actual wall.
            x = frame[1][0]//2
            stats = audit_flip(frame+negative,(x,-1),(x,1),range(2,19),range(19,32))
            assert (stats['lost'], stats['gained'], stats['crossings']) == (147,0,0)
            assert stats['old_sevens'] == stats['new_sevens'] == stats['new_supported'] == 0
    assert hist == {218:1,219:5,220:11,221:14,222:11,223:5,224:1}
    print('All 48 seeds: 680 tested triples, 86 endpoint pairs and the same four undominated chains.')
    print('Supported pentagon counts:', sorted(hist.items()))
    print('For each chain there is a common 13-point placement in which one old pair selects '
          'just that chain in all 48 drawings.')
    print('All 78 old pairs succeed with 221 crossings. None succeeds in the 182-crossing placement.')
    print('A common zero-crossing placement is also blind to the four tests, even when the legal '
          'flip loses 147 heptagons and gains none.')


if __name__ == '__main__':
    main()
