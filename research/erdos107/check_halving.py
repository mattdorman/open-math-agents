"""Verify a discard-one counterexample by exact integer arithmetic. Run with Python 3.10+."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def convex(vertices):
    def side(points):
        chain = []
        for p in points:
            while len(chain) >= 2 and area(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
        return len(chain)
    ordered = sorted(vertices)
    return side(ordered) + side(reversed(ordered)) - 2 == len(ordered)


def cup(vertices):
    return all(area(*t) > 0 for t in combinations(sorted(vertices), 3))


def mask(indices):
    return sum(1 << i for i in indices)


def labels(bits):
    return [i for i in range(bits.bit_length()) if bits & (1 << i)]


def edges(points, k, predicate):
    return [mask(q) for q in combinations(range(len(points)), k)
            if predicate([points[i] for i in q])]


def allowed(N, forbidden):
    good = bytearray([1]) * (1 << N)
    for e in forbidden:
        good[e] = 0
    # A forbidden subset continues to be forbidden after adding any vertices.
    for i in range(N):
        step = 1 << i
        for base in range(step, 1 << N, 2*step):
            for v in range(base, base+step):
                good[v] &= good[v-step]
    return good


def witness(mask_, good):
    for v in labels(mask_):
        rest = mask_ ^ (1 << v)
        red = rest
        while True:
            if good[red] and good[rest ^ red]:
                return v, red, rest ^ red
            if red == 0:
                break
            red = (red-1) & rest
    return None


def sweep(points, seven_sets):
    N = len(points)
    # Reflecting the second coordinate covers the two determinant signs.
    # Traversing both directed half-turns covers all strict horizontal orders.
    slopes = sorted({Fraction(b[1]-a[1], b[0]-a[0]) for a,b in combinations(points,2)})
    cuts = [slopes[0]-1, *[(a+b)/2 for a,b in zip(slopes,slopes[1:])], slopes[-1]+1]
    seen = set()
    normalized = repaired = 0
    whole = (1 << N) - 1
    for cut in cuts:
        for reverse in (1,-1):
            for flip in (1,-1):
                pts = [(reverse*(cut.denominator*y-cut.numerator*x), -reverse*flip*x) for x,y in points]
                key = tuple(sorted(range(N), key=pts.__getitem__)), flip
                if key in seen:
                    continue
                seen.add(key)
                if edges(pts,5,cup):
                    continue
                normalized += 1
                four_cups = edges(pts,4,cup)
                family = {t for t in seven_sets if not any(e&t == e for e in four_cups)}
                if any((whole ^ a ^ (1 << i)) in family for a in family for i in labels(whole ^ a)):
                    repaired += 1
    assert (len(seen), normalized, repaired) == (420,50,44)
    return dict(distinct_directed_charts=len(seen), normalized_charts=normalized,
                normalized_charts_with_coloring=repaired)


def verify(path, all_charts=False):
    points = [tuple(p) for p in json.loads(path.read_text())]
    N = len(points)
    assert N == 15 and all(points[i][0] < points[i+1][0] for i in range(N-1))
    assert all(area(*q) != 0 for q in combinations(points, 3))
    assert not edges(points,6,convex) and not edges(points,5,cup)
    pentagons, four_cups = edges(points,5,convex), edges(points,4,cup)
    assert (len(pentagons),len(four_cups)) == (270,85)
    good = allowed(N, pentagons+four_cups)
    whole = (1 << N) - 1
    max_size = max(t.bit_count() for t in range(1 << N) if good[t])
    good_sevens = {t for t in range(1 << N) if good[t] and t.bit_count() == 7}
    assert max_size == 7 and len(good_sevens) == 368
    tested = valid = 0
    for omitted in range(N):
        rest = whole ^ (1 << omitted)
        red = rest
        while True:
            tested += 1
            valid += int(bool(good[red] and good[rest ^ red]))
            if red == 0:
                break
            red = (red-1) & rest
    assert (tested,valid) == (245760,0)
    assert all(a & b for a,b in combinations(good_sevens,2))
    assert all(witness(whole ^ (1 << i),good) is not None for i in range(N))

    first = [0,3,4,5,6,7,9]
    assert good[mask(first)]
    two_red, two_blue = [3,4,8,9,11,13,14], [2,5,6,7,10,12]
    assert good[mask(two_red)] and good[mask(two_blue)]
    assert set(two_red).isdisjoint(two_blue) and set(two_red+two_blue) == set(range(2,N))
    # One common affine chart also preserves the parent's two hypotheses.
    moved = [(-x+202*y,x) for x,y in points]
    red = [0,1,2,3,4,5,7]
    blue = [6,8,9,11,12,13,14]
    assert len(set(x for x,y in moved)) == N and not edges(moved,5,cup)
    assert len(set(red)|set(blue)) == 14 and len(set(red)&set(blue)) == 0
    for child in [red,blue]:
        part = [moved[i] for i in child]
        assert not edges(part,5,convex) and not edges(part,4,cup)
    result = dict(points=N, parent_six_gons=0, parent_five_cups=0,
                  pentagons=len(pentagons), four_cups=len(four_cups),
                  tested_colorings=tested, valid_colorings=valid, maximum_child=max_size,
                  maximum_children=len(good_sevens), inherited_one_child=first, minimum_omissions=2,
                  repaired_chart=dict(matrix=[-1,202,1,0], omitted=10, red=red, blue=blue))
    if all_charts:
        only_poly = allowed(N,pentagons)
        sevens = [t for t in range(1 << N) if t.bit_count()==7 and only_poly[t]]
        result.update(sweep(points,sevens))
    return result


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--sweep',action='store_true',help='also exhaust all affine orders and determinant signs')
    parser.add_argument('points',type=Path,nargs='?',default=Path(__file__).with_name('halving_points.json'))
    args=parser.parse_args()
    print(json.dumps(verify(args.points,args.sweep),indent=2))
