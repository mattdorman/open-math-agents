"""Exact examples of critical flips and one-sided obstructions with discordant angular orders."""

from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json

from check_controls import convex_subsets, determinant, subset_mask


def integer_scale(drawing):
    scale = lcm(*(Fraction(x).denominator for point in drawing for x in point))
    return [tuple(int(scale * x) for x in point) for point in drawing]


def angular_word(points, a, c, side):
    """Ranks at c in the increasing angular order at a, on one open side of ac."""
    def order(root):
        rank = lambda j: sum(determinant(points[root], points[i], points[j]) > 0 for i in side)
        word = sorted(side, key=rank)
        assert all(determinant(points[root], points[i], points[j]) > 0 for i, j in combinations(word, 2))
        return word

    at_c = {j: k for k, j in enumerate(order(c))}
    return [at_c[j] for j in order(a)]


def adjacent_swap(n, i):
    result = list(range(n))
    result[i], result[i+1] = result[i+1], result[i]
    return result


def reflected(block):
    return [(len(block) - 1 - x, y) for x, y in reversed(block)]


def separated(left, right):
    """Put the second block below every left secant and the first above every right secant."""
    shift = 1
    while True:
        other = [(len(left) + x, y - shift) for x, y in right]
        if (all(determinant(p, q, r) < 0 for p, q in combinations(left, 2) for r in other)
                and all(determinant(p, q, r) > 0 for p in left for q, r in combinations(other, 2))):
            return left + other
        shift *= 2


def sixteen_points(reflect_six, reflect_all):
    def parabola(n, sign):
        return [(i, sign * i*i) for i in range(n)]

    six = separated(parabola(3, 1), parabola(3, -1))
    ten = separated(reflected(six) if reflect_six else six, parabola(4, -1))
    block = separated(ten, parabola(6, -1))
    if reflect_all:
        block = reflected(block)
    slope = 1 + max(y-z for (_, y), (_, z) in zip(block, block[1:]))
    return [(x, y+slope*x) for x, y in block]


def split_point(block, i):
    """Split the i-th point southeast, retaining every turn that uses at most one twin."""
    scale = 1
    while True:
        inner = [(scale*x, scale*y) for x, y in block]
        x, y = inner[i]
        twin = (x+1, y-1)
        others = inner[:i] + inner[i+1:]
        if (all(determinant(u, v, inner[i]) * determinant(u, v, twin) > 0
                for u, v in combinations(others, 2))
                and all(twin[0] != u and twin[1] != v for u, v in others)):
            break
        scale *= 2
    inner.insert(i+1, twin)
    reach = 8 * (1 + max(abs(v) for p in inner for v in p))**2
    return [(0, reach), (-reach, 0), *inner]


def check_obstructions():
    witnessed = set()
    for reflect_six, reflect_all in product((False, True), repeat=2):
        block = sixteen_points(reflect_six, reflect_all)
        for i in range(16):
            pts = split_point(block, i)
            assert all(determinant(pts[0], pts[1], p) > 0 for p in pts[2:])
            assert angular_word(pts, 0, 1, range(2, 19)) == adjacent_swap(17, i)
            family = convex_subsets(pts)
            if all(s.bit_count() < 7 for s in family) and all(s & 3 != 3 for s in family if s.bit_count() == 6):
                witnessed.add(i)
    assert witnessed == set(range(2, 14))
    return sorted(witnessed)


def check_flip(base, source, pair, t, expected, word, reflect=True):
    """Start just below the chord and finish just above in the normalized drawing."""
    a, c = (source.index(i) for i in pair)
    b = len(base)
    x, y = [(1-t)*s+t*u for s, u in zip(base[a], base[c])]
    assert base[a][0] < x < base[c][0]
    stationary = [(u, -v if reflect else v) for u, v in base]
    y = -y if reflect else y
    old = integer_scale([*stationary, (x, y-1)])
    new = integer_scale([*stationary, (x, y+1)])
    assert len(old) == len(set(u for u, _ in old)) == 33
    assert determinant(old[a], old[b], old[c]) > 0 > determinant(new[a], new[b], new[c])
    triple = subset_mask((a, b, c))
    for i, j, k in combinations(range(33), 3):
        s = determinant(old[i], old[j], old[k]) * determinant(new[i], new[j], new[k])
        assert s != 0 and (s < 0) == (subset_mask((i, j, k)) == triple)
    side = [i for i in range(32) if i not in (a, c) and determinant(old[c], old[a], old[i]) > 0]
    assert len(side) == len(word) and angular_word(old, c, a, side) == word

    first, second = ({s for s in convex_subsets(p) if s.bit_count() == 7} for p in (old, new))
    assert (len(first), len(second)) == expected
    assert not first & second and all(s & triple == triple for s in first | second)
    assert all((s ^ triple) & ~subset_mask(side) == 0 for s in second)
    return (len(first), len(second))


def check_midpoint(data):
    """The observer at the midpoint works although neither endpoint passes the test."""
    labels = [53,55,2,3,5,6,23,9,11,12,32,36,18,19,20,39,40]
    vertices = [data['points'][data['source_labels'].index(i)] for i in labels]
    first, middle, last = (4399,880), (6693,1339), (2544,509)
    alpha = determinant((0,0),middle,last)
    beta = determinant((0,0),first,middle)
    assert alpha > 0 and beta > 0
    # Positive rescaling makes the middle projection proportional to X+Y.
    chart = [(alpha*(first[0]*x+first[1]*y), beta*(last[0]*x+last[1]*y)) for x,y in vertices]
    shift = 1 + max(x-y for x,y in chart)
    side = [(Fraction(-x,y+shift-x),Fraction(1,y+shift-x)) for x,y in chart]
    pts = integer_scale([(0,0),(1,0),*side])
    order = list(range(2,19))
    midpoint = (Fraction(pts[1][0],2),0)

    def increasing(observer, indices):
        return all(determinant(observer,pts[i],pts[j]) > 0 for i,j in combinations(indices,2))

    assert all(determinant(pts[0],pts[1],p)>0 for p in pts[2:])
    assert increasing(midpoint,order) and increasing(pts[1],order[:15]) and increasing(pts[0],order[2:])
    word = angular_word(pts,0,1,order)
    lengths = []
    for j,v in enumerate(word):
        lengths.append(1 + max((lengths[i] for i in range(j) if word[i] < v),default=0))
    family = convex_subsets(pts)
    assert max(lengths) == 13 and all(mask.bit_count() < 7 for mask in family)
    count = sum(mask.bit_count()==6 and mask & 3 == 3 for mask in family)
    assert count == 112
    return max(lengths), count


def check_reversed_side():
    """All 30 inner points fit on a single side with opposite endpoint orders."""
    heights = [0,-8,-12,-14,-15,-524288,-524292,-524294,-524295,-524416,
               -524418,-524419,-524432,-524433,-524436,-557056,-557058,
               -557059,-557072,-557073,-557076,-557184,-557185,-557188,
               -557192,-558080,-558081,-558084,-558088,-558096]
    side = list(enumerate(heights))
    reach = 8*(1+max(map(abs, heights)))**2
    points = [(0,reach),(-reach,0),*side]
    assert all(determinant(points[0],points[1],p)>0 for p in side)
    assert angular_word(points,0,1,range(2,32)) == list(reversed(range(30)))
    family = convex_subsets(points)
    largest = max(mask.bit_count() for mask in family)
    anchored = max(mask.bit_count() for mask in family if mask & 3 == 3)
    assert (largest,anchored) == (6,3)
    check_four_deletions(side)
    return largest,anchored


def check_four_deletions(side):
    """Each of the 30-choose-4 deletions leaves a five-cup and a five-cap."""
    chains = {1: [], -1: []}
    for five in combinations(range(30), 5):
        turns = {determinant(side[i],side[j],side[k]) > 0 for i,j,k in combinations(five,3)}
        if len(turns) == 1:
            chains[1 if turns.pop() else -1].append(five)
    assert (len(chains[1]),len(chains[-1])) == (7506,206)
    for family in chains.values():
        containing = [0]*30
        for index, row in enumerate(family):
            for label in row:
                containing[label] |= 1 << index
        all_rows = (1 << len(family))-1
        assert all(containing[i] | containing[j] | containing[k] | containing[l] != all_rows
                   for i,j,k,l in combinations(range(30),4))
    print('All 27,405 four-label deletions retain both five-chains.')


def main():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder / 'mutation_saturation.json').read_text())
    print('Midpoint observer (common order, supported hexagons):', check_midpoint(data))
    print('Thirty reversed side points (largest polygon, largest on edge):', check_reversed_side())
    points, source = data['points'], data['source_labels']
    print('One-sided obstructions, zero-based swap positions:', check_obstructions())
    print('Eight replacement-side points:', check_flip(points, source, (20, 21), Fraction(1, 3),
                                                       (1176, 14), adjacent_swap(8, 2)))
    end_swap = points.copy()
    x, y = points[source.index(39)]
    end_swap[source.index(40)] = [x + Fraction(2, 512), y - Fraction(7, 512)]
    print('Seventeen with an end swap:', check_flip(end_swap, source, (40, 41), Fraction(1, 2),
                                                   (180, 146), adjacent_swap(17, 0)))
    middle_swap = points.copy()
    middle_swap[source.index(6)] = [2151077, 1349586982]
    print('Seventeen with an interior swap:', check_flip(middle_swap, source, (40, 41), Fraction(1, 2),
                                                        (180, 190), adjacent_swap(17, 6)))
    # An integer realization of a recursive 32-point avoiding set. The
    # x-coordinates are 0,...,31. The new point crosses the line from label 6
    # to label 11 at a quarter of the way along the segment.
    heights = [0, 1, 4, 9, 16, 25, -131072, -65536, -65537, -65540, -65545, -65552,
               -65408, -65407, -65404, -65424, -65425, -65428, -65536, -65537, -65540,
               -65545, -61440, -61439, -61436, -61431, -61456, -61457, -61460,
               -61440, -61439, -61436]
    two_blocks = [*range(10, 20), *range(10)]
    print('Two reversed blocks of ten:', check_flip(list(enumerate(heights)), list(range(32)),
                                                   (6, 11), Fraction(1, 4), (1, 41),
                                                   two_blocks, reflect=False))


if __name__ == '__main__':
    main()
