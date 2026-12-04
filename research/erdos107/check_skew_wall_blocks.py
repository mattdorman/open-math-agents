"""Check both conclusions of the two-block theorem and its local population thresholds."""

from fractions import Fraction
from itertools import combinations
from math import lcm

from check_controls import convex_subsets, determinant
from check_angular_exceptions import separated


# In their natural order, the longest cups and caps have the indicated sizes.
CUP3_CAP4 = (-9, 7, 0, 6, -18, 11, -8)
CUP3_CAP3 = (-14, -2, 25, -23, -7, -4)
CUP4_CAP3 = (17, 8, -19, 11, -24, 6, 18)
SIX_CAP = tuple(-i*i for i in range(6))


def drawing(left, right):
    chart = [(i, 1000 + 80*i + v) for i, v in enumerate(left)]
    chart += [(100+i, 300 + 80*i + v) for i, v in enumerate(right)]
    # The inverse of chart((0,0), (1,0), (0,1), p) on the positive side.
    points = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))]
    for x, y in chart:
        h = y - x + 1
        assert h > 0
        points.append((Fraction(-x, h), Fraction(1, h)))
    scale = lcm(*(z.denominator for point in points for z in point))
    return [tuple(int(scale * z) for z in point) for point in points]


def audit_drawing(pts, left_size, expected):
    p = range(2, 2+left_size)
    q = range(2+left_size, len(pts))

    def turn(i, j, k):
        return determinant(pts[i], pts[j], pts[k])

    assert all(turn(0, 1, i) > 0 for i in (*p, *q))
    for chain in (p, q):
        assert all(turn(e, i, j) > 0 for e in (0, 1) for i, j in combinations(chain, 2))
    assert all(turn(0, i, j) > 0 and turn(1, j, i) > 0 for i in p for j in q)

    # convex_subsets checks general position and exhausts the actual drawing.
    family = convex_subsets(pts)
    supported = sum(mask.bit_count() == 6 and mask & 3 == 3 for mask in family)
    heptagons = [mask for mask in family if mask.bit_count() == 7]
    inner = sum(mask & 3 == 0 for mask in heptagons)
    assert (supported, inner, len(heptagons)) == expected
    print(f'{len(p)}+{len(q)} points: {supported} supported hexagons, '
          f'{inner} inner heptagons, {len(heptagons)} heptagons in the entire drawing')


def audit(left, right, expected):
    audit_drawing(drawing(left, right), len(left), expected)


def maximal_obstructions():
    def parabola(n, sign):
        return [(i, sign*i*i) for i in range(n)]

    def align(block):
        slope = 1 + max((y-v for (_,y),(_,v) in zip(block,block[1:])), default=0)
        return [(x,y+slope*x) for x,y in block]

    six = separated(parabola(3, 1), parabola(3, -1))
    ten = separated(six, parabola(4, -1))
    fifteen = separated(ten, parabola(5, -1))
    sixteen = separated(ten, parabola(6, -1))
    for first, second in [(six, sixteen), (ten, parabola(6, -1)), (fifteen, [(0,0)])]:
        left, right = align(first), align(second)
        drop = right[-1][1] - left[0][1] + 1
        side = left + [(x+len(left), y-drop) for x,y in right]
        reach = 8*(1+max(abs(v) for p in side for v in p))**2
        audit_drawing([(0,reach),(-reach,0),*side], len(left), (0,0,0))


if __name__ == '__main__':
    audit(CUP3_CAP3, CUP3_CAP4, (0, 0, 0))
    audit(CUP3_CAP4, SIX_CAP, (0, 0, 0))
    audit(CUP4_CAP3, CUP3_CAP4, (8, 0, 0))
    audit(CUP3_CAP4, CUP3_CAP4, (0, 91, 91))
    maximal_obstructions()
