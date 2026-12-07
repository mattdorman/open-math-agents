"""Verify the literal seed's 170 strips and ordered-pair wedge comparisons."""

from bisect import bisect_left
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

from check_fixed_swap_completion import halfplane_cells
from check_nine_parity import read_word, stationary_audit
from check_wedge_insertion import points


def secants(points):
    """Order the abscissae of all nonhorizontal secants at y > 0."""
    lines = []
    horizontal = []
    for i,j in combinations(range(19),2):
        (x,y),(u,v) = points[i],points[j]
        if v == y:
            horizontal.append((i,j))
            continue
        slope = Fraction(u-x,v-y)
        intercept = x-y*slope
        lines.append((intercept,slope,i,j,v<y))
    lines.sort()
    assert horizontal == [(0,1),(12,13)]
    assert points[0] == [0,0] and points[1][1] == 0 and points[1][0] < 0
    assert points[12][1] < 0 and points[12][0] < points[13][0]
    assert all(z[1] < 0 for z in points[2:])
    assert all(a[0] <= b[0] and a[1] <= b[1] and a[:2] != b[:2] for a,b in zip(lines,lines[1:]))
    return lines


def frontier(points, lines):
    """Remove rectangles whose valid clause follows from a containing rectangle."""
    intercepts = [a for a,_,_,_,_ in lines]
    slopes = [b for _,b,_,_,_ in lines]
    for r,(x,y) in enumerate(points):
        minimal = []
        for h,(a,b,_,_,_) in enumerate(lines):
            if y == 0 and a > x:
                continue
            k = max(h,bisect_left(intercepts,x-b*y))
            if y < 0:
                k = max(k,bisect_left(slopes,Fraction(a-x,-y)))
            if k < len(lines):
                assert a+slopes[k]*y <= x <= intercepts[k]+b*y
                minimal.append((h,k))
        for h,k in minimal:
            if not any(upper > h and lower <= k for upper,lower in minimal):
                yield r,h,k


def side(turn, left, point):
    _,_,i,j,positive = left
    return (turn[i][j][point] > 0) == positive


def check(folder):
    data = json.loads((folder/'seed_secant_order.json').read_bytes())
    seed,_ = points(folder)
    p = seed[:19]
    assert p == data['points']
    lines = secants(p)
    assert len(lines) == 169 and [[i,j,s] for _,_,i,j,s in lines] == data['lines']
    viable,total = halfplane_cells(p)
    assert (total,len(viable)) == (170,57)
    frontier_rows = tuple(frontier(p,lines))
    assert len(frontier_rows) == 1838
    # For anchor zero the old angular order discards half the ordered-pair clauses.
    assert sum(78 if r == 0 else 156 for r,_,_ in frontier_rows) == 285402
    variables = list(range(20,33))
    for field, expected in [('oneOldModel',117),('twoOldModel',0)]:
        turn = read_word(data[field])
        counts = stationary_audit(turn,p)
        for z in variables:
            assert turn[12][13][z] > 0
            assert all(not side(turn,b,z) or side(turn,a,z) for a,b in zip(lines,lines[1:]))
            signs = sum((turn[i][j][z] < 0) << e for e,(i,j) in enumerate(combinations(range(19),2)))
            assert signs in viable
        missed = 0
        for r,h,k in frontier_rows:
            left = [z for z in variables if not side(turn,lines[h],z)]
            right = [z for z in variables if side(turn,lines[k],z)]
            missed += sum(turn[r][z][w] > 0 for z in left for w in right)
        assert missed == expected
        if field == "oneOldModel":
            assert turn[1][2][20] < 0 < turn[4][5][29] and turn[7][20][29] > 0
        print(f"{field} has {counts[6]:,} convex six-sets, zero sevens, and {missed} violated wedge comparisons.")
    print("All 169 ordered boundaries have the exact seed coefficients. Of 170 cells, 57 permit one old point without a heptagon.")
    print("The 1,838 wedge tests rule out the first abstract word. The second passes them all.")


if __name__ == '__main__':
    check(Path(__file__).resolve().parent)
