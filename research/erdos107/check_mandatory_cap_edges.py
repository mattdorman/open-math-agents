"""Verify three mandatory visible edges with two hexagons in each of twelve seeds."""

from ast import literal_eval
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re

from check_angular_exceptions import integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_shared_cap_wedges import shared_caps, side_avoids


def line(p, q):
    return p[1]-q[1], q[0]-p[0], p[0]*q[1]-p[1]*q[0]


def negate(p):
    return tuple(-x for x in p)


def volume(p, q, r):
    return (p[0]*(q[1]*r[2]-q[2]*r[1]) - p[1]*(q[0]*r[2]-q[2]*r[0])
            + p[2]*(q[0]*r[1]-q[1]*r[0]))


def implied(basis, target):
    for a, b, c in combinations(basis, 3):
        d = volume(a, b, c)
        x = d*volume(target, b, c)
        y = d*volume(a, target, c)
        z = d*volume(a, b, target)
        if min(x, y, z) >= 0 and max(x, y, z) > 0:
            assert tuple(x*a[i] + y*b[i] + z*c[i] for i in range(3)) == tuple(d*d*t for t in target)
            return True
    return False


def between(lower, upper):
    if lower and upper:
        return (max(lower) + min(upper))/2
    return max(lower)+1 if lower else min(upper)-1 if upper else Fraction(0)


def witness(basis):
    """Produce a point in the strict guard region by eliminating its ordinate."""
    x_conditions = [(a, c) for a, b, c in basis if b == 0]
    bounds = [(-Fraction(a, b), -Fraction(c, b), b > 0) for a, b, c in basis if b]
    lower = [(k, c) for k, c, low in bounds if low]
    upper = [(k, c) for k, c, low in bounds if not low]
    x_conditions += [(j-k, b-a) for k, a in lower for j, b in upper]
    assert all(a or c > 0 for a, c in x_conditions)
    x = between([-Fraction(c, a) for a, c in x_conditions if a > 0],
                [-Fraction(c, a) for a, c in x_conditions if a < 0])
    y = between([k*x+c for k, c in lower], [k*x+c for k, c in upper])
    assert all(a*x+b*y+c > 0 for a,b,c in basis)
    return x, y


def source_tables(directory):
    text = (directory/'MandatoryCapEdges.lean').read_text()
    start = text.index('def slot ')
    end = text.index('/-- Southeast splitting', start)
    return [literal_eval(row) for row in re.findall(r'#(\[[^\]]+\])', text[start:end])]


def main():
    folder = Path(__file__).resolve().parent
    slots, scales, first, second = source_tables(folder)
    inputs = [(flag, slot) for flag in (False, True) for slot in range(2, 14)
              if side_avoids(split_point(sixteen_points(flag, False), slot))]
    assert len(inputs) == 12
    total = 0
    for s, (flag, slot) in enumerate(inputs):
        source = sixteen_points(flag, False)
        seed = split_point(source, slot)
        k = scales[s]
        heights = second if flag else first
        top = 8*(1+k*heights[15])**2
        direct = [(0, top), (-top, 0)]
        for n in range(17):
            j = n if n <= slots[s] else n-1
            bump = int(n == slots[s]+1)
            direct.append((k*j+bump, k*heights[j]-bump))
        assert direct == seed and slots[s] == slot
        assert shared_caps(seed, slot) == [tuple(range(13, 19))]
        cap = (18, 17, 16, 15, 14, 13)
        if slot <= 5:
            flanks = (12, 11, 10, 9)
        elif slot == 7:
            flanks = (12, 11, 9, 8)
        elif slot == 8:
            flanks = (12, 10, 9, 8)
        else:
            flanks = (11, 10, 9, 8)
        other = (*flanks, 17, 18)
        anchor = negate(line(*seed[:2]))
        unit = (0, 0, 1)
        last = line(seed[17], seed[18])
        for edge, cycle in ((4, cap), (2, other), (3, other)):
            missed = negate(line(seed[13 + edge], seed[14 + edge]))
            guards = [anchor, missed, unit if edge == 4 else last, unit]
            z = witness(guards)
            assert all(determinant(*(seed[i] for i in triple)) > 0 for triple in combinations(cycle, 3))
            for i, j in combinations(cycle, 2):
                assert implied(guards, line(seed[i], seed[j]))
                assert determinant(seed[i], seed[j], z) > 0
                total += 1
    assert total == 540
    print('Twelve one-sided obstructions; 540 verified secant implications and 36 nonempty strict guard regions.')

    seed = split_point(sixteen_points(True, True), 7)
    z = (Fraction(243406497992, 675), Fraction(6328546408192, 675))
    cap, = shared_caps(seed, 7)
    assert side_avoids(seed) and determinant(*seed[:2], z) < 0
    visible = [i for i in range(6) if determinant(seed[cap[i]], seed[cap[(i+1) % 6]], z) > 0]
    assert visible == [3, 4]
    assert max(m.bit_count() for m in convex_subsets(integer_scale([*seed, z]))) == 6
    print('Reversed exterior order at slot eight: exactly edges 3 and 4 are visible and the seed plus observer avoids seven.')


if __name__ == '__main__':
    main()
