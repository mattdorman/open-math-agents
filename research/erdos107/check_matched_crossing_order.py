"""Check the induced crossing quadrilateral and the repeated-flank exceptions."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import check_controls
from check_angular_exceptions import integer_scale
from check_controls import convex_subsets, determinant as turn
from check_mandatory_cap_edges import line, negate
from check_sixteen_one_crossing_walls import common_wall
from check_zero_crossing_segments import interior, meets


def singleton(seed, z):
    return [i for i in range(2, 19) if meets(*seed[:2], seed[i], z)]


def repeated_twins(seed, source):
    """Place two simultaneous crossings at 4 in each of the two flank-5 profiles."""
    first = list(range(2, 19))
    second = [2, 3, 5, 4, *range(6, 19)]
    points = []
    for size in (3, 4):
        guards = [negate(line(*seed[:2]))]
        for i in first:
            for anchor, earlier in enumerate((first[:size], second[:size-1])):
                ray = line(seed[anchor], seed[i])
                guards.append(negate(ray) if i in earlier else ray)
        z = interior(guards)
        assert z is not None and singleton(seed, z) == [4]
        assert (turn(seed[4], seed[5], z) > 0) == (size == 3)
        for anchor in (0, 1):
            assert (turn(seed[anchor], seed[5], z) > 0) == (size == 3)
        points.append(z)
    z, w = points
    assert all(turn(seed[i], z, w) > 0 for i in (0, 1, 5))
    assert max(m.bit_count() for m in convex_subsets(integer_scale([*seed, z, w]))) == 6

    # Two points in the same open sign cell can impose different orders
    # at the two anchors. A second choice preserves their common order.
    assert turn(seed[4], seed[5], source) > 0
    for t, right_positive in ((Fraction(1, 2), False), (Fraction(2), True)):
        center = tuple((1-t)*x + t*y for x, y in zip(*seed[:2]))
        w = tuple(x + (v-x)*Fraction(1, 2**180) for x, v in zip(source, center))
        assert singleton(seed, source) == singleton(seed, w) == [4]
        assert all((turn(seed[i], seed[j], source) > 0) == (turn(seed[i], seed[j], w) > 0)
                   for i, j in combinations(range(19), 2))
        assert turn(seed[0], source, w) > 0
        assert (turn(seed[1], source, w) > 0) == right_positive
        assert max(m.bit_count() for m in convex_subsets(integer_scale([*seed, source, w]))) == 6


def main():
    source = Path(check_controls.__file__).resolve().with_name('single_crossing_examples.json')
    fixed, alternatives, _, _ = common_wall(source)
    flanks = [i for i in range(2, 19) if i != 5]
    candidates = dict(zip(flanks, alternatives, strict=True))
    rank = {i: (5 if i == 4 else 4 if i == 5 else i) for i in range(2, 19)}
    intermediate = 0
    for r in flanks:
        if r == 4:
            continue
        w = candidates[r]
        p = [*fixed[:30], candidates[4], (w[0]+1, w[1]+1)]
        assert {(i, j) for i in range(2, 19) for j in range(19, 32)
                if meets(*p[:2], p[i], p[j])} == {(4, 30), (r, 31)}
        a, b, z, w = (r, 4, 31, 30) if r < 4 else (4, r, 30, 31)
        assert all(turn(p[i], p[z], p[w]) > 0 for i in (0, 1, a, b))
        assert all(turn(*(p[i] for i in triple)) > 0 for triple in combinations((a, b, z, w), 3))
        assert meets(p[a], p[z], p[w], p[b])
        band = [t for t in range(2, 19) if rank[a] < rank[t] and t < b]
        assert all(turn(p[t], p[z], p[w]) > 0 for t in band)
        intermediate += len(band)

    data = json.loads(source.read_text())
    repeated_twins(data['seed'], data['observers'][2])
    print(f'All fifteen distinct-flank controls have crossing diagonals; {intermediate} intervening flank signs verified.')
    print('Two opposite twin-line signs fix both anchor orders. Equal signs realize both agreement and reversal.')
    print('Each of the three repeated-flank controls avoids seven with all nineteen stationary seed points.')


if __name__ == '__main__':
    main()
