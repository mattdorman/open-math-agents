"""Verify a general-position wall with 169 crossings and flank 4 clear."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys


def verify(directory):
    sys.path.insert(0, str(directory))
    from check_controls import convex_subsets, determinant
    from check_opposite_pair_lines import radial_order
    from check_wedge_insertion import points
    from check_total_crossings import audit_flip, window_failure_count

    seed, before = points(directory)
    fixed = seed[:19] + [seed[-1]]
    height = -fixed[1][0]
    assert fixed[0] == [0, 0] and fixed[1][1] == 0

    def left_endpoint(r):
        x, y = fixed[r]
        return -height + Fraction((x + height) * height, y)

    x = int((left_endpoint(4) + left_endpoint(6)) / 2)
    assert left_endpoint(6) < x < left_endpoint(4)
    # A projective map fixing the anchor line places an old type in this cell.
    reference = json.loads((directory / 'wedge_ten_observers.json').read_bytes())['old']
    scale = 10**35
    old = [[(scale*u + x*v) // (scale+v), height*v // (scale+v)] for u, v in reference]
    first, second = fixed[:2] + reference, fixed[:2] + old
    assert all(determinant(*(first[i] for i in t)) * determinant(*(second[i] for i in t)) > 0
               for t in combinations(range(15), 3))
    old = [old[i] for i in radial_order(fixed[0], old)]
    pre = [*fixed[:19], before, *old]
    post = [*fixed, *old]
    for drawing in (pre, post):
        assert all(determinant(drawing[i], drawing[j], drawing[k]) != 0
                   for i, j, k in combinations(range(33), 3))
    assert not any(mask.bit_count() == 7 for mask in convex_subsets(fixed[:2]+old))
    cells = {tuple(determinant(fixed[i], fixed[j], q)>0 for i,j in combinations(range(19),2)) for q in old}
    assert len(cells) == 1
    reaches = {(r, z) for r in range(2, 19) for z in range(20, 33)
               if determinant(post[0], post[r], post[z]) < 0 < determinant(post[1], post[r], post[z])}
    assert reaches == {(r, z) for r in range(6, 19) for z in range(20, 33)}

    fixture = json.loads(Path(__file__).with_name('wing4_example.json').read_bytes())
    assert fixture['old'] == [list(point) for point in old]
    assert fixture['crossings'] == len(reaches) == 169
    cycle = fixture['stationary']
    assert all(isinstance(i, int) and 0 <= i < 33 for i in cycle)
    assert len(set(cycle)) == len(cycle) == 7 and 19 not in cycle
    assert any(i >= 20 for i in cycle)
    for drawing in (pre, post):
        assert all(determinant(drawing[i], drawing[j], drawing[k]) > 0
                   for i, j, k in combinations(cycle, 3))
    stationary = fixed[:19] + old
    stats = audit_flip(stationary, before, fixed[-1], range(2,19), range(19,32))
    assert (stats['crossings'], stats['lost'], stats['gained'], stats['stationary']) == (169, 75, 0, 100161)
    assert (stats['new_sevens'], stats['old_sevens'], stats['one_old']) == (0, 0, 0)
    assert window_failure_count(stationary, range(2,19), stats['slot']) == (78, 78)
    print(f'All 169 crossings use flanks 6 through 18. The wall loses 75 heptagons, and {cycle} survives.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, nargs='?', default=Path(__file__).resolve().parent)
    verify(parser.parse_args().directory)
