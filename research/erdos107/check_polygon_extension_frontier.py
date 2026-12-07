"""Compare maximal opposite-point rectangles with exact convex hulls across polygon sizes."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import json

from check_controls import determinant


def all_vertices(points):
    ordered = sorted(points)
    def boundary(vertices):
        chain = []
        for vertex in vertices:
            while len(chain) >= 2 and determinant(chain[-2], chain[-1], vertex) <= 0:
                chain.pop()
            chain.append(vertex)
        return chain
    return len(boundary(ordered)) + len(boundary(reversed(ordered))) - 2 == len(points)


def audit(seed, old, full_cap):
    a, b, *flanks = seed
    assert a == (0, 0) and b[0] > 0 and b[1] == 0
    assert all(p[1] > 0 for p in flanks) and all(z[1] < 0 for z in old)
    assert all(determinant(*t) for t in combinations(seed + old, 3))
    assert all(determinant(a, u, v) > 0 for u, v in combinations(flanks, 2))
    def intercepts(p):
        return Fraction(-p[0], p[1]), Fraction(b[0]-p[0], p[1])
    rays = {p: intercepts(p) for p in flanks + old}
    cases = hits = 0
    widths = []
    for count in range(1, len(flanks)+1):
        candidates = []
        for chain in combinations(flanks, count):
            polygon = [a, b, *chain]
            if all(determinant(*t) > 0 for t in combinations(polygon, 3)):
                candidates.append(((rays[chain[-1]][0], rays[chain[0]][1]), polygon))
        boxes = {q for q, _ in candidates}
        frontier = {q for q in boxes if not any(q != r and r[0] <= q[0] and q[1] <= r[1] for r in boxes)}
        assert len(frontier) <= len(flanks)-count+1
        if full_cap:
            assert len(frontier) == len(flanks)-count+1
        widths.append(len(frontier))
        for x, y in combinations(old, 2):
            if determinant(a, x, y) < 0:
                x, y = y, x
            sx, tx = rays[x]
            sy, ty = rays[y]
            def passes(q):
                return q[0] < sx < sy and tx < ty < q[1]
            found = False
            for q, polygon in candidates:
                convex = all_vertices([*polygon, x, y])
                assert convex == passes(q)
                cases += 1
                hits += convex
                found |= convex
            assert found == any(map(passes, frontier))
    assert 0 < hits < cases
    return widths, cases, hits


def main():
    # Points on this concave parabola, with its two roots as anchors, form
    # a convex cap. Every consecutive block supplies a maximal threshold.
    end = 10
    cap = [(0, 0), (end, 0), *((i, i*(end-i)) for i in range(end-1, 0, -1))]
    old = []
    rng = Random(107)
    while len(old) < 11:
        p = (rng.randint(-60, 70), -rng.randint(1, 49))
        if all(determinant(u, v, p) for u, v in combinations(cap + old, 2)):
            old.append(p)
    widths, cases, hits = audit(cap, old, True)
    print('Nine parabolic flanks:', widths, 'maximal rectangles;', cases, 'hull checks;', hits, 'convex.')

    fixture = json.loads(Path(__file__).with_name('window_crossing_threshold.json').read_bytes())
    seed = fixture['seed']
    x0, y0 = seed[0]
    def chart(p):
        return x0-p[0], y0-p[1]
    sample = [chart(seed[i]) for i in (0,1,2,3,4,5,6,7,8,10,14)]
    old = list(map(chart, fixture['controls']['186']['old']))
    widths, cases, hits = audit(sample, old, False)
    assert widths[3:] == [0]*6
    print('Nine flanks of the critical drawing:', widths, 'maximal rectangles;', cases, 'hull checks;', hits, 'convex.')


if __name__ == '__main__':
    main()
