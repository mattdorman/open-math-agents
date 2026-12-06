"""Verify all sixteen possible unique crossings on the fixed 19-point signature.

The common seed contracts both anchors by a factor of ten toward their chord's
intersection with the twin line. A single projective change of affine chart
across hull edge (13,18) preserves its order type. All coordinates, including
the sixteen alternative observers, were rounded on the same integer grid.
"""

from fractions import Fraction
from itertools import combinations
import argparse
import json
from pathlib import Path

import check_controls
from check_angular_exceptions import integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_mandatory_cap_edges import line, negate
from check_shared_cap_wedges import side_avoids
from check_zero_crossing_segments import interior, meets


def direction(c, a, left, right):
    return (left[0]-a[0])*(right[1]-c[1]) - (left[1]-a[1])*(right[0]-c[0])


def hull_vertices(points):
    order = sorted(points)

    def half(path):
        out = []
        for p in path:
            while len(out) > 1 and determinant(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]

    return half(order) + half(reversed(order))


def rebuild():
    seed = split_point(sixteen_points(False, False), 2)
    c, a = seed[:2]
    t = Fraction(determinant(seed[4], seed[5], c),
                 determinant(seed[4], seed[5], c)-determinant(seed[4], seed[5], a))
    center = tuple(x+t*(y-x) for x, y in zip(c, a))
    anchors = [tuple(x+(y-x)/10 for x, y in zip(center, v)) for v in seed[:2]]
    seed = integer_scale([*anchors, *seed[2:]])
    edge = line(seed[13], seed[18])
    level = lambda p: edge[0]*p[0] + edge[1]*p[1] + edge[2]

    def project(p, margin):
        return tuple(Fraction(w-v, level(p)+margin) for w, v in zip(p, seed[13]))

    # The two anchor angular orders differ only at the twins. Their
    # negative ray prefixes must differ by the unique crossing label.
    first = list(range(2, 19))
    second = [2, 3, 5, 4, *range(6, 19)]
    probes = {}
    for cut in range(1, 18):
        left, right = set(first[:cut]), set(second[:cut-1])
        if not right <= left:
            continue
        r, = left-right
        if r in probes:
            continue
        guards = [line(*seed[:2]), negate(edge)]
        for i in first:
            for anchor, negative in enumerate((left, right)):
                form = line(seed[anchor], seed[i])
                guards.append(form if i in negative else negate(form))
        q = interior(guards)
        if q is None:
            continue
        draw = integer_scale([project(p, -level(q)/2) for p in [*seed, q]])
        if all(determinant(*t) for t in combinations(draw, 3)):
            if max(mask.bit_count() for mask in convex_subsets(draw)) == 6:
                probes[r] = q
    assert sorted(probes) == [i for i in first if i != 5]
    margin = min(-level(q) for q in probes.values())/2
    pts = [project(p, margin) for p in [*seed, *(probes[i] for i in sorted(probes))]]
    columns = list(zip(*pts))
    low, high = list(map(min, columns)), list(map(max, columns))
    normalized = [[(p[i]-low[i])/(high[i]-low[i]) for i in range(2)] for p in pts]
    triples = [*combinations(range(19), 3), *((i,j,k) for i,j in combinations(range(19), 2)
                                              for k in range(19, len(pts)))]
    signs = [1 if determinant(*(pts[i] for i in t)) > 0 else -1 for t in triples]
    for bits in (24, 32, 40, 48, 56, 64, 80):
        points = [[round(x*(1 << bits)) for x in p] for p in normalized]
        if all(sign*determinant(*(points[i] for i in t)) > 0 for sign, t in zip(signs, triples)):
            return points[:19], points[19:]
    raise AssertionError('The common integer grid did not preserve the individual order types.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='reconstruct the shared projective drawing')
    args = parser.parse_args()
    local = Path(__file__).resolve().parent
    source_dir = Path(check_controls.__file__).resolve().parent
    reference = json.loads((source_dir / 'zero_crossing_thirteen.json').read_text())['points'][:19]
    data = json.loads((local / 'single_crossing_examples.json').read_text())
    if args.rebuild:
        assert rebuild() == (data['seed'], data['observers'])
    drawings = [[*data['seed'], z] for z in data['observers']]
    cases = [i for i in range(2, 19) if i != 5]
    assert len(drawings) == len(cases) == 16
    family = convex_subsets(reference)
    assert max(mask.bit_count() for mask in family) == 6
    hexes = [tuple(i for i in range(19) if mask >> i & 1) for mask in family if mask.bit_count() == 6]
    assert len(hexes) == 1156
    for case, (r, p) in enumerate(zip(cases, drawings)):
        assert len(p) == 20 and all(len(point) == 2 for point in p)
        assert all(determinant(*t) != 0 for t in combinations(p, 3))
        for i, j, k in combinations(range(19), 3):
            assert determinant(p[i], p[j], p[k]) * determinant(reference[i], reference[j], reference[k]) > 0
        assert determinant(p[0], p[1], p[19]) < 0
        assert [i for i in range(2, 19) if meets(p[0], p[1], p[i], p[19])] == [r]
        c, a, z = p[0], p[1], p[19]
        order = data['orders'][case]
        assert sorted(order) == list(range(19))
        assert all(determinant(z, p[i], p[j]) > 0 for i, j in combinations(order, 2))
        lengths = {}
        for j in range(19):
            for i in range(j):
                lengths[i, j] = max([2] + [1+lengths[k, i] for k in range(i)
                                           if determinant(p[order[k]], p[order[i]], p[order[j]]) > 0])
                assert lengths[i, j] == (data['ranks'][case][j] >> (3*i)) % 8 < 6
        for l in range(2, 19):
            for k in range(2, 19):
                if determinant(c, p[l], p[r]) <= 0 or determinant(a, p[r], p[k]) <= 0:
                    continue
                # These bounding flanks miss the chord. The depth inequality
                # is strict because all triples in each control are ordinary.
                assert (determinant(c, a, p[l]) * determinant(c, a, p[k]) <
                        direction(c, a, p[l], p[k]) * -determinant(c, a, z))
        # Deleting the observer from any convex seven leaves a convex seed
        # hexagon. Test every candidate by the monotone-chain hull algorithm.
        assert all(len(hull_vertices([*(p[i] for i in hexagon), p[19]])) < 7 for hexagon in hexes)
        assert max(mask.bit_count() for mask in convex_subsets(p)) == 6
    seeds = [split_point(sixteen_points(flag, False), i) for flag in (False, True) for i in range(2, 14)]
    seeds = [p for p in seeds if side_avoids(p)]
    assert len(seeds) == 12 and all(direction(p[0], p[1], p[2], p[18]) <= 0 for p in seeds)
    canonical = split_point(sixteen_points(False, False), 2)
    endpoint_examples = {
        2: (Fraction(-380068367428485632, 742321029888897), Fraction(11877136482140176)),
        18: (Fraction(-6544783365626377458153154366893034931828269072, 551040511781603613038604156545),
             Fraction(-14476513126411947442363902262626278912, 551040511781603613038604156545)),
    }
    for target, z in endpoint_examples.items():
        assert [i for i in range(2, 19) if meets(*canonical[:2], canonical[i], z)] == [target]
        assert max(m.bit_count() for m in convex_subsets(integer_scale([*canonical, z]))) == 6
    print('The outer direction comparison holds for all twelve canonical integer seeds.')
    print('One 19-point seed matches all 969 prescribed turns and realizes sixteen distinct singleton crossings.')
    print('Each crosses its designated flank alone; none of 18,496 candidate heptagons is convex.')


if __name__ == '__main__':
    main()
