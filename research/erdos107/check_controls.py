"""Replay the finite Erdős 107 examples with standard-library integer arithmetic."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import lcm
from pathlib import Path
import json


def labels(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subset_mask(indices):
    return sum(1 << i for i in indices)


def integer_points(rows):
    rational = [tuple(map(Fraction, row)) for row in rows]
    scale = lcm(*(a.denominator for point in rational for a in point))
    return [tuple(int(scale * a) for a in point) for point in rational]


def determinant(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def convex_subsets(points):
    indices = range(len(points))
    signs = {}
    for i, j, k in combinations(indices, 3):
        value = determinant(points[i], points[j], points[k])
        assert value != 0
        signs[i, j, k] = value > 0

    forbidden = defaultdict(int)
    for i, j, k, l in combinations(indices, 4):
        convex = (signs[i, j, k] == signs[i, j, l]) == (signs[i, k, l] == signs[j, k, l])
        if not convex:
            forbidden[i, j, k] |= 1 << l

    def extend(chosen, mask, later):
        yield mask
        while later:
            bit = later & -later
            later ^= bit
            v = bit.bit_length() - 1
            eligible = later
            for i, j in combinations(chosen, 2):
                eligible &= ~forbidden[i, j, v]
            yield from extend((*chosen, v), mask | bit, eligible)

    return set(extend((), 0, (1 << len(points)) - 1))


def find_clique(graph, candidates, size):
    if size == 0:
        return ()
    while candidates.bit_count() >= size:
        bit = candidates & -candidates
        candidates ^= bit
        u = bit.bit_length() - 1
        other = find_clique(graph, candidates & graph[u], size - 1)
        if other is not None:
            return (u, *other)
    return None


def check_target_hypotheses(points, corners, hexagons):
    """Check the nontriangular step with both 33-point sets equal to the input."""
    a, b, c = corners
    full = (1 << len(points)) - 1
    assert len(points) == 33 and len({a, b, c}) == 3
    for left, right in ((a, b), (b, c)):
        assert all(determinant(points[left], points[right], points[j]) > 0
                   for j in range(len(points)) if j not in (left, right))
        # A noncorner label in every exclusive hexagon would defeat its deletion repair.
        common = full
        for mask in hexagons:
            if ((mask >> left) ^ (mask >> right)) & 1:
                common &= mask
        assert common & ~subset_mask((left, right)) == 0
    assert any(determinant(points[c], points[a], p) < 0 for p in points)

    for root in corners:
        other = list(labels(full ^ (1 << root)))
        angular = sorted(other, key=lambda j: sum(
            determinant(points[root], points[i], points[j]) > 0 for i in other))
        assert all(determinant(points[root], points[i], points[j]) > 0
                   for i, j in combinations(angular, 2))
        rank = {v: i for i, v in enumerate(angular)}
        spans = []
        for mask in hexagons:
            if mask & (1 << root):
                values = [rank[i] for i in labels(mask ^ (1 << root))]
                spans.append((min(values), max(values)))
        assert min(end for _, end in spans) <= max(start for start, _ in spans)


def audit_graphs(points, corners, family, hexagons, heptagons):
    graphs = defaultdict(dict)
    for hexagon in hexagons:
        for i, j in combinations(labels(hexagon), 2):
            core = hexagon ^ subset_mask((i, j))
            graph = graphs[core]
            graph[i] = graph.get(i, 0) | (1 << j)
            graph[j] = graph.get(j, 0) | (1 << i)

    # On a crossed edge every common neighbor must complete these exact seven points.
    heptagon_neighbors = defaultdict(int)
    for heptagon in heptagons:
        for triple in combinations(labels(heptagon), 3):
            core = heptagon ^ subset_mask(triple)
            for i, j in combinations(triple, 2):
                heptagon_neighbors[core, i, j] |= subset_mask(triple) ^ subset_mask((i, j))

    @cache
    def above_line(i, j):
        return subset_mask(k for k, p in enumerate(points)
                           if determinant(points[i], points[j], p) > 0)

    bad_fourth = defaultdict(int)
    for four in combinations(range(len(points)), 4):
        mask = subset_mask(four)
        if mask not in family:
            for v in four:
                bad_fourth[mask ^ (1 << v)] |= 1 << v

    marked = subset_mask(corners)
    counts = Counter()
    strongest = None
    for core, graph in graphs.items():
        candidates = subset_mask(v for v, row in graph.items() if row.bit_count() >= 6)
        if find_clique(graph, candidates, 7) is not None:
            counts['seven_clique_cores'] += 1

        anchor = core & -core
        lines = [above_line(i, j) for i, j in combinations(labels(core), 2)]
        side = {v: sum(((line >> v) & 1) << t for t, line in enumerate(lines)) for v in graph}
        eligible = sum(1 for v in range(len(points))
                       if not (core >> v) & 1 and (core | (1 << v)) in family)
        excess_at_core = False
        for i, neighbors in graph.items():
            for j in labels(neighbors >> (i + 1)):
                j += i + 1
                shared = neighbors & graph[j]
                later = shared & ~((1 << (j + 1)) - 1)
                rooted = later & ~bad_fourth.get(anchor | subset_mask((i, j)), 0)
                actual = heptagon_neighbors.get((core, i, j), 0)
                assert rooted == actual & ~((1 << (j + 1)) - 1)
                counts['positive_triangles'] += rooted.bit_count()
                if side[i] == side[j]:
                    continue
                assert shared == heptagon_neighbors.get((core, i, j), 0)
                if core & marked:
                    assert not shared
                excess = neighbors.bit_count() + graph[j].bit_count() - eligible
                if excess > 0:
                    assert shared.bit_count() >= excess
                    excess_at_core = True
                    if strongest is None or excess > strongest['excess']:
                        strongest = dict(core=list(labels(core)), edge=[i, j], candidates=eligible,
                                         degrees=[neighbors.bit_count(), graph[j].bit_count()],
                                         excess=excess, common_neighbor=next(labels(shared)))
        counts['cores_with_strict_degree_excess'] += excess_at_core

    # Any nonconvex four-clique produces a heptagon on the core and three of its vertices.
    # Starting from each heptagon therefore also counts all possible witnesses of this kind.
    for heptagon in heptagons:
        for triple in combinations(labels(heptagon), 3):
            tri = subset_mask(triple)
            graph = graphs[heptagon ^ tri]
            i, j, k = triple
            extra = graph[i] & graph[j] & graph[k] & ~heptagon
            for v in labels(extra):
                if tri | (1 << v) not in family:
                    counts['nonconvex_four_witnesses_with_multiplicity'] += 1
    assert counts['positive_triangles'] == 35 * len(heptagons)
    return counts, strongest


def binomial_capacity(points):
    """Compute the exact largest heptagon-free subset on a consecutive split tree."""
    n = len(points)
    assert n == 64 and points == sorted(points)
    for triple in combinations(points, 3):
        assert determinant(*triple) != 0

    @cache
    def table(start, end):
        if end - start == 1:
            return {(0, 0): 0, (1, 1): 1}
        for cut in range(start + 1, end):
            left, right = range(start, cut), range(cut, end)
            left_signs = {determinant(points[i], points[j], points[k]) > 0
                          for i, j in combinations(left, 2) for k in right}
            right_signs = {determinant(points[i], points[j], points[k]) > 0
                           for i in left for j, k in combinations(right, 2)}
            if len(left_signs) > 1 or len(right_signs) > 1:
                continue
            lt, rt = table(start, cut), table(cut, end)
            if lt is None or rt is None:
                continue
            s = next(iter(left_signs), False)
            t = next(iter(right_signs), False)
            result = dict(lt)
            for key, number in rt.items():
                result[key] = max(result.get(key, 0), number)
            for lrank, ln in lt.items():
                for rrank, rn in rt.items():
                    if not ln or not rn or lrank[s] + rrank[t] >= 7:
                        continue
                    rank = tuple(max(lrank[color], rrank[color],
                                     (lrank[color] if color == s else 1)
                                     + (rrank[color] if color == t else 1))
                                 for color in (False, True))
                    result[rank] = max(result.get(rank, 0), ln + rn)
            return result
        return None

    answer = max(table(0, n).values())
    assert answer == 32
    return answer


def main():
    data = json.loads(Path(__file__).with_name('controls.json').read_text())
    sources = {name: integer_points(record['points']) for name, record in data['sources'].items()}
    print('Maximum avoiding size in the binomial example:', binomial_capacity(sources['binomial']))
    sharp = [(i, -i * i) for i in range(6)] + [(i, 100 - i * i) for i in range(6, 10)]
    lower = convex_subsets(sharp)
    old = subset_mask(range(6, 10))
    assert all(old | subset_mask(pair) in lower for pair in combinations(range(6), 2))
    assert max(mask.bit_count() for mask in lower) == 6
    for case in data['configurations']:
        indices = case['labels']
        points = [sources[case['source']][i] for i in indices]
        corners = [indices.index(i) for i in case['corners']]
        family = convex_subsets(points)
        hexagons = [mask for mask in family if mask.bit_count() == 6]
        heptagons = [mask for mask in family if mask.bit_count() == 7]
        check_target_hypotheses(points, corners, hexagons)
        assert len(heptagons) == case['expected_heptagons']
        assert all(not mask & subset_mask(corners) for mask in heptagons)
        stats, strongest = audit_graphs(points, corners, family, hexagons, heptagons)
        assert bool(stats['seven_clique_cores']) == case['expected_seven_clique']
        if 'expected_nonconvex_four' in case:
            assert bool(stats['nonconvex_four_witnesses_with_multiplicity']) == case['expected_nonconvex_four']
        assert stats['cores_with_strict_degree_excess'] == case['expected_degree_cores']
        if strongest:
            for key in ('core', 'edge'):
                strongest[key] = [indices[i] for i in strongest[key]]
            strongest['common_neighbor'] = indices[strongest['common_neighbor']]
        print(case['name'], json.dumps(dict(heptagons=len(heptagons), **stats,
                                           degree_witness=strongest), sort_keys=True))


if __name__ == '__main__':
    main()
