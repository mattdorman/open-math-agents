"""Verify repair overlap counts and the outer-corner examples by exact determinants."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import json

from check_controls import convex_subsets, determinant, integer_points, labels, subset_mask


def ear_examples():
    """Each drawing has one heptagon. The first uses b and the second the outside witness."""
    old = [(2, 6), (3, 8), (5, 8), (6, 6), (4, 1)]
    pentagon = subset_mask(range(3, 8))
    ends = subset_mask((0, 2))
    for sign, middle, extra, apex in ((1, (4, -4), [], 1), (-1, (4, -25), [(3, 3)], 8)):
        points = [(0, 0), middle, (8, 0), *((x, sign*y) for x, y in old), *extra]
        a, b, c = points[:3]
        for left, right in ((a, b), (b, c)):
            assert all(determinant(left, right, x) > 0 for x in points if x not in (left, right))
        assert any(determinant(c, a, x) < 0 for x in points)
        family = convex_subsets(points)
        assert pentagon | 1 in family and pentagon | 4 in family
        assert pentagon | ends not in family
        repairs = [i for i in labels(pentagon) if (pentagon ^ (1 << i)) | ends in family]
        assert repairs == [7]
        predicted = (pentagon ^ (1 << repairs[0])) | ends | (1 << apex)
        assert {h for h in family if h.bit_count() == 7} == {predicted}
        print('One-sided pentagon', 'middle corner' if apex == 1 else 'opposite witness',
              list(labels(predicted)))


def hull_incidence(points, family, active):
    """Test every shared pentagon at every pair of ambient hull vertices."""
    indices = tuple(labels(active))
    hull_edges = set()
    heights = {}
    left_sides = {}
    for i, j in combinations(indices, 2):
        row = [determinant(points[i], points[j], x) for x in points]
        left = subset_mask(k for k in indices if row[k] > 0)
        if not left or left == active ^ subset_mask((i, j)):
            hull_edges.add((i, j))
        heights[i, j] = row
        left_sides[i, j] = left
    boundary = sorted({i for pair in hull_edges for i in pair})
    assert len(boundary) >= 4
    counts = Counter()
    for core in family:
        if core.bit_count() != 5 or core & ~active:
            continue
        candidates = [v for v in boundary if not core & (1 << v) and core | (1 << v) in family]
        counts['max_hull_extenders'] = max(len(candidates), counts['max_hull_extenders'])
        for i, j in combinations(candidates, 2):
            if (i, j) in hull_edges:
                counts['adjacent_pairs'] += 1
                continue
            chord = subset_mask((i, j))
            whole = core | chord
            if whole in family:
                counts['direct_chord_pairs'] += 1
                continue
            left = left_sides[i, j]
            left_old = left & core
            assert left_old in (0, core)
            row = heights[i, j]
            nearest = min(abs(row[v]) for v in labels(core))
            roots = [v for v in labels(core) if abs(row[v]) == nearest]
            assert len(roots) == 1
            repaired = whole ^ (1 << roots[0])
            assert repaired in family
            across = (active ^ (left | chord)) if left_old else left
            assert across and not across & core
            assert all(repaired | (1 << w) in family for w in labels(across))
            counts['repaired_chord_pairs'] += 1
    return counts


def enclosing_edge(points, heptagon):
    """Identify edges enclosing the five other vertices with every possible outsider."""
    old = tuple(labels(heptagon))
    extra = tuple(i for i in range(len(points)) if i not in old)
    enclosing = []
    for i, j in combinations(old, 2):
        for a, c in ((i, j), (j, i)):
            if any(determinant(points[a], points[c], p) <= 0
                   for k, p in enumerate(points) if k not in (a, c)):
                continue
            if all(determinant(points[c], points[w], points[k]) > 0
                   and determinant(points[w], points[a], points[k]) > 0
                   for w in extra for k in old if k not in (a, c)):
                enclosing.append((a, c))
    assert len(enclosing) == 1 and len(extra) == 26
    return enclosing[0]


def audit(points, corners, expected):
    family = convex_subsets(points)
    n = len(points)
    full = (1 << n) - 1
    seven = {m for m in family if m.bit_count() == 7}
    assert len(seven) == expected
    # Every incident convex hexagon contributes its one omitted vertex.
    omissions = defaultdict(int)
    for h in family:
        if h.bit_count() == 6:
            missing = full ^ h
            while missing:
                bit = missing & -missing
                missing ^= bit
                omissions[h | bit] |= bit

    left = {(i, j): subset_mask(k for k, p in enumerate(points)
                                if determinant(points[i], points[j], p) > 0)
            for i, j in combinations(range(n), 2)}
    pair_counts = Counter()
    excess = 0
    repair_edges = 0
    for union, good in omissions.items():
        g = good.bit_count()
        assert (g == 7) == (union in seven)
        assert g in (1, 2, 3, 7)
        if g < 2:
            continue
        # Each pair of successful deletions specifies a common pentagon P.
        # The g-2 other good deletions are exactly its successful old erasures.
        pairs = comb(g, 2)
        erasures = g - 2
        pair_counts[erasures] += pairs
        excess += pairs * (erasures - int(erasures > 0))
        if g == 3:
            core = union ^ good
            for i, j in combinations(labels(good), 2):
                on_left = core & left[i, j]
                assert on_left in (0, core)
                repair_edges += 1
    assert pair_counts[5] == 21 * len(seven)
    assert excess == 84 * len(seven)
    assert repair_edges == pair_counts[1]

    a, _, c = corners
    marked = subset_mask(corners)
    common = sum(1 for p in family if p.bit_count() == 5 and not p & marked
                 and p | (1 << a) in family and p | (1 << c) in family)
    assert all(not h & marked for h in seven)
    assert common == 0
    hull = hull_incidence(points, family, full)
    deletions = []
    shielding_edge = None
    if len(seven) == 1:
        shielding_edge = enclosing_edge(points, next(iter(seven)))
        for v in labels(next(iter(seven))):
            active = full ^ (1 << v)
            assert active.bit_count() == 32 and all(h & ~active for h in seven)
            surviving = hull_incidence(points, family, active)
            assert not surviving['direct_chord_pairs'] and not surviving['repaired_chord_pairs']
            assert surviving['max_hull_extenders'] == 2 and surviving['adjacent_pairs'] == 16_008
            deletions.append(dict(removed=v, max_extenders=surviving['max_hull_extenders'],
                                  two_extender_pentagons=surviving['adjacent_pairs']))
    return dict(hull=dict(hull), unique_heptagon_deletions=deletions, enclosing_edge=shielding_edge,
                pairs_by_successful_erasures={k: pair_counts[k] for k in (0, 1, 5)},
                unordered_overlap_excess=excess, verified_supporting_edges=repair_edges,
                common_unmarked_pentagons=common)


def main():
    ear_examples()
    data = json.loads(Path(__file__).with_name('controls.json').read_text())
    source = {k: integer_points(v['points']) for k, v in data['sources'].items()}
    for configuration in data['configurations']:
        indices = configuration['labels']
        coords = [source[configuration['source']][i] for i in indices]
        corners = [indices.index(i) for i in configuration['corners']]
        result = audit(coords, corners, configuration['expected_heptagons'])
        print(configuration['name'], json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
