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

    a, b, c = corners
    marked = subset_mask(corners)
    common = sum(1 for p in family if p.bit_count() == 5 and not p & marked
                 and p | (1 << a) in family and p | (1 << c) in family)
    assert all(not h & marked for h in seven)
    assert common == 0
    return dict(pairs_by_successful_erasures={k: pair_counts[k] for k in (0, 1, 5)},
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
