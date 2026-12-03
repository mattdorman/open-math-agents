"""Check the fourteen-point support using public coordinate labels."""

from itertools import combinations
from math import comb
from pathlib import Path
import json

from check_controls import convex_subsets, determinant, integer_points, labels, subset_mask


def main():
    directory = Path(__file__).resolve().parent
    data = json.loads((directory / 'controls.json').read_text())
    protocol = json.loads((directory / 'witness_protocol.json').read_text())
    rows = integer_points(data['sources'][protocol['source']]['points'])
    ids = protocol['ambient_source_labels']
    coords = [rows[i] for i in ids]
    index = {source: i for i, source in enumerate(ids)}
    member = lambda source: 1 << index[source]
    mask = lambda seq: subset_mask(index[i] for i in seq)
    support = mask(protocol['witness_source_labels'])
    corners = protocol['corners']
    full = (1 << len(ids)) - 1
    family = convex_subsets(coords)
    hexagons = {q for q in family if q.bit_count() == 6}
    heptagons = {q for q in family if q.bit_count() == 7}
    assert len(heptagons) == 1 and all(q & ~support for q in heptagons)
    assert sum(not q & ~support for q in hexagons) == protocol['hexagons_in_W']
    assert support.bit_count() == 14 and comb(14, 7) == protocol['seven_subsets_tested']
    a, _, c = corners
    assert mask([*corners, protocol['outside']]) & ~support == 0
    assert determinant(rows[c], rows[a], rows[protocol['outside']]) < 0
    used = 0
    for root, (first, second) in protocol['radial'].items():
        root = int(root)
        assert all(mask(seq) in hexagons and root in seq for seq in (first, second))
        assert all(determinant(rows[root], rows[i], rows[j]) >= 0
                   for i in first for j in second if root != i and root != j)
        used |= mask(first) | mask(second)
    assert used == support
    for item in protocol['repair_families']:
        edge = mask(item['edge'])
        common = full
        for sequence in item['hexagons']:
            q = mask(sequence)
            assert q in hexagons and not q & ~support and (edge & q).bit_count() == 1
            common &= q
        assert not common & ~edge

    def spans(root):
        others = [v for v in ids if v != root]
        order = sorted(others, key=lambda j: sum(
            determinant(rows[root], rows[i], rows[j]) > 0 for i in others))
        assert all(determinant(rows[root], rows[i], rows[j]) > 0 for i, j in combinations(order, 2))
        ranks = {v: k for k, v in enumerate(order)}
        for h in hexagons:
            if h & member(root):
                positions = [ranks[ids[i]] for i in labels(h ^ member(root))]
                yield h, min(positions), max(positions)

    left = tuple(spans(a))
    latest_start = max(lo for _, lo, _ in left)
    forced = {h for h, _, hi in left if hi <= latest_start}
    assert len(forced) == 1
    block = next(iter(forced))
    right = tuple(spans(c))
    sizes = [(block | x | y).bit_count() for x, _, end in right for y, start, _ in right if end <= start]
    assert len(sizes) == 46_080 and min(sizes) == protocol['minimum_size']
    print('The full 33-point deletion conditions hold on 14 heptagon-free points. '
          'The two outer radial witnesses require at least 14.')


if __name__ == '__main__':
    main()
