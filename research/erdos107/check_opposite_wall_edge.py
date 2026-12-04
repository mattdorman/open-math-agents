"""Replay two single-triple flips and reconstruct every changed heptagon from its hexagon."""

from itertools import combinations
from pathlib import Path
import json

from check_controls import convex_subsets, determinant, labels, subset_mask


def audit(points, other_height, triple, expected, opposite_count):
    a, b, c = triple
    moved = list(points)
    moved[b] = (points[b][0], other_height)
    assert points[a][0] < points[b][0] < points[c][0]

    def area(drawing, indices):
        return determinant(*(drawing[i] for i in indices))

    if area(points, triple) < 0:
        points, moved = moved, points
    assert area(points, triple) > 0 > area(moved, triple)
    changed = set()
    for t in combinations(range(len(points)), 3):
        product = area(points, t) * area(moved, t)
        assert product != 0
        if product < 0:
            changed.add(frozenset(t))
    assert changed == {frozenset(triple)}

    original = convex_subsets(points)
    old = {s for s in original if s.bit_count() == 7}
    new = {s for s in convex_subsets(moved) if s.bit_count() == 7}
    outer_pair = subset_mask((a, c))
    opposite = {i for i in range(len(points)) if i not in triple and area(points, (a, c, i)) < 0}
    assert len(opposite) == opposite_count
    lost, gained = set(), set()
    for face in original:
        if face.bit_count() != 6 or face & outer_pair != outer_pair or face & (1 << b):
            continue
        sides = [area(points, (a, c, k)) for k in labels(face ^ outer_pair)]
        if min(sides) > 0:
            lost.add(face | (1 << b))
        elif max(sides) < 0:
            gained.add(face | (1 << b))
    assert old - new == lost and new - old == gained
    assert (len(old), len(new)) == expected
    assert not old & new
    print(f'{len(points)} points: lost {len(lost)}, gained {len(gained)}, '
          f'{len(opposite)} other points on the replacement side')


def main():
    directory = Path(__file__).resolve().parent
    base = json.loads((directory / 'mutation_saturation.json').read_text())
    triple = tuple(base['source_labels'].index(i) for i in (9, 11, 12))
    audit(base['points'], -908315554, triple, (177, 0), 16)

    controls = json.loads((directory / 'controls.json').read_text())
    case = next(c for c in controls['configurations'] if c['name'] == 'Unique unmarked heptagon')
    source = controls['sources'][case['source']]['points']
    points = [source[i] for i in case['labels']]
    triple = tuple(case['labels'].index(i) for i in (2, 3, 4))
    audit(points, -226999418, triple, (1, 2001), 26)


if __name__ == '__main__':
    main()
