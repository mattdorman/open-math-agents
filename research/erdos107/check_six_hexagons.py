"""Find heptagons using six hexagons and three line-side tests.

Only six-point masks and signs on lines through a candidate pair enter the
certificate search. The sign of the common triple resolves the two possible
outputs after a certificate has been found. Seven-point masks are used only
to check the outputs independently.
"""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json

from check_controls import check_target_hypotheses, convex_subsets, determinant, integer_points, labels, subset_mask
from check_nested_edge import Geometry


def find_certificates(geometry, active, hexagons, corners, *, require_marked=True):
    pairs_to_quartets = defaultdict(int)
    quartet_indices = {}
    for h in sorted(hexagons):
        for i, j in combinations(labels(h), 2):
            pair = geometry.bits[i] | geometry.bits[j]
            core = h ^ pair
            idx = quartet_indices.setdefault(core, len(quartet_indices))
            pairs_to_quartets[pair] |= 1 << idx
    quartets = tuple(quartet_indices)
    edge_masks = [subset_mask(edge) for edge in zip(corners, corners[1:])]
    marked_quartets = sum(1 << idx for q, idx in quartet_indices.items()
                          if any((q & e).bit_count() == 1 for e in edge_masks))
    candidates = active & ~subset_mask(corners) if require_marked else active
    found = {}
    accessible = 0
    conflicts = 0
    for i, j, k in combinations(labels(candidates), 3):
        bi, bj, bk = geometry.bits[i], geometry.bits[j], geometry.bits[k]
        triple = bi | bj | bk
        pool = pairs_to_quartets[bi | bj] & pairs_to_quartets[bi | bk] & pairs_to_quartets[bj | bk]
        marked = pool & marked_quartets if require_marked else pool
        if not marked:
            continue
        accessible += 1
        # This bit at an observer counts, modulo two, the positive sides of
        # the three candidate lines. It does not use the turn i,j,k.
        parity = geometry.left[i][j] ^ geometry.left[i][k] ^ geometry.left[j][k]
        representative = {}
        for idx in labels(marked):
            a = quartets[idx]
            side = bool(parity & a)
            assert parity & a in (0, a)
            representative.setdefault(side, a)
        for idx in labels(pool):
            b = quartets[idx]
            assert parity & b in (0, b)
            side = bool(parity & b)
            if not (a := representative.get(not side)):
                continue
            conflicts += 1
            # The certificate already forces one heptagon. Now identify it.
            positive_turn = bool(geometry.left[i][j] & bk)
            h = triple | (b if side == positive_turn else a)
            found.setdefault(h, (triple, a, b))
    return accessible, conflicts, found


def verify_witness(points, known_hexagons, h, witness):
    triple, a, b = witness
    vertices = tuple(labels(triple))
    assert triple.bit_count() == 3 and a.bit_count() == b.bit_count() == 4
    assert not triple & (a | b) and not a & b
    assert all(core | subset_mask(pair) in known_hexagons
               for core in (a, b) for pair in combinations(vertices, 2))
    ar = points[next(labels(a))]
    br = points[next(labels(b))]
    relative = [determinant(ar, points[i], points[j]) * determinant(br, points[i], points[j])
                for i, j in combinations(vertices, 2)]
    assert relative[0] * relative[1] * relative[2] < 0
    assert h in (a | triple, b | triple)


def controls():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder / 'controls.json').read_text())
    sources = {k: integer_points(v['points']) for k, v in data['sources'].items()}
    for c in data['configurations']:
        ids = c['labels']
        yield (c['name'], [sources[c['source']][i] for i in ids],
               [ids.index(i) for i in c['corners']], ids, c['expected_heptagons'], c['expected_heptagons'])
    c = json.loads((folder / 'interior_control.json').read_text())
    yield (c['name'], integer_points(c['points']), c['corners'],
           list(range(len(c['points']))), len(c['heptagons']), len(c['heptagons']))
    original = data['configurations'][0]
    shifted = sorted((set(original['labels']) - {0}) | {7})
    yield ('Replacement of 0 by 7', [sources[original['source']][i] for i in shifted],
           [shifted.index(i) for i in original['corners']], shifted, 360, 0)


def main():
    options = ArgumentParser(description=__doc__)
    options.add_argument('--deletions', action='store_true', help='Also test all seven heptagon-free 32-point controls.')
    args = options.parse_args()
    for name, points, corners, ids, expected, recovered in controls():
        family = convex_subsets(points)
        hexagons = {h for h in family if h.bit_count() == 6}
        actual = {h for h in family if h.bit_count() == 7}
        assert len(actual) == expected
        check_target_hypotheses(points, corners, hexagons)
        geometry = Geometry(points)
        if name == 'Interior heptagons':
            stored = json.loads(Path(__file__).with_name('interior_control.json').read_text())
            edges = [pair for pair in combinations(range(len(points)), 2)
                     if geometry.left[pair[0]][pair[1]] in (0, geometry.full ^ subset_mask(pair))]
            hull = {i for pair in edges for i in pair}
            assert hull == set(stored['hull'])
            assert actual == {subset_mask(vertices) for vertices in stored['heptagons']}
            assert all(not h & subset_mask(hull) for h in actual)
        accessible, conflicts, result = find_certificates(geometry, geometry.full, hexagons, corners)
        assert set(result) <= actual and len(result) == recovered
        if recovered == 0:
            assert not any(h & subset_mask(corners) for h in actual)
            all_triples, all_conflicts, all_outputs = find_certificates(
                geometry, geometry.full, hexagons, corners, require_marked=False)
            assert len(hexagons) == 45_478 and not all_conflicts and not all_outputs
            print(name, json.dumps(dict(hexagons=len(hexagons), actual=len(actual),
                                        marked_accessible_triples=accessible, marked_outputs=len(result),
                                        all_accessible_triples=all_triples, unrestricted_outputs=len(all_outputs))),
                  flush=True)
            continue
        for h, witness in result.items():
            verify_witness(points, hexagons, h, witness)
        h = min(result)
        witness = dict(zip(('triple', 'marked_quartet', 'other_quartet', 'heptagon'),
                           ([ids[i] for i in labels(m)] for m in (*result[h], h))))
        print(name, json.dumps(dict(accessible_triples=accessible, opposite_comparisons=conflicts,
                                    recovered=len(result), actual=expected, example=witness)), flush=True)
        if args.deletions and len(actual) == 1:
            for i in labels(h):
                active = geometry.full ^ geometry.bits[i]
                sub = {r for r in hexagons if not r & geometry.bits[i]}
                _, conflicts, found = find_certificates(geometry, active, sub, corners)
                assert not conflicts and not found
            print('All seven 32-point deletions have zero conflicting comparisons.')


if __name__ == '__main__':
    main()
