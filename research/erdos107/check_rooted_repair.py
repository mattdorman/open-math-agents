"""Replay a labelled RUP certificate against the public Erdős 107 control.

Place the program and replacement_packet_certificate.json next to controls.json and
check_controls.py, or pass --controls-dir. Python's standard library suffices.
The proof assumes the selected seven-sets are all nonconvex, and refutes that
assumption from the indicated source hexagons and angular packet constraints.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys

def verify(data, points, labels, marks, det):
    assert data['schema'] == 'ordered-quadruple-rup-1' and data['case_labels'] == labels and (data['marks'] == marks)
    p = dict(zip(labels, points, strict=True))
    assert len(p) == len(points) and all((det(*t) != 0 for t in combinations(points, 3)))
    edges = [set(e) for e in zip(marks, marks[1:])]

    def convex(q):
        for a, b, c, d in combinations((p[v] for v in q), 4):
            if det(a, b, c) * det(a, b, d) * det(a, c, d) * det(b, c, d) <= 0:
                return False
        return True

    def checked_set(vs, k):
        assert tuple(sorted(set(vs))) == tuple(vs) and len(vs) == k and all((i in p for i in vs))
        return tuple(vs)
    atoms = [checked_set(a, 4) for a in data['atoms']]
    atom = {a: i for i, a in enumerate(atoms, 1)}
    assert len(atoms) == len(atom)

    def literal(labels):
        return atom[tuple(sorted(labels))]
    orders = {int(r): order for r, order in data['orders'].items()}
    for root, order in orders.items():
        assert sorted(order) == sorted(set(labels) - {root})
        assert all((det(p[root], p[i], p[j]) > 0 for i, j in combinations(order, 2)))
    base = []
    sources = set()
    sevens = set()
    kinds = Counter()
    for tag, row in data['initial']:
        kind, *d = tag
        kinds[kind] += 1
        if kind == 'source':
            h, q = d
            h = checked_set(h, 6)
            q = checked_set(q, 4)
            assert set(q) <= set(h) and any((len(set(h) & edge) == 1 for edge in edges))
            if h not in sources:
                assert convex(h)
                sources.add(h)
            expected = [-literal(q)]
        elif kind == 'parity':
            pentad, pattern = d
            checked_set(pentad, 5)
            assert 0 <= pattern < 32 and pattern.bit_count() % 2
            expected = [-literal(q) if pattern >> i & 1 else literal(q) for i, q in enumerate(combinations(pentad, 4))]
        elif kind == 'packet':
            root, quad, i, j, k, first = d
            checked_set(quad, 4)
            assert root in orders and root not in quad and (0 <= i < j < k < 4) and (first in (0, 1))
            q = [v for v in orders[root] if v in quad]
            triples = list(combinations(q, 3))
            x, y, z = (literal((root, *triples[t])) for t in (i, j, k))
            expected = [-x, y, -z] if first else [x, -y, z]
        elif kind == 'no_seven':
            h, = d
            h = checked_set(h, 7)
            sevens.add(h)
            expected = [literal(q) for q in combinations(h, 4)]
        else:
            raise ValueError(kind)
        assert expected == row
        base.append(row)
    additions = 0
    hints = 0
    for idx, row, refs in data['learned']:
        assert idx == len(base) + 1 and refs
        assert all((1 <= abs(z) <= len(atoms) for z in row))
        assigned = {-z for z in row}
        assert not any((-z in assigned for z in assigned))
        for t, r in enumerate(refs):
            assert 1 <= r < idx
            old = base[r - 1]
            assert not any((z in assigned for z in old))
            unknown = [z for z in old if -z not in assigned]
            if t == len(refs) - 1:
                assert not unknown
            else:
                assert len(unknown) == 1
                assigned.add(unknown[0])
            hints += 1
        base.append(row)
        additions += 1
    assert additions and base[-1] == []
    actual = [list(s) for s in sorted(sevens) if convex(s)]
    assert actual
    atom_labels = set().union(*map(set, atoms))
    source_labels = set().union(*map(set, sources))
    file_input = {'roots': list(orders), 'atoms': len(atoms), 'atom_labels': len(atom_labels), 'source_hexagons': len(sources), 'source_labels': len(source_labels), 'extra_source_labels': sorted(source_labels - atom_labels), 'subconfiguration_labels': sorted(atom_labels | source_labels), 'initial': len(data['initial']), 'input_kinds': dict(kinds), 'rup_additions': additions, 'rup_hints': hints, 'terminal_empty': True, 'actual_convex_candidates': actual}
    return file_input

def main():
    here = Path(__file__).resolve().parent
    parser = ArgumentParser(description=__doc__)
    default = here
    parser.add_argument('--controls-dir', type=Path, default=default)
    parser.add_argument('certificate', nargs='?', type=Path, default=here / 'replacement_packet_certificate.json')
    args = parser.parse_args()
    sys.path.insert(0, str(args.controls_dir))
    from check_controls import determinant, integer_points
    d = json.loads(args.certificate.read_text())
    dataset = json.loads((args.controls_dir / 'controls.json').read_text())
    case = next((c for c in dataset['configurations'] if c['name'] == 'One-point replacement'))
    source = integer_points(dataset['sources'][case['source']]['points'])
    receipt = verify(d, [source[i] for i in case['labels']], case['labels'], case['corners'], determinant)
    print(json.dumps({'certificate_sha256': sha256(args.certificate.read_bytes()).hexdigest(), **receipt}), flush=True)
if __name__ == '__main__':
    main()
