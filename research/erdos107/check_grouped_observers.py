"""Independently check the three-observer wall certificate and regenerate its packed deductions."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

from check_controls import determinant
from check_full_observer_columns import full_columns
from check_one_crossing_thirteen import affine_row, dimacs, ordinary_order
from check_wedge_insertion import points
from check_wedge_two_insertions import insertion_atoms, interpret
from check_zero_crossing_thirteen import normalize
from packed_rup_replay import check_packed_proof, regenerate


def observer_rows(atoms, limit):
    first = len(atoms) + 1
    rows = []
    for j in range(13):
        z = 20 + j
        for r in range(2, 19):
            a, b = atoms[0, r, z], atoms[1, r, z]
            rows.extend(([-a, b, first + j], [a, -b, first + j]))
    for group in combinations(range(13), limit + 1):
        rows.append([-(first + j) for j in group])
    return first + 12, rows


def geometry(folder):
    data = json.loads((folder / 'grouped_observers.json').read_bytes())
    ref, _ = points(folder)
    seed = ref[:19] + [ref[-1]]
    assert seed == data['points'] and data['observerLimit'] == 3
    atoms = insertion_atoms(20, 33)
    projection = ordinary_order(atoms)
    rules = data['rules']
    assert Counter(r[0] for r in rules) == {0: 76397, 1: 11900, 3: 1742}
    rows = []
    for i, r in enumerate(rules):
        assert (r[0] == 3) == (i >= len(rules) - 1742)
        original = affine_row(r, seed, atoms) if r[0] == 3 else interpret(r, seed, atoms, (4, 5, 19))
        rows.append(normalize(original, projection))
    assert dimacs(len(atoms), rows) == data['geometryCnf']
    variables, auxiliary = observer_rows(atoms, data['observerLimit'])
    assert len(auxiliary) == 1157 and variables == 4329
    assert dimacs(variables, rows + auxiliary) == data['cnf']
    for k in (2, 3):
        stationary, before, after = full_columns(folder, k)
        p = stationary[:19] + [after] + stationary[19:]
        v = {i: determinant(*(p[j] for j in t)) > 0 for t, i in atoms.items()}
        hits = {(r, z) for z in range(20, 33) for r in range(2, 19)
                if v[atoms[0, r, z]] != v[atoms[1, r, z]]}
        active = {z for _, z in hits}
        assert len(hits) == 17 * k and len(active) == k
        for z in range(20, 33):
            v[4317 + z - 20] = z in active
        assert all(any(v[abs(lit)] == (lit > 0) for lit in row) for row in auxiliary)
        violated = [r for r, row in zip(rules, rows, strict=True)
                    if all(v[abs(lit)] != (lit > 0) for lit in row)]
        assert violated and all(r[0] == 1 for r in violated)
        for mover in (before, after):
            p[19] = mover
            assert all(determinant(*(p[j] for j in t)) > 0 for r in violated for t in combinations(r[1:], 3))
    return data['cnf'], rows + auxiliary


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate the complete retained proof')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    cnf, rows = geometry(folder)
    packed = folder / 'grouped_observers.rup'
    assert check_packed_proof(rows, packed) == 346644
    print('Checked 90,039 geometric clauses, 1,157 endpoint clauses and 346,644 deductions.')
    print('The 34- and 51-crossing controls each realize a surviving seven from the certificate.')
    if args.rebuild:
        regenerate(folder, cnf, len(rows), packed,
                   '277fea8cf3bc82bfc4d9df609096a41f7fa5362ada1e32c0f5c8b3e4a428c5b4')


if __name__ == '__main__':
    main()
