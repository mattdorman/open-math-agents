"""Reconstruct both one-sided saturation certificates and the sharp three-crossing insertion."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_controls
from check_aligned_wall import check_resolution
from check_controls import determinant
from check_short_swap_obstruction import chain_audit
from check_wedge_insertion import points
from check_wedge_two_insertions import insertion_atoms, interpret, regenerate
from check_zero_crossing_segments import meets


def check_gate(path, fixed, gate, rebuild=None):
    data = json.loads(path.read_bytes())
    assert data['points'] == fixed
    atoms = insertion_atoms(29, 30)
    fixed_bits = {
        atoms[0, 1, 29]: False,
        atoms[0, gate, 29]: gate == 4,
        atoms[1, gate, 29]: gate == 4,
    }
    rows = []
    for rule in data['rules']:
        original = interpret(rule, fixed, atoms, None)
        assert not any(abs(lit) in fixed_bits and fixed_bits[abs(lit)] == (lit > 0) for lit in original)
        rows.append([lit for lit in original if abs(lit) not in fixed_bits])
    expected = {2: ({0:39, 1:2}, 39), 4: ({0:708, 1:108}, 312)}
    kinds, steps = expected[gate]
    assert Counter(r[0] for r in data['rules']) == kinds
    cnf = f'p cnf {len(atoms)} {len(rows)}\n' + ''.join(' '.join(map(str, r))+' 0\n' for r in rows)
    assert cnf == data['cnf']
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        proof = directory/'certificate.lrat'
        proof.write_text(data['lrat'])
        assert check_resolution(rows, proof) == steps
        if rebuild is not None:
            assert regenerate(rebuild, cnf, len(rows), directory) == data['lrat']


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate both retained refutations')
    args = parser.parse_args()
    src = Path(check_controls.__file__).resolve().parent
    root = src.parents[1]
    raw, _ = points(src)
    fixed = raw[:-1]
    assert len(fixed) == 29 and chain_audit(fixed) == (0, 6)
    assert all(not meets(*fixed[:2], fixed[r], z) for r in range(2, 19) for z in fixed[19:])
    solver = None
    if args.rebuild:
        version = (root/'.oma/formal-conjectures/lean-toolchain').read_text().strip()
        solver = root/'.oma/elan/toolchains'/version.replace('/','--').replace(':','---')/'bin/cadical'
    for gate in (2, 4):
        check_gate(Path(__file__).with_name(f'tenth_flank_{gate}.json'), fixed, gate, solver)
    sharp = [21245254994457449*10**39, 7081751664820778*10**39]
    assert all(determinant(*t) for t in combinations([*fixed, sharp], 3))
    assert [r for r in range(2, 19) if meets(*fixed[:2], fixed[r], sharp)] == [2, 3, 4]
    assert chain_audit([*fixed, sharp]) == (0, 6)
    print('Both one-sided exclusions verified: 857 geometric clauses and 351 retained RUP deductions.')
    print('The published ten-observer configuration and the three-crossing insertion both avoid seven.')


if __name__ == '__main__':
    main()
