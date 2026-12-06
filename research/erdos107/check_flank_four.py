"""Check the 33-point protected-flank certificate and its 169-crossing example."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys


def dimacs(rows):
    return f'p cnf 4316 {len(rows)}\n' + ''.join(' '.join(map(str, row)) + ' 0\n' for row in rows)


def regenerate(solver, folder, original, proof):
    from build_angular_seventeen import trace_core

    with TemporaryDirectory() as temporary:
        work = Path(temporary)
        matrix, trace = work / 'original.cnf', work / 'solver.lrat'
        matrix.write_bytes(gzip.decompress((folder / 'flank_four_solver_input.cnf.gz').read_bytes()))
        lines = matrix.read_text().splitlines()
        assert lines[0] == 'p cnf 4316 82220' and len(lines) == 82221
        found = subprocess.run([solver, '-q', '-n', '--no-binary', '--lrat', '-t', '90', matrix, trace],
                               capture_output=True, timeout=110)
        assert found.returncode == 20, found.stderr
        roots, steps = trace_core(trace, 82220)
        compact = f'p cnf 4316 {len(roots)}\n' + ''.join(lines[i] + '\n' for i in roots)
        assert compact == original
        rename = {k: n for n, k in enumerate(roots, 1)}
        packed = []
        for i, (k, row, hints) in enumerate(steps, len(roots)+1):
            rename[k] = i
            packed.append(' '.join(map(str, [i, *row, 0, *(rename[v] for v in hints), 0])) + '\n')
        assert ''.join(packed) == proof
    print('The pinned solver reproduced the retained formula and all 25,735,740 LRAT bytes.')


def check(source, folder, rebuild=False):
    sys.path.insert(0, str(source))
    from check_aligned_wall import check_resolution
    from check_wedge_insertion import points
    from check_wedge_two_insertions import insertion_atoms, interpret
    from wing4_example import verify

    geometry = json.loads((folder / 'flank_four_geometry.json').read_bytes())
    proof = json.loads((folder / 'flank_four_proof.json').read_bytes())
    frame, _ = points(source)
    fixed = frame[:19] + [frame[-1]]
    assert fixed == geometry['points']

    atoms = insertion_atoms(20, 33)
    constant = 1_000_000
    lookup = {v: v for v in atoms.values()}
    for z in range(20, 33):
        lookup[atoms[0, 1, z]] = -constant
        lookup[atoms[1, 4, z]] = atoms[0, 4, z]
    for i, j in combinations(range(20, 33), 2):
        lookup[atoms[0, i, j]] = constant

    rows = []
    for rule in geometry['rules']:
        physical = interpret(rule, fixed, atoms, (4, 5, 19))
        translated = [(1 if v > 0 else -1) * lookup[abs(v)] for v in physical]
        row = list(dict.fromkeys(v for v in translated if v != -constant))
        assert row and constant not in row and not set(row).intersection(-v for v in row)
        rows.append(row)
    assert len(rows) == 34_636 and dimacs(rows) == geometry['cnf']

    # Above and below the open chord, det(1,r,z) - det(0,r,z) is strictly positive.
    permitted = {(-atoms[0, r, z], atoms[1, r, z]) for r in range(2, 19) for z in range(20, 33)}
    gap_text = (folder / 'flank_four_gap.cnf').read_text()
    gaps = [list(map(int, line.split()[:-1])) for line in gap_text.splitlines()[1:]]
    assert len(gaps) == 205 and dimacs(gaps) == gap_text and all(tuple(row) in permitted for row in gaps)
    rows.extend(gaps)
    assert dimacs(rows) == proof['cnf']
    with TemporaryDirectory() as temporary:
        trace = Path(temporary) / 'flank-four.lrat'
        trace.write_text(proof['lrat'])
        assert check_resolution(rows, trace) == 79_408
    print('All 34,841 physical source clauses and 79,408 reachable RUP deductions passed.')
    verify(source)
    if rebuild:
        root = source.resolve().parents[1]
        version = (root / '.oma/formal-conjectures/lean-toolchain').read_text().strip()
        solver = root / '.oma/elan/toolchains' / version.replace('/', '--').replace(':', '---') / 'bin/cadical'
        regenerate(solver, folder, proof['cnf'], proof['lrat'])


if __name__ == '__main__':
    folder = Path(__file__).resolve().parent
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=folder)
    parser.add_argument('--rebuild', action='store_true', help='reproduce the retained CNF and LRAT byte for byte')
    args = parser.parse_args()
    check(args.source, folder, args.rebuild)
