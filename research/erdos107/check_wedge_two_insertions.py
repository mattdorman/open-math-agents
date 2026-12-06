"""Check the two-observer certificate from its integer geometry and resolution trace."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from build_angular_seventeen import trace_core
from check_aligned_wall import check_resolution
from check_controls import convex_subsets, determinant
from check_short_swap_obstruction import chain_audit
from check_wedge_insertion import points


def insertion_atoms(base, size):
    """Index each increasing triple containing one or more inserted points."""
    fresh = range(base, size)
    triples = (fixed + new
               for count in range(1, min(3, size-base)+1)
               for new in combinations(fresh, count)
               for fixed in combinations(range(base), 3-count))
    return {triple: number for number, triple in enumerate(triples, 1)}


def interpret(rule, fixed, atoms, ambiguous, ordered_free=False):
    kind, *data = rule
    if kind == 2:
        a, b, z = data
        if (a, b) == (0, 1) and z >= len(fixed):
            return [-atoms[a, b, z]]
        assert ordered_free and a == 0 and len(fixed) <= z < b
        return [atoms[0, z, b]]
    if kind == 0:
        o, a, b, c, d, mask = data
        assert len({o, a, b, c, d}) == 5 and 0 <= mask < 64
        triples = [(o, a, b), (o, c, d), (o, a, c), (o, b, d), (o, a, d), (o, b, c)]
        signs = [bool(mask & (1 << i)) for i in range(6)]
        # In the alternating radial determinant identity the three terms
        # would all have the same strict sign.
        left = signs[0] == signs[1]
        middle = signs[2] == signs[3]
        right = signs[4] == signs[5]
        assert left != middle and left == right
    else:
        assert kind == 1 and len(data) == len(set(data)) == 7 and max(data) >= len(fixed)
        triples = list(combinations(data, 3))
        signs = [True] * len(triples)
    clause = []
    for (i, j, k), positive in zip(triples, signs, strict=True):
        ordered = tuple(sorted((i, j, k)))
        assert ordered != ambiguous
        if ordered in atoms:
            odd = ((i > j) + (i > k) + (j > k)) % 2
            # The clause excludes simultaneous truth of every signed demand.
            clause.append((1 if odd == positive else -1) * atoms[ordered])
        else:
            value = determinant(fixed[i], fixed[j], fixed[k])
            assert value != 0 and (value > 0) == positive
    assert clause and len(set(map(abs, clause))) == len(clause)
    return clause


def regenerate(solver, cnf, count, folder):
    """Run the pinned prover, retaining exactly the deductions of its final empty clause."""
    source, output = folder/'source.cnf', folder/'solver.lrat'
    source.write_text(cnf)
    result = subprocess.run([solver, '-q', '-n', '--lrat', '--no-binary', source, output],
                            capture_output=True, timeout=150)
    assert result.returncode == 20, result.stderr
    _, derived = trace_core(output, count)
    index = {i:i for i in range(1, count+1)}
    index.update({step:count+i for i, (step, _, _) in enumerate(derived, 1)})
    return ''.join(' '.join(map(str, [index[step], *row, 0, *(index[h] for h in hints), 0]))+'\n'
                   for step, row, hints in derived)


def control(fixed, base, directory):
    """Restore the tenth point of the losing example and then a middle-group point."""
    old = json.loads((directory/'wedge_ten_observers.json').read_text())['old']
    u, v = base[23], old[4]
    assert determinant(fixed[0], fixed[1], u) < 0 and determinant(fixed[0], fixed[1], v) < 0
    assert chain_audit(fixed+[u]) == (0, 6)
    sevens = {mask for mask in convex_subsets(fixed+[u, v]) if mask.bit_count() == 7}
    assert len(sevens) == 7056
    assert all(mask & (1 << 30) and not mask & (1 << 28) for mask in sevens)
    print('One additional old point can still leave zero. Restoring a second group gives 7,056 stationary sevens.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='rerun the pinned prover and compare the trace')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    data = json.loads((directory/'wedge_two_insertions.json').read_bytes())
    base, _ = points(directory)
    fixed = base[:23]+base[24:]
    assert data['points'] == fixed and len(fixed) == 29
    atoms = insertion_atoms(29, 31)
    assert len(atoms) == 841 and Counter(r[0] for r in data['rules']) == {0:2446, 1:247, 2:2}
    rows = [interpret(rule, fixed, atoms, (4,5,28)) for rule in data['rules']]
    cnf = f'p cnf {len(atoms)} {len(rows)}\n'+''.join(' '.join(map(str, row))+' 0\n' for row in rows)
    assert cnf == data['cnf']
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        proof = folder/'given.lrat'
        proof.write_text(data['lrat'])
        assert check_resolution(rows, proof) == 1062
        if args.rebuild:
            root = directory.parents[1]
            version = (root/'.oma/formal-conjectures/lean-toolchain').read_text().strip()
            solver = root/'.oma/elan/toolchains'/version.replace('/', '--').replace(':', '---')/'bin/cadical'
            assert regenerate(solver, cnf, len(rows), folder) == data['lrat']
            print('The pinned solver regenerated the exact trace.')
    print('Verified 2,695 geometric clauses and 1,062 deductions for two freely placed opposite points.')
    control(fixed, base, directory)


if __name__ == '__main__':
    main()
