"""Replay the sharp threshold of six free points for five fixed wedge observers."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json

from check_aligned_wall import check_resolution
from check_controls import determinant
from check_opposite_pair_lines import radial_order
from check_short_swap_obstruction import chain_audit
from check_wedge_insertion import points
from check_wedge_two_insertions import insertion_atoms, interpret, regenerate


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate the checked deductions with the pinned prover')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    data = json.loads((directory/'wedge_six_insertions.json').read_bytes())
    ten, before = points(directory)
    fixed, moving = ten[:23]+[ten[28]], ten[-1]
    base = fixed+[moving]
    assert data['points'] == base and len(base) == 25
    # Labels 19 through 23 are the four first-group vertices and the last
    # third-group vertex. All five see the same five cap edges.
    for z in fixed[19:]:
        assert determinant(fixed[0], fixed[1], z) < 0
        assert [i for i in range(6) if determinant(fixed[13+i], fixed[13+(i+1)%6], z) > 0] == list(range(5))
    seed, five = fixed[:19], fixed[19:]
    seed_order = [1, 0, 4, 2, 3, *range(5,19)]
    assert all(radial_order(z, seed) == seed_order for z in five)
    for j, p in enumerate(seed):
        ranks = list(range(5))
        assert radial_order(p, five) == (ranks if j in (0,1,4) else ranks[::-1])
    assert all((determinant(five[i], five[j], five[k]) > 0) == (k < 4)
               for i,j,k in combinations(range(5),3))
    assert chain_audit(fixed+[before]) == (1, 7) and chain_audit(base) == (0, 6)
    assert chain_audit(ten[:-1]+[before]) == (41, 7) and chain_audit(ten) == (0, 6)
    print('The fixed five lose their only heptagon. Five further old points can still lose all 41.')

    atoms = insertion_atoms(len(base), 31)
    rules = data['rules']
    assert len(atoms) == 2195 and Counter(r[0] for r in rules) == {0:5503, 1:800, 2:21}
    units = {tuple(r[1:]) for r in rules if r[0] == 2}
    fresh = range(25, 31)
    assert units == {(0,1,z) for z in fresh} | {(0,j,i) for i,j in combinations(fresh,2)}
    rows = [interpret(rule, base, atoms, (4,5,24), ordered_free=True) for rule in rules]
    cnf = f'p cnf {len(atoms)} {len(rows)}\n'+''.join(' '.join(map(str, row))+' 0\n' for row in rows)
    assert cnf == data['cnf']
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        trace = folder/'proof.lrat'
        trace.write_text(data['lrat'])
        assert check_resolution(rows, trace) == 19861
        if args.rebuild:
            root = directory.parents[1]
            version = (root/'.oma/formal-conjectures/lean-toolchain').read_text().strip()
            solver = root/'.oma/elan/toolchains'/version.replace('/', '--').replace(':', '---')/'bin/cadical'
            assert regenerate(solver, cnf, len(rows), folder) == data['lrat']
            print('Regenerated the 19,861 deductions byte for byte.')
    print('6,324 geometric clauses cover six additional points in general position on the old side.')


if __name__ == '__main__':
    main()
