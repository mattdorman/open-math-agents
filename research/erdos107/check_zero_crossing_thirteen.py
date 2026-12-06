"""Replay the zero-crossing 33-point exclusion with all thirteen old points free."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json

from check_aligned_wall import check_resolution
from check_controls import determinant
from check_opposite_pair_lines import radial_order
from check_total_crossings import audit_flip
from check_wedge_insertion import points
from check_wedge_two_insertions import insertion_atoms, interpret, regenerate


CONSTANT = 1_000_000
BASE = 20
SIZE = 33


def representatives(atoms):
    """The anchors agree across each noncrossing mixed segment.

    The new labels are sorted by their rays from anchor zero. Positive
    and negative constants record that sorting and the open old half-plane.
    """
    lookup = {i:i for i in atoms.values()}
    for z in range(BASE, SIZE):
        for r in range(2,19):
            lookup[atoms[1,r,z]] = atoms[0,r,z]
        lookup[atoms[0,1,z]] = -CONSTANT
        for j in range(z+1,SIZE):
            lookup[atoms[0,z,j]] = CONSTANT
    return lookup


def normalize(row, lookup):
    transformed = [(1 if v>0 else -1)*lookup[abs(v)] for v in row]
    assert CONSTANT not in transformed
    result = list(dict.fromkeys(v for v in transformed if v != -CONSTANT))
    assert result and not set(result).intersection(-v for v in result)
    return result


def sample(directory, fixed, before, atoms, lookup):
    old = json.loads((directory/'wedge_ten_observers.json').read_text())['old']
    seed, post = fixed[:19], fixed[19]
    ordered = [old[i] for i in radial_order(seed[0],old)]
    drawing = [*fixed,*ordered]
    truth = {a:determinant(*(drawing[i] for i in t))>0 for t,a in atoms.items()}
    assert all(determinant(*(drawing[i] for i in t)) for t in combinations(range(SIZE),3))
    for a,b in lookup.items():
        expected = (b>0) if abs(b)==CONSTANT else truth[b]
        assert truth[a] == expected
    result = audit_flip(seed+old, before, post, range(2,19), range(19,32))
    assert result['crossings'] == 0
    assert (result['lost'],result['gained'],result['stationary']) == (75,0,21168)
    print('The full 33-point wall realizes the sign identifications and has 21,168 stationary survivors.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate the complete retained trace')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    data = json.loads((folder/'zero_crossing_thirteen.json').read_bytes())
    example, before = points(folder)
    fixed = example[:19]+[example[-1]]
    assert fixed == data['points'] and len(fixed) == BASE
    atoms = insertion_atoms(BASE,SIZE)
    lookup = representatives(atoms)
    assert len(atoms)==4316 and Counter(r[0] for r in data['rules']) == {0:21010,1:2769}
    rows = [normalize(interpret(rule,fixed,atoms,(4,5,19)),lookup) for rule in data['rules']]
    cnf = f'p cnf {len(atoms)} {len(rows)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in rows)
    assert cnf == data['cnf']
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        path = scratch/'given.lrat'
        path.write_text(data['lrat'])
        assert check_resolution(rows,path)==75270
        if args.rebuild:
            root = folder.parents[1]
            ver = (root/'.oma/formal-conjectures/lean-toolchain').read_text().strip()
            solver = root/'.oma/elan/toolchains'/ver.replace('/', '--').replace(':','---')/'bin/cadical'
            assert regenerate(solver,cnf,len(rows),scratch)==data['lrat']
            print('The pinned solver reproduced all 75,270 deductions byte for byte.')
    print('Verified 23,779 geometric clauses on all thirteen free old points.')
    sample(folder,fixed,before,atoms,lookup)


if __name__ == '__main__':
    main()
