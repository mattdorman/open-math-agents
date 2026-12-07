"""Reconstruct the stationary proof in which nine former seed signs are ordinary variables."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import reduce
from math import gcd
import json

from check_controls import convex_subsets, determinant
from packed_rup_replay import check_packed_proof, regenerate
from check_one_crossing_thirteen import dimacs
from check_stationary_three_ranked import EXEMPT, crossing_constraints
from check_wedge_two_insertions import insertion_atoms


FREE = ((2,3,8),(2,7,8),(2,11,12),(2,17,18),(4,6,12),(6,7,8),(8,9,18),(9,10,11),(10,11,12))
OPPOSITE = ((1,116),(3,96),(4,65),(5,78),(11,122),(10,107),(7,64),
            (9,82),(12,79),(13,81),(6,-23),(8,-101),(2,-56))


def columns():
    atoms = insertion_atoms(20, 33)
    for j, t in enumerate(FREE):
        slot = atoms.pop((0, 19, 20+j))
        assert slot == 19+190*j and t not in atoms
        atoms[t] = slot
    assert len(atoms) == 4316 and len(set(atoms.values())) == 4316
    return atoms


def requests(rule):
    if rule[0] == 0:
        _, o, a, b, c, d, h = rule
        assert len({o,a,b,c,d}) == 5 and 0 <= h < 64
        signs = [bool(h & (1<<i)) for i in range(6)]
        left, mid, right = (signs[i] == signs[i+1] for i in (0,2,4))
        assert left != mid and left == right
        triples = ((o,a,b),(o,c,d),(o,a,c),(o,b,d),(o,a,d),(o,b,c))
        return zip(triples, signs, strict=True)
    if rule[0] == 1:
        vertices = rule[1:]
        assert len(vertices) == len(set(vertices)) == 7 and max(vertices) >= 20
        return ((t, True) for t in combinations(vertices,3))
    assert rule[0] == 3
    _, a, b, c, d, h = rule
    assert 0 <= a < b < c < d < 33 and h in (0,1)
    return zip(combinations((a,b,c,d),3), (h,not h,h,not h), strict=True)


def physical_row(rule, fixed, atoms):
    row = []
    for (a,b,c), positive in requests(rule):
        assert max(a,b,c) < 33 and min(a,b,c) >= 0 and 19 not in (a,b,c)
        i,j,k = sorted((a,b,c))
        expected = bool(positive) ^ bool(((a>b)+(b>c)+(a>c)) % 2)
        if k < 20 and (i,j,k) not in FREE:
            det = determinant(fixed[i], fixed[j], fixed[k])
            assert det and (det > 0) == expected
        elif (i,j) == (0,1) or i == 0 and j >= 20:
            assert (j >= 20) == expected
        else:
            v = atoms[i,j,k]
            lit = -v if expected else v
            assert -lit not in row
            if lit not in row:
                row.append(lit)
    return row


def check_examples(folder, data, atoms, geometry):
    """Check the actual source and every counter flag on all the integer boundary drawings."""
    deltas = json.loads((folder/'guarded_seed_realizations.json').read_bytes())
    base = data['points'][:19]
    scale = reduce(gcd,(abs(v) for p in base for v in p))
    base = [(x//scale,y//scale) for x,y in base]
    old = [(3*10**15*k+d,10**15*k) for k,d in OPPOSITE]
    common_cycle = (3,6,7,23,29,31,19)
    drawings = deltas['realizations']
    assert len(drawings) == len({row['word'] for row in drawings}) == 200
    all_drawings = (1<<len(drawings))-1
    truth = [0]*5198
    for idx, row in enumerate(drawings):
        seed = list(base)
        for i,x,y in row['delta']:
            seed[i] = (base[i][0]+x,base[i][1]+y)
        station = seed+old
        assert all(determinant(*(station[j] for j in t)) for t in combinations(range(32),3))
        assert all(determinant(*(station[j] for j in t)) > 0 for t in combinations(common_cycle,3))
        # Slot 19 is absent from the proof. Its arbitrary coordinates serve only to index the table.
        p = [*seed,(0,0),*old]
        v = {i:determinant(*(p[z] for z in t))>0 for t,i in atoms.items()}
        hits = {(r,z) for z in range(20,33) for r in range(2,19)
                if v[atoms[0,r,z]] != v[atoms[1,r,z]]}
        assert hits == {(2,30),(2,31),(2,32)} and hits.isdisjoint(EXEMPT)
        count = 0
        for i,(r,z) in enumerate((r,z) for z in range(20,33) for r in range(2,19)):
            paid = (r,z) in hits and (r,z) not in EXEMPT
            v[4317+i] = paid
            count += paid
            if i < 220:
                for level in range(1,4):
                    v[4538+220*(level-1)+i] = count >= level
        assert len(v) == 5197 and count == 3
        for key,positive in v.items():
            if positive:
                truth[key] |= 1<<idx
    def satisfied(lits):
        bits = 0
        for lit in lits:
            bits |= truth[lit] if lit>0 else all_drawings^truth[-lit]
        return bits
    won = 0
    for rule, lits in zip(data['rules'],geometry,strict=True):
        missed = all_drawings^satisfied(lits)
        if missed:
            assert rule[0] == 1
            won |= missed
    assert won == all_drawings
    _, suffix = crossing_constraints(insertion_atoms(20,33))
    assert all(satisfied(row) == all_drawings for row in suffix)


def check_pure_repair(data):
    """The first broader avoiding table already has a seven among the stationary seed."""
    p = data['points'][:19]
    scale = reduce(gcd, (abs(v) for pt in p for v in pt))
    ref = [(x//scale,y//scale) for x,y in p]
    changed = list(ref)
    x,y = changed[5]
    changed[5] = (x,y-1)
    x,y = changed[12]
    changed[12] = (x-19584,y-6528)
    turns = {t:determinant(*(changed[i] for i in t)) for t in combinations(range(19),3)}
    assert all(turns.values())
    reversed_turns = {t for t,v in turns.items() if v * determinant(*(ref[i] for i in t)) < 0}
    assert reversed_turns == {(2,3,5),(2,11,12)}
    assert sum(m.bit_count() == 7 for m in convex_subsets(changed)) == 180


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate all retained deductions')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    data = json.loads((folder/'guarded_seed_ranked.json').read_bytes())
    stats = data['replay']
    atoms = columns()
    assert [list(t) for t in FREE] == data['freeTriangles']
    original = json.loads((folder/'stationary_three_ranked.json').read_bytes())
    assert data['points'] == original['points']
    assert Counter(r[0] for r in data['rules']) == {int(k):n for k,n in stats['counts'].items()}
    geometry = [physical_row(r,data['points'],atoms) for r in data['rules']]
    assert dimacs(len(atoms),geometry) == data['geometryCnf']
    n, suffix = crossing_constraints(atoms)
    rows = geometry+suffix
    assert n == 5197 and len(suffix) == 2386 and dimacs(n,rows) == data['cnf']
    check_pure_repair(data)
    check_examples(folder,data,atoms,geometry)
    packed = folder/'guarded_seed_ranked.rup'
    checked = check_packed_proof(rows,packed)
    assert checked == stats['deductions']
    print(f'Checked {len(geometry):,} guarded geometry rows, {len(suffix):,} counter rows and {checked:,} deductions.')
    print('All 200 integer seed profiles share valid opposite points and realize a mixed heptagon from the proof.')
    if args.rebuild:
        regenerate(folder,data['cnf'],len(rows),packed,stats['traceSha256'])


if __name__ == '__main__':
    main()
