"""Reconstruct the signed inputs and replay the one-crossing 33-point proof."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json

from check_aligned_wall import check_resolution
from check_controls import determinant
from check_opposite_pair_lines import radial_order
from check_wedge_insertion import points
from check_wedge_two_insertions import insertion_atoms, interpret, regenerate
from check_zero_crossing_thirteen import BASE, SIZE, CONSTANT, normalize


def ordinary_order(atoms):
    """All old points are below the chord and sorted about the first anchor."""
    lookup = {v:v for v in atoms.values()}
    for z in range(BASE,SIZE):
        lookup[atoms[0,1,z]] = -CONSTANT
        for j in range(z+1,SIZE):
            lookup[atoms[0,z,j]] = CONSTANT
    return lookup


def affine_row(rule, fixed, atoms):
    """The four alternating signed triangle areas of a quartet sum to zero."""
    _,a,b,c,d,h = rule
    assert 0<=a<b<c<d<SIZE and d>=BASE and h in (0,1)
    triples = ((a,b,c),(a,b,d),(a,c,d),(b,c,d))
    row = []
    for t,positive in zip(triples,(bool(h),not h,bool(h),not h),strict=True):
        assert t!=(4,5,19)
        if t in atoms:
            row.append((-1 if positive else 1)*atoms[t])
        else:
            value = determinant(*(fixed[i] for i in t))
            assert value and (value>0)==positive
    return row


def crossing_constraints(atoms):
    """An indicator for each pair, followed by a sequential at-most-one test."""
    first = len(atoms)+1
    pairs = [(atoms[0,r,z],atoms[1,r,z]) for z in range(BASE,SIZE) for r in range(2,19)]
    flags = len(pairs)
    rows = []
    for i,(a,b) in enumerate(pairs):
        d = first+i
        rows.extend(([-a,b,d],[a,-b,d],[-a,-b,-d],[a,b,-d]))
    for i in range(flags):
        d,p = first+i, first+flags+i
        if i < flags-1:
            rows.append([-d,p])
        if 0 < i < flags-1:
            rows.append([1-p,p])
        if i>0:
            rows.append([1-p,-d])
    return first+2*flags-2,rows


def dimacs(variables, rows):
    return f'p cnf {variables} {len(rows)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in rows)


def check_capsule(folder, name, counts, deductions, *, counter=crossing_constraints,
                  forbidden=(), rebuild=False):
    data=json.loads((folder/name).read_bytes())
    seed,_=points(folder)
    fixed=seed[:19]+[seed[-1]]
    assert fixed==data['points'] and len(fixed)==BASE
    atoms=insertion_atoms(BASE,SIZE)
    lookup=ordinary_order(atoms)
    assert Counter(rule[0] for rule in data['rules'])==counts and len(atoms)==4316
    first_affine=len(data['rules'])-counts[3]
    geometry=[]
    for i,rule in enumerate(data['rules']):
        assert (rule[0]==3)==(i>=first_affine)
        if forbidden:
            vertices=rule[1:] if rule[0]==1 else rule[1:-1]
            assert not set(forbidden).intersection(vertices)
        original=(affine_row(rule,fixed,atoms) if rule[0]==3
                  else interpret(rule,fixed,atoms,(4,5,19)))
        geometry.append(normalize(original,lookup))
    assert dimacs(len(atoms),geometry)==data['geometryCnf']
    total,extra=counter(atoms)
    rows=geometry+extra
    cnf=dimacs(total,rows)
    assert cnf==data['cnf']
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        proof=scratch/'given.lrat'
        proof.write_text(data['lrat'])
        assert check_resolution(rows,proof)==deductions
        if rebuild:
            root=folder.parents[1]
            ver=(root/'.oma/formal-conjectures/lean-toolchain').read_text().strip()
            solver=root/'.oma/elan/toolchains'/ver.replace('/', '--').replace(':','---')/'bin/cadical'
            assert regenerate(solver,cnf,len(rows),scratch)==data['lrat']
            print(f'The pinned solver regenerates all {deductions:,} deductions byte for byte.')
    print(f'Verified {len(geometry):,} geometric clauses and {len(extra):,} crossing constraints.')
    return data['rules'],geometry


def positive_control(folder, rules, rows):
    """Read an actual surviving seven directly from a violated cyclic source."""
    fixture=json.loads((folder/'one_crossing_example.json').read_bytes())
    raw=[fixture['ranked_points'][i] for i in fixture['label_to_rank']]
    old_order=radial_order(raw[0],raw[BASE:])
    before=raw[:BASE]+[raw[BASE+i] for i in old_order]
    after=list(before)
    after[19]=[before[19][0],fixture['new_height']]
    atoms=insertion_atoms(BASE,SIZE)
    truth={a:determinant(*(after[j] for j in t))>0 for t,a in atoms.items()}
    mismatches=[(r,z) for r in range(2,19) for z in range(BASE,SIZE)
                if truth[atoms[0,r,z]]!=truth[atoms[1,r,z]]]
    assert [(r,BASE+old_order[z-BASE]) for r,z in mismatches]==[(2,20)]
    assert all(not truth[atoms[0,1,z]] for z in range(BASE,SIZE))
    assert all(truth[atoms[0,i,j]] for i,j in combinations(range(BASE,SIZE),2))
    hits=0
    for rule,row in zip(rules,rows,strict=True):
        if any(truth[abs(l)]==(l>0) for l in row):
            continue
        assert rule[0]==1 and any(k>=BASE for k in rule[1:])
        assert all(determinant(*(after[k] for k in t))>0 for t in combinations(rule[1:],3))
        assert all(determinant(*(before[k] for k in t))>0 for t in combinations(rule[1:],3))
        hits+=1
    assert hits>0
    print(f'The exact one-crossing wall realizes {hits} listed surviving convex cycles.')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild',action='store_true',help='regenerate the retained proof with the pinned SAT solver')
    args=parser.parse_args()
    folder=Path(__file__).resolve().parent
    rules,rows=check_capsule(folder,'one_crossing_thirteen.json',{0:27221,1:3560,3:208},85253,
                             rebuild=args.rebuild)
    positive_control(folder,rules,rows)


if __name__=='__main__':
    main()
