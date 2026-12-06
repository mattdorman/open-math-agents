"""Check a 33-point exclusion when every crossing is incident to the same old point."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import json

from check_controls import determinant
from check_one_crossing_thirteen import check_capsule, positive_control
from check_total_crossings import audit_flip
from check_wedge_insertion import points
from check_zero_crossing_segments import meets


def observer_constraints(atoms):
    """An old-point flag must be set when any of its 17 comparisons differs."""
    start=len(atoms)+1
    rows=[]
    for z in range(20,33):
        flag=start+z-20
        for r in range(2,19):
            a,b=atoms[0,r,z],atoms[1,r,z]
            rows.extend(([-a,b,flag],[a,-b,flag]))
    rows.extend([-i,-j] for i,j in combinations(range(start,start+13),2))
    assert len(rows)==442+78
    return start+12,rows


def full_column(folder):
    """Check every open segment in the 17-crossing positive example."""
    reference,before=points(folder)
    data=json.loads((folder/'wedge_ten_observers.json').read_bytes())
    seed,after=reference[:19],reference[-1]
    special=[-35427271139737016*10**44,6*10**44]
    old=[*data['old'][:6],*data['old'][7:],special]
    fixed=[*seed,*old]
    assert all(determinant(*t) for t in combinations(fixed,3))
    crossed={(r,i) for r in range(2,19) for i,z in enumerate(old)
             if meets(seed[0],seed[1],seed[r],z)}
    assert crossed=={(r,12) for r in range(2,19)}
    flip=audit_flip(fixed,before,after,range(2,19),range(19,32))
    assert flip['crossings']==17 and flip['after']>0
    print('One old point crosses all seventeen flanks in a legal 33-point wall.')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild',action='store_true',help='regenerate the retained deductions')
    args=parser.parse_args()
    folder=Path(__file__).resolve().parent
    rules,rows=check_capsule(folder,'single_observer_thirteen.json',{0:17582,1:3204,3:466},85658,
                             counter=observer_constraints,rebuild=args.rebuild)
    positive_control(folder,rules,rows)
    full_column(folder)


if __name__=='__main__':
    main()
