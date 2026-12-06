"""Replay a forcing certificate whose every geometric rule omits the moving label."""

from argparse import ArgumentParser
from pathlib import Path

from check_one_crossing_thirteen import check_capsule, positive_control


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild',action='store_true',help='regenerate all retained deductions')
    args=parser.parse_args()
    folder=Path(__file__).resolve().parent
    rules,rows=check_capsule(folder,'stationary_one_crossing.json',{0:14962,1:2564,3:247},66092,
                             forbidden=(19,),rebuild=args.rebuild)
    positive_control(folder,rules,rows)


if __name__=='__main__':
    main()
