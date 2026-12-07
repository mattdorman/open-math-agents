"""Rebuild the signed source and proof for eight inequivalent stationary seed types."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import json

from check_one_crossing_thirteen import check_capsule
from check_stationary_three_ranked import crossing_constraints
from check_seed_family_controls import run as check_corners


def fixed_triangles(rule):
    kind = rule[0]
    if kind == 0:
        _, o, a, b, c, d, _ = rule
        triples = [(o, a, b), (o, c, d), (o, a, c), (o, b, d), (o, a, d), (o, b, c)]
    elif kind == 1:
        triples = combinations(rule[1:], 3)
    else:
        assert kind == 3
        triples = combinations(rule[1:5], 3)
    return {tuple(sorted(t)) for t in triples if max(t) < 20}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate all retained deductions')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    name = 'seed_family_ranked.json'
    rules, _ = check_capsule(folder, name, {0: 19351, 1: 3284, 3: 605}, 80497,
                             counter=crossing_constraints, forbidden=(19,), rebuild=args.rebuild)
    queried = {t for r in rules for t in fixed_triangles(r)}
    free = {(2, 7, 8), (4, 6, 12), (8, 9, 18)}
    assert len(queried) == 931 and queried.isdisjoint(free)
    check_corners(folder / name)


if __name__ == '__main__':
    main()
