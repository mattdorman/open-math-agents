"""Rebuild the stationary heptagon certificate and test all sixteen two-crossing placements."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from check_controls import determinant
from check_one_crossing_thirteen import check_capsule
from check_opposite_pair_lines import radial_order
from check_sixteen_one_crossing_walls import common_wall
from check_wedge_two_insertions import insertion_atoms


def crossing_constraints(atoms):
    """Record each mismatch and forbid a third by two monotone prefix flags."""
    pairs = [(atoms[0, r, z], atoms[1, r, z]) for z in range(20, 33) for r in range(2, 19)]
    n = len(pairs)
    first = len(atoms) + 1
    first_seen = first + n
    second_seen = first_seen + n - 1
    rows = []
    for i, (a, b) in enumerate(pairs):
        d = first + i
        rows.extend(([-a, b, d], [a, -b, d], [-a, -b, -d], [a, b, -d]))
    for i in range(n):
        d, p, q = first + i, first_seen + i, second_seen + i
        if i < n - 1:
            rows.append([-d, p])
        if 0 < i < n - 1:
            rows.extend(([-(p - 1), p], [-(q - 1), q], [-(p - 1), -d, q]))
        if i > 0:
            rows.append([-(q - 1), -d])
    return second_seen + n - 2, rows


def check_examples(folder, rules, geometry):
    """Extract a listed stationary seven in every realizable residual flank case."""
    seed, alternatives, before, after = common_wall(folder / 'single_crossing_examples.json')
    flanks = [r for r in range(2, 19) if r != 5]
    observer = dict(zip(flanks, alternatives, strict=True))
    atoms = insertion_atoms(20, 33)
    cycles = [(rule[1:], row) for rule, row in zip(rules, geometry, strict=True) if rule[0] == 1]
    for r in flanks:
        x, y = observer[r]
        old = seed[19:30] + [observer[4], (x + 1, y + 1)]
        order = radial_order(seed[0], old)
        sorted_old = [old[i] for i in order]
        points = seed[:19] + [after] + sorted_old
        truth = {v: determinant(*(points[j] for j in t)) > 0 for t, v in atoms.items()}
        crossings = {(k, order[z - 20]) for k in range(2, 19) for z in range(20, 33)
                     if truth[atoms[0, k, z]] != truth[atoms[1, k, z]]}
        assert crossings == {(4, 11), (r, 12)}
        seven = next(cycle for cycle, row in cycles
                     if all(truth[abs(lit)] != (lit > 0) for lit in row))
        assert 19 not in seven and any(i >= 20 for i in seven)
        for mover in (before, after):
            points[19] = mover
            assert all(determinant(*(points[i] for i in triple)) > 0
                       for triple in combinations(seven, 3))
    print('A certified cyclic source supplies a stationary seven in every one of the 16 two-crossing placements.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate the pinned LRAT proof')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    rules, rows = check_capsule(folder, 'stationary_two_crossings.json', {0: 13685, 1: 2455, 3: 361}, 67522,
                                counter=crossing_constraints, forbidden=(19,), rebuild=args.rebuild)
    check_examples(folder, rules, rows)


if __name__ == '__main__':
    main()
