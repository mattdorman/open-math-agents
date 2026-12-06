"""Regenerate the stationary proof for three crossings outside the eleven ranked exemptions."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path

from check_controls import determinant
from check_one_crossing_thirteen import check_capsule
from check_stationary_crossing_exceptions import unused_pairs
from check_three_crossing_exceptions import boundary_wall, verify_boundary
from check_wedge_two_insertions import insertion_atoms


EXEMPT = {(11, 20), (14, 20), (16, 20), (16, 23), (15, 27), (15, 30),
          (13, 31), (15, 31), (16, 31), (15, 32), (16, 32)}


def crossing_constraints(atoms):
    """An exempt segment contributes zero. All other flags equal their anchor disagreement."""
    pairs = [(r, z) for z in range(20, 33) for r in range(2, 19)]
    first = len(atoms) + 1
    n = len(pairs)
    flags = [first + i for i in range(n)]
    one = first + n
    two = one + n - 1
    three = two + n - 1
    rows = []
    for (r, z), d in zip(pairs, flags, strict=True):
        if (r, z) in EXEMPT:
            rows.append([-d])
        else:
            a, b = atoms[0, r, z], atoms[1, r, z]
            rows.extend(([-a, b, d], [a, -b, d], [-a, -b, -d], [a, b, -d]))
    assert len(rows) == 851
    for i, d in enumerate(flags):
        p, q, t = one + i, two + i, three + i
        if i < n - 1:
            rows.append([-d, p])
        if 0 < i < n - 1:
            rows.extend(([-(p - 1), p], [-(q - 1), q], [-(p - 1), -d, q],
                         [-(t - 1), t], [-(q - 1), -d, t]))
        if i > 0:
            rows.append([-(t - 1), -d])
    assert len(rows) == 2386
    return three + n - 2, rows


def check_counter_assignment(atoms, assignment, hits):
    """Evaluate every auxiliary row on the actual segments of a control."""
    n = 221
    first = len(atoms) + 1
    running = 0
    for i, (r, z) in enumerate((r, z) for z in range(20, 33) for r in range(2, 19)):
        counted = (r, z) in hits and (r, z) not in EXEMPT
        assignment[first + i] = counted
        running += counted
        if i < n - 1:
            for level in range(1, 4):
                assignment[first + n + (level - 1) * (n - 1) + i] = running >= level
    variables, rows = crossing_constraints(atoms)
    assert running == 3 and len(assignment) == variables
    assert all(any(assignment[abs(lit)] == (lit > 0) for lit in row) for row in rows)


def check_witnesses(folder, rules, geometry):
    """Read a heptagon directly from the refutation source in each three-crossing control."""
    atoms = insertion_atoms(20, 33)
    prior = json.loads((folder / 'stationary_two_crossings.json').read_bytes())
    assert unused_pairs(prior['geometryCnf'], atoms) == EXEMPT
    hits = verify_boundary(folder, EXEMPT)
    for last, actual_hits in zip((15, 16), hits, strict=True):
        stationary, before, after = boundary_wall(folder, last)
        points = stationary[:19] + [after] + stationary[19:]
        assignment = {v: determinant(*(points[i] for i in tri)) > 0 for tri, v in atoms.items()}
        mismatches = {(r, z) for r in range(2, 19) for z in range(20, 33)
                      if assignment[atoms[0, r, z]] != assignment[atoms[1, r, z]]}
        assert mismatches == actual_hits and len(mismatches - EXEMPT) == 3
        check_counter_assignment(atoms, assignment, actual_hits)
        violated = [r for r, row in zip(rules, geometry, strict=True)
                    if all(assignment[abs(lit)] != (lit > 0) for lit in row)]
        assert violated and all(r[0] == 1 for r in violated)
        seven = violated[0][1:]
        assert 19 not in seven and any(i >= 20 for i in seven)
        for mover in (before, after):
            points[19] = mover
            assert all(determinant(*(points[i] for i in tri)) > 0 for tri in combinations(seven, 3))
    print('Both seven-crossing controls attain the counted bound of three and realize a listed stationary cycle.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate the pinned LRAT proof')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    rules, rows = check_capsule(folder, 'stationary_three_ranked.json', {0: 21410, 1: 3422, 3: 557}, 84161,
                                counter=crossing_constraints, forbidden=(19,), rebuild=args.rebuild)
    check_witnesses(folder, rules, rows)


if __name__ == '__main__':
    main()
