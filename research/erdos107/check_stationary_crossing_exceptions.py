"""Check the unused anchor comparisons and a five-crossing wall covered by their omission."""

from itertools import combinations
import json
from pathlib import Path

from check_controls import determinant
from check_opposite_pair_lines import radial_order
from check_sixteen_one_crossing_walls import common_wall
from check_total_crossings import audit_flip, window_failure_count
from check_wedge_two_insertions import insertion_atoms
from check_zero_crossing_segments import meets


def unused_pairs(formula, atoms):
    used = {abs(int(lit)) for row in formula.splitlines()[1:] for lit in row.split()[:-1]}
    return {(r, z) for r in range(2, 19) for z in range(20, 33)
            if atoms[0, r, z] not in used or atoms[1, r, z] not in used}


def main():
    folder = Path(__file__).resolve().parent
    proof = json.loads((folder / 'stationary_two_crossings.json').read_bytes())
    atoms = insertion_atoms(20, 33)
    omitted = unused_pairs(proof['geometryCnf'], atoms)
    assert omitted == {(11, 20), (14, 20), (16, 20), (16, 23), (15, 27), (15, 30),
                       (13, 31), (15, 31), (16, 31), (15, 32), (16, 32)}
    seed, alternatives, before, after = common_wall(folder / 'single_crossing_examples.json')
    flanks = range(2, 19)
    observer = dict(zip((r for r in flanks if r != 5), alternatives, strict=True))
    old = seed[19:27]
    for j, r in enumerate((2, 4, 15, 15, 16)):
        x, y = observer[r]
        old.append((x + j * j, y + j))
    old = [old[k] for k in radial_order(seed[0], old)]
    stationary = seed[:19] + old
    for mover in (before, after):
        assert all(determinant(*t) for t in combinations(stationary + [mover], 3))
    assert all((determinant(*(seed[i] for i in t)) > 0) ==
               (determinant(*(proof['points'][i] for i in t)) > 0)
               for t in combinations(range(19), 3))
    hits = {(r, z) for r in flanks for z in range(20, 33)
            if meets(seed[0], seed[1], seed[r], old[z - 20])}
    assert hits == {(2, 28), (4, 29), (15, 30), (15, 31), (16, 32)}
    assert hits - omitted == {(2, 28), (4, 29)}
    assert window_failure_count(seed[:19], flanks, 2) == (78, 78)
    counts = audit_flip(stationary, before, after, flanks, range(19, 32))
    assert (counts['crossings'], counts['lost'], counts['gained'], counts['stationary']) == (5, 36, 0, 30655)
    assert counts['one_old'] == counts['old_sevens'] == counts['new_sevens'] == 0
    seven = [4, 7, 8, 23, 24, 25, 26]
    assert [1] + seven in proof['rules']
    for mover in (before, after):
        points = seed[:19] + [mover] + old
        assert all(determinant(*(points[i] for i in t)) > 0 for t in combinations(seven, 3))
    print('Eleven angularly ranked segments each have an unused comparison in the geometric prefix.')
    print('The five-crossing wall has two crossings outside this set and a stationary seven at 4,7,8,23,24,25,26.')


if __name__ == '__main__':
    main()
