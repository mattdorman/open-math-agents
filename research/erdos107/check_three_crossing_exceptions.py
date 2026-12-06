"""Realize three counted crossings and four exempt crossings in two legal 33-point walls."""

from itertools import combinations
import json
from pathlib import Path

import check_controls
from check_controls import convex_subsets, determinant
from check_opposite_pair_lines import radial_order
from check_sixteen_one_crossing_walls import common_wall
from check_stationary_crossing_exceptions import unused_pairs
from check_total_crossings import audit_flip, window_failure_count
from check_wedge_two_insertions import insertion_atoms
from check_zero_crossing_segments import meets


COUNTED = {(4, 26), (15, 28), (15, 29)}
CYCLE = (28, 1, 15, 16, 20, 26, 27)


def boundary_wall(folder, last_flank=16):
    """Return the stationary points in anchor-0 rank order and the two mover positions.

    The geometry certificate puts the mover at label 19 and the old ranks
    at 20 through 32. The returned stationary list omits that mover.
    """
    assert last_flank in (15, 16)
    common, alternatives, before, after = common_wall(Path(folder) / 'single_crossing_examples.json')
    observer = dict(zip((i for i in range(2, 19) if i != 5), alternatives, strict=True))
    old = list(common[19:25])
    for j, r in enumerate((4, 15, 15, 15, 15, 15, last_flank)):
        x, y = observer[r]
        old.append((x+j, y+j*j))
    indices = radial_order(common[0], old)
    return common[:19]+[old[i] for i in indices], before, after


def verify_boundary(folder, exemptions):
    """Check both walls against the actual exemption mask and return their total hit sets."""
    folder = Path(folder)
    reference = json.loads((folder / 'stationary_two_crossings.json').read_bytes())['points'][:19]
    flanks = range(2, 19)
    walls = []
    all_hits = []
    for last, lost, survivors in ((15, 90, 7191), (16, 60, 6926)):
        p, before, after = boundary_wall(folder, last)
        walls.append((p, before, after))
        assert all(determinant(*(p[i] for i in t)) * determinant(*(reference[i] for i in t)) > 0
                   for t in combinations(range(19), 3))
        assert radial_order(p[0], p[19:]) == list(range(13))
        hits = {(r, j+20) for r in flanks for j, z in enumerate(p[19:]) if meets(*p[:2], p[r], z)}
        assert hits == {(4, 26), *((15, j) for j in range(27, 32)), (last, 32)}
        assert hits - exemptions == COUNTED and len(hits & exemptions) == 4
        assert window_failure_count(p[:19], flanks, 2) == (78, 78)
        result = audit_flip(p, before, after, flanks, range(19, 32))
        assert (result['crossings'], result['lost'], result['gained'], result['stationary']) == (7, lost, 0, survivors)
        assert result['old_sevens'] == result['new_sevens'] == result['one_old'] == 0
        # No stationary repair contains both ends of the counted crossing at flank 4.
        required = (1 << 4) | (1 << 25)
        sevens = [m for m in convex_subsets(p) if m.bit_count() == 7]
        assert len(sevens) == survivors and all(m & required != required for m in sevens)
        for mover in (before, after):
            positions = p[:19] + [mover] + p[19:]
            assert all(determinant(*(positions[i] for i in t)) > 0 for t in combinations(CYCLE, 3))
        all_hits.append(hits)
    assert len(set(walls[0][0]) & set(walls[1][0])) == 31 and walls[0][1:] == walls[1][1:]
    return all_hits


def main():
    folder = Path(check_controls.__file__).resolve().parent
    proof = json.loads((folder / 'stationary_two_crossings.json').read_bytes())
    omitted = unused_pairs(proof['geometryCnf'], insertion_atoms(20, 33))
    assert len(omitted) == 11
    verify_boundary(folder, omitted)
    print('Two legal walls have seven crossings, with three counted and four exempt. All 78 windows fail.')
    print('They share 31 stationary vertices and the moving point. They lose 90 and 60 heptagons, create zero,')
    print('and retain 7,191 and 6,926 stationary heptagons. Both contain cycle 28,1,15,16,20,26,27.')


if __name__ == '__main__':
    main()
