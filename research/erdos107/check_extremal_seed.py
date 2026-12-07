"""Check the signed split invariant, all 50 coordinate controls, and the movable-point example."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
import json

from check_controls import convex_subsets, determinant
from check_local_swap_windows import admits_cuts


BLOCKS = ((2, 3), (6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16, 17, 18))
MARKED = (0, 1, 4, 5)
EXEMPT = {(11, 20), (14, 20), (16, 20), (16, 23), (15, 27), (15, 30),
          (13, 31), (15, 31), (16, 31), (15, 32), (16, 32)}


def split_order(points, order, levels=None):
    """Test homogeneous cuts in a stated leaf order, to the indicated depth."""
    @cache
    def valid(word, depth):
        if depth == 0 or len(word) < 2:
            return True
        for i in range(1, len(word)):
            left, right = word[:i], word[i:]
            if len({determinant(points[a], points[b], points[c]) > 0
                    for a, b in combinations(left, 2) for c in right}) > 1:
                continue
            if len({determinant(points[a], points[b], points[c]) > 0
                    for a in left for b, c in combinations(right, 2)}) > 1:
                continue
            if valid(left, depth - 1) and valid(right, depth - 1):
                return True
        return False

    return valid(tuple(order), len(order) if levels is None else levels)


def check_seed(points):
    hits = 0
    for a, b in combinations([i for i in range(19) if i not in MARKED], 2):
        chosen = sorted([*MARKED, a, b])
        accepted = admits_cuts([points[i] for i in chosen])
        assert accepted == any(a in group and b in group for group in BLOCKS)
        hits += not accepted
    assert hits == 80
    six = {0, 1, 2, 4, 5, 6}
    free = ((2, 7, 8), (4, 6, 12), (8, 9, 18))
    assert 8 not in six and all(not set(t).issubset(six) for t in free)
    for group in BLOCKS:
        assert split_order(points, sorted([*MARKED, *group]))
    seven = (0, 2, 3, 4, 5, 6, 9)
    assert all(admits_cuts([points[i] for i in six]) for six in combinations(seven, 6))
    assert not any(split_order(points, order, 2) for order in permutations(seven))
    for removed in (0, 4, 5):
        seq = [i for i in range(19) if i != removed]
        if removed == 0:
            seq[3:5] = [5, 4]
        assert split_order(points, seq)

    # Work at twice the scale to represent the midpoint exactly.
    moved = [(2*x, 2*y) for x, y in points]
    moved[0] = tuple(a+b for a, b in zip(points[0], points[1], strict=True))
    differences = [t for t in combinations(range(19), 3)
                   if determinant(*(points[i] for i in t))*determinant(*(moved[i] for i in t)) <= 0]
    assert differences == [(0, 4, 5)]
    assert split_order(moved, (0, 1, 2, 3, 5, 4, *range(6, 19)))
    family = convex_subsets(moved)
    supported = [s for s in family if s.bit_count() == 6 and s & 3 == 3]
    assert supported == [63] and max(s.bit_count() for s in family) == 6
    print('80 forbidden cross-block pairs. The four marked capacities are 6, 7, 8, 10.')
    print('All six-point deletions of the seven-label obstruction split; none of its 5,040 orders passes two levels.')


def label_bits(points):
    rows = [[0]*len(points) for _ in points]
    for a, b, c in combinations(range(len(points)), 3):
        area = determinant(points[a], points[b], points[c])
        assert area
        if area < 0:
            a, b = b, a
        rows[a][b] |= 1 << c
        rows[b][c] |= 1 << a
        rows[c][a] |= 1 << b
    return rows


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def census(points, target):
    size = len(points)
    assert size == 32
    assert max(s.bit_count() for s in convex_subsets(points)) == 6
    bits = label_bits(points)
    eligible, embeddings, frames = 0, 0, []
    for a, c in permutations(range(size), 2):
        for mirror in (False, True):
            def positive(i, j):
                return bits[j][i] if mirror else bits[i][j]

            side = positive(a, c)
            if side.bit_count() < 17:
                continue

            def order(root, mask):
                return sorted(members(mask), key=lambda j: (positive(j, root) & mask).bit_count())

            rays = order(a, side)
            later = {}
            remaining = side
            for i in rays:
                remaining ^= 1 << i
                later[i] = remaining

            # The target sees 2..18 in this order at its first anchor. Fix
            # the next vertex by intersecting every remaining triple comparison.
            def extend(names, available):
                depth = len(names)
                if depth == 19:
                    return 1
                choices = available
                for u, v in combinations(range(1, depth), 2):
                    mask = positive(names[u], names[v])
                    choices &= mask if target[u][v] & (1 << depth) else ~mask
                    if not choices:
                        return 0
                return sum(extend((*names, i), available & later[i]) for i in members(choices)
                           if (available & later[i]).bit_count() >= 18 - depth)

            embeddings += extend((a, c), side)
            if len(rays) != 17:
                continue
            eligible += 1
            far = order(c, side)
            diff = [i for i in range(17) if far[i] != rays[i]]
            if len(diff) != 2 or diff[1] != diff[0]+1:
                continue
            if 2 <= diff[0] <= 13:
                q = [((points[i][0], -points[i][1]) if mirror else tuple(points[i])) for i in (a, c, *rays)]
                failures, tested = failed_choices(q, diff[0])
                assert failures == tested == (450 if diff[0]+1 in (6, 11) else 198)
            old = order(a, positive(c, a))
            cuts = {(i+2, j+20) for i, x in enumerate(rays) for j, y in enumerate(old)
                    if bool(positive(x, y) & (1 << a)) != bool(positive(x, y) & (1 << c))}
            frames.append((diff[0]+1, len(cuts), len(cuts-EXEMPT),
                           len({y for _, y in cuts}), len({x for x, _ in cuts})))
    return eligible, embeddings, frames


def failed_choices(points, slot):
    @cache
    def passes(labels):
        return admits_cuts(points[:2] + [points[i] for i in labels])

    tested = failures = 0
    twins = (slot+2, slot+3)
    for left in combinations(range(2, twins[0]), 2):
        for right in combinations(range(twins[1]+1, 19), 2):
            six = (*left, *twins, *right)
            failures += not all(passes(six[k:k+4]) for k in range(3))
            tested += 1
    return failures, tested


def check_wall(data, base):
    points = list(map(tuple, data['stationary']))
    source = [base[i] for i in data['source_labels']]
    # This selected frame is reflected before the orientation-preserving
    # shear putting its chord on the horizontal axis.
    reflected = [(x, -y) for x, y in source]
    x, y = reflected[0]
    dx, dy = reflected[1][0]-x, reflected[1][1]-y
    common = gcd(abs(dx), abs(dy))
    assert dx > 0
    assert points == [(-2*(u-x), 2*((u-x)*dy-(v-y)*dx)//common) for u, v in reflected]
    assert failed_choices(points, 12) == (198, 198)
    before, after = (points + [tuple(data[name])] for name in ('before', 'after'))
    assert before[-1] == (-31, -1) and after[-1] == (-31, 1)
    assert all(a[0] == b[0] for a, b in zip(before, after, strict=True))
    assert len({p[0] for p in before}) == 33
    flips = set()
    for t in combinations(range(33), 3):
        old, new = (determinant(*(p[i] for i in t)) for p in (before, after))
        assert old and new
        if old*new < 0:
            flips.add(t)
    assert flips == {(0, 1, 32)}
    first, second = ({m for m in convex_subsets(p) if m.bit_count() == 7} for p in (before, after))
    assert all(m >> 32 for m in first | second)
    assert (len(first), len(second), len(first-second), len(second-first), len(first & second)) == (390, 524, 60, 194, 330)
    for name, family in [('lost', first-second), ('gained', second-first), ('moving_survivor', first & second)]:
        assert sum(1 << i for i in data[name]) in family
    print('Slot 13: all 198 choices fail. The legal wall loses 60, gains 194 and retains 330 sevens using the mover.')


def main():
    directory = Path(__file__).resolve().parent
    seed = json.loads((directory / 'zero_crossing_thirteen.json').read_text())['points'][:19]
    check_seed(seed)
    drawings = json.loads((directory / 'split_extremal_controls.json').read_text())['drawings']
    target = label_bits(seed)
    assert all(target[0][i] & (1 << j) for i, j in combinations(range(2, 19), 2))
    all_frames = []
    total = copies = 0
    for name, points in drawings.items():
        count, matches, frames = census(points, target)
        total += count
        copies += matches
        all_frames.extend(frames)
    assert len(drawings) == 50 and total == 4694 and copies == 0
    assert Counter(row[0] for row in all_frames) == {1:5, 16:5, 4:1, 6:1, 11:1, 13:1}
    interior = sorted(row for row in all_frames if 3 <= row[0] <= 14)
    assert interior == [(4,36,35,5,17), (6,36,32,8,17), (11,36,35,8,17), (13,36,31,5,17)]
    assert all(58 <= count <= 62 and old == 13 and side == 17 for slot, _, count, old, side in all_frames if slot in (1,16))
    print(f'{len(drawings)} named avoiding controls, {total:,} oriented 17/13 frames, 14 single swaps, zero fixed-seed copies.')
    print('The same seed has zero embeddings when the number of opposite points is left free.')
    check_wall(json.loads((directory / 'distinct_seed_replacement.json').read_text()), drawings['induced-32-6'])


if __name__ == '__main__':
    main()
