"""Replay the fourteen-label threshold, the 33-point survivor, and the losing control."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import re

from check_angular_exceptions import adjacent_swap, angular_word, sixteen_points
from check_controls import convex_subsets, determinant, subset_mask
from check_local_swap_windows import admits_cuts
from check_short_swap_obstruction import chain_audit


def source_clause(kind, indices):
    def atom(i, j, k):
        assert 0 <= i < j < k < 14
        return 1 + 196 * i + 14 * j + k

    length = {"cup": 4, "cap": 7, "chord": 6, "pack": 9}[kind]
    assert len(indices) == length + (kind == "chord")
    if kind == "pack":
        assert indices[2] <= indices[3] and indices[5] <= indices[6]
        return [-atom(*indices[i:i + 3]) for i in (0, 3, 6)]
    path = indices[:length]
    assert all(x < y for x, y in zip(path, path[1:]))
    turns = [atom(*path[i:i + 3]) for i in range(length - 2)]
    if kind == "cup":
        return [-x for x in turns]
    if kind == "chord":
        turns.append(-atom(path[0], indices[-1], path[-1]))
    return turns


def check_certificate(directory):
    text = (directory / "ThreePositiveIntervals.lean").read_text()
    core = text.split("private def core : List Row := [", 1)[1].split("]", 1)[0]
    rows = {}
    for index, (kind, entries) in enumerate(re.findall(r"\.(cup|cap|chord|pack) ([0-9 ]+)", core), 1):
        rows[index] = source_clause(kind, tuple(map(int, entries.split())))
    sources = len(rows)
    trace = text.split('private def trace : String :=\n"', 1)[1].split('"', 1)[0]
    learned = 0
    for line in trace.splitlines():
        step, *fields = map(int, line.split())
        split = fields.index(0)
        clause, hints = fields[:split], fields[split + 1:-1]
        assert fields[-1] == 0 and step not in rows
        values = {-x for x in clause}
        contradiction = any(-x in values for x in values)
        for hint in hints:
            if contradiction:
                break
            assert 0 < hint < step
            reason = rows[hint]
            assert not any(x in values for x in reason)
            undecided = {x for x in reason if -x not in values}
            assert len(undecided) <= 1
            if undecided:
                values.update(undecided)
            else:
                contradiction = True
        assert contradiction
        rows[step] = clause
        learned += 1
    assert not rows[step] and sources == 158
    print(f"Checked {sources} ordered source tuples and {learned} unit-propagation deductions.")


def check_thirteen():
    p = sixteen_points(False, False)
    chosen = (0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)
    points = [p[i] for i in chosen]
    assert all(determinant(*tri) for tri in combinations(points, 3))
    assert all(any(determinant(*triple) < 0 for triple in combinations(quad, 3))
               for quad in combinations(points, 4))
    assert max(mask.bit_count() for mask in convex_subsets(points)) == 6
    # A last positive triple starting at i can follow any earlier interval ending at or before i.
    best = [0] * len(points)
    for k in range(1, len(points)):
        best[k] = max([best[k-1]] + [1 + best[i] for i, j in combinations(range(k), 2)
                                      if determinant(points[i], points[j], points[k]) > 0])
    assert best[-1] == 2
    print("Thirteen ordered points: no four-cup, no heptagon, and at most two separated positive triples.")


def crossing_data(points, a, c, upper, old):
    def hit(i, j):
        return determinant(points[a], points[i], points[j]) < 0 < determinant(points[c], points[i], points[j])

    return {i: {j for j in old if hit(i, j)} for i in upper}


def check_positive(directory):
    data = json.loads((directory / "failed_window_coverage.json").read_text())
    fixed = [tuple(p) for p in data["stationary"]]
    upper, old = range(2, 19), range(19, 32)
    assert len(fixed) == 32
    assert angular_word(fixed, 0, 1, upper) == adjacent_swap(17, 2)
    assert angular_word(fixed, 0, 1, old) == list(range(13))
    assert all(determinant(*fixed[:2], fixed[i]) > 0 for i in upper)
    assert all(determinant(*fixed[:2], fixed[i]) < 0 for i in old)

    @cache
    def window(labels):
        return admits_cuts(fixed[:2] + [fixed[i] for i in labels])

    histogram = Counter()
    for l1, l2 in combinations(range(2, 4), 2):
        for r1, r2 in combinations(range(6, 19), 2):
            labels = (l1, l2, 4, 5, r1, r2)
            histogram[tuple(window(labels[i:i+4]) for i in range(3))] += 1
    assert histogram == {(True, False, False): 54, (True, False, True): 24}

    crosses = crossing_data(fixed, 0, 1, upper, old)
    assert all(len(neighbors) == 5 for neighbors in crosses.values())
    assert max(sum({j, k} <= row for row in crosses.values()) for j, k in combinations(old, 2)) == 6
    guards = {19+i for i in (3, 4, 8, 9)}
    assert all(len(row & guards) >= 2 for row in crosses.values())

    polygons = convex_subsets(fixed)
    upper_mask, old_mask = subset_mask(upper), subset_mask(old)
    assert all(mask.bit_count() < 7 for mask in polygons if (mask & old_mask).bit_count() <= 1)
    assert all(mask.bit_count() < 7 for mask in polygons if not mask & upper_mask)
    assert all(mask.bit_count() < 6 for mask in polygons if not mask & old_mask and mask & 3 == 3)
    sevens = {mask for mask in polygons if mask.bit_count() == 7}
    guarded = {mask for mask in sevens if mask & 3 == 3 and (mask & upper_mask).bit_count() == 3
               and mask & old_mask & ~subset_mask(guards) == 0}
    assert len(guarded) == 12 and subset_mask((0, 1, 2, 3, 4, 22, 23)) in guarded
    assert len(sevens) == 17770 and chain_audit(fixed) == (len(sevens), 9)

    before = fixed + [tuple(data["moving_before"])]
    after = fixed + [tuple(data["moving_after"])]
    assert len({x for x, _ in before}) == len(before)
    assert before[1][0] < before[-1][0] == after[-1][0] < before[0][0] and before[-1][1] < after[-1][1]
    changed = set()
    for triple in combinations(range(len(before)), 3):
        first = determinant(*(before[i] for i in triple))
        second = determinant(*(after[i] for i in triple))
        assert first and second
        if (first > 0) != (second > 0):
            changed.add(triple)
    assert changed == {(0, 1, 32)} and determinant(before[1], before[32], before[0]) > 0
    old_sevens = {mask for mask in convex_subsets(before) if mask.bit_count() == 7}
    new_sevens = {mask for mask in convex_subsets(after) if mask.bit_count() == 7}
    assert not new_sevens - old_sevens and len(old_sevens-new_sevens) == 126
    assert sevens <= old_sevens & new_sevens
    print("All 78 flank choices fail. All 17 upper labels reach exactly five old labels.")
    print("At most six upper labels reach any fixed old pair. There are 12 seven-sets using the guards,")
    print("three upper labels and both anchors. The move loses 126 seven-sets and preserves 17,770 stationary ones.")


def check_losing(directory):
    data = json.loads((directory / "short_swap_obstruction.json").read_text())
    points = [tuple(p) for p in data["after_points"]]
    a, c = data["outer_right"], data["outer_left"]
    upper, old = data["replacement_labels"], data["old_labels"]
    assert angular_word(points, a, c, old) == list(range(13))
    cover = crossing_data(points, a, c, upper, old)
    counts = [sum(len(row.intersection(frame)) >= 2 for row in cover.values()) for frame in combinations(old, 4)]
    assert len(counts) == 715 and max(counts) == 3
    print("On the 30-point losing wall none of the 715 old quadruples doubly covers more than three upper points.")


def check_thirty_one():
    """Attain 31 crossings in the cap-block relaxation, with four supported old labels."""
    base = sixteen_points(False, False)
    scale = max(y for _, y in base) + 1
    upper_chart = [(Fraction(x), x + Fraction(10 * (y + 1), scale)) for x, y in base]
    old_chart = [(Fraction(67, 10), -30), (Fraction(101, 10), Fraction(24, 5)),
                 (Fraction(151, 10), Fraction(47, 5)), (115, Fraction(81, 5))]
    points = [(0, 0), (1, 0)]
    for left, right in upper_chart + old_chart:
        height = Fraction(1, right - left)
        points.append((-left * height, height))
    denominator = lcm(*(t.denominator for point in points for t in point))
    points = [tuple(int(t * denominator) for t in point) for point in points]
    upper, old = range(2, 18), range(18, 22)
    assert angular_word(points, 0, 1, upper) == list(range(16))
    assert angular_word(points, 0, 1, old) == list(range(4))
    cover = crossing_data(points, 0, 1, upper, old)
    rows = [tuple(sorted(j-18 for j in cover[i])) for i in upper]
    assert rows == [(0,)]*3 + [(0,1)]*3 + [(0,1,2)] + [(1,2)]*3 + [(1,2,3)] + [(2,3)]*5
    assert sum(map(len, rows)) == 31
    for start, stop in ((3, 7), (6, 11), (10, 16)):
        assert all(determinant(*triple) < 0 for triple in combinations(points[2+start:2+stop], 3))
    family = convex_subsets(points)
    assert subset_mask((0, 1, *old)) in family
    assert all(mask.bit_count() < 7 for mask in family if not mask & subset_mask(old))
    assert all(mask.bit_count() < 6 for mask in family if mask & 3 == 3 and not mask & subset_mask(old))
    other_sevens = Counter(((m >> 18).bit_count(), (m & 3).bit_count()) for m in family if m.bit_count() == 7)
    assert other_sevens == {(3, 1): 14, (4, 0): 4, (4, 1): 1}
    print("An aligned 16 and a supported four attain 31 crossings and satisfy all three cap bounds.")
    print("The drawing contains 19 mixed sevens, each using at least three old points.")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    check_certificate(here)
    check_thirteen()
    check_positive(here)
    check_losing(here)
    check_thirty_one()
