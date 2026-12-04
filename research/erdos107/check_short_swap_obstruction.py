"""Check the exact counts, angular orders, and sole changing turn of the stored wall."""

from itertools import combinations
from pathlib import Path
import json

from check_controls import convex_subsets, determinant, subset_mask


def chain_audit(points):
    """Count polygons by their lower and upper chains with the same two extreme x-coordinates."""
    ordered = sorted(points)
    assert len({x for x, _ in ordered}) == len(ordered)
    n = len(points)
    count, largest = 0, 2
    for first in range(n):
        by_edge = {}
        for end in range(first+1, n):
            totals = [{}, {}]
            for prev in range(first, end):
                rows = [{2: 1}, {2: 1}] if prev == first else [{}, {}]
                for earlier in range(first, prev):
                    turn = determinant(ordered[earlier], ordered[prev], ordered[end])
                    assert turn
                    sign = int(turn > 0)
                    for length, ways in by_edge[earlier, prev][sign].items():
                        rows[sign][length+1] = rows[sign].get(length+1, 0) + ways
                by_edge[prev, end] = rows
                for sign in (0, 1):
                    for length, ways in rows[sign].items():
                        totals[sign][length] = totals[sign].get(length, 0) + ways
            for lower, ways in totals[1].items():
                count += ways * totals[0].get(9-lower, 0)
            largest = max(largest, max(totals[0]) + max(totals[1]) - 2)
    return count, largest


def check():
    data = json.loads(Path(__file__).with_name('short_swap_obstruction.json').read_text())
    after = [tuple(point) for point in data['after_points']]
    left, mid, right = (data[name] for name in ('outer_left', 'middle', 'outer_right'))
    before = list(after)
    before[mid] = (after[mid][0], data['old_height'])
    assert before[left][0] < before[mid][0] < before[right][0]
    assert before[mid][1] < after[mid][1]
    assert len({p[0] for p in after}) == len(after)
    changed = set()
    for triple in combinations(range(len(after)), 3):
        first = determinant(*(before[i] for i in triple))
        second = determinant(*(after[i] for i in triple))
        assert first and second
        if (first > 0) != (second > 0):
            changed.add(frozenset(triple))
    assert changed == {frozenset((left, mid, right))}
    assert determinant(before[left], before[mid], before[right]) > 0

    def area(i, j, k):
        return determinant(after[i], after[j], after[k])

    labels = [i for i in range(len(after)) if i not in (left, mid, right)]
    side = [i for i in labels if area(right, left, i) > 0]
    old = [i for i in labels if area(right, left, i) < 0]

    def order_at(observer):
        order = sorted(side, key=lambda j: sum(area(observer, i, j) > 0 for i in side))
        assert all(area(observer, i, j) > 0 for i, j in combinations(order, 2))
        return order

    first, second = order_at(right), order_at(left)
    assert first == data['replacement_labels'] and second == data['other_endpoint_order']
    indices = [i for i, value in enumerate(first) if second[i] != value]
    assert len(indices) == 2 and indices[1] == indices[0]+1
    swap = indices[0]
    assert 2 <= swap <= len(first)-4
    assert first[swap:swap+2] == second[swap:swap+2][::-1]
    assert len(old) == 13 and old == data['old_labels']
    for cup in ((3, 4, 5, 2), (2, 5, 6, 7)):
        assert set(cup) <= set(side)
        assert all(area(i, j, k) > 0 for i, j, k in combinations(cup, 3))
    assert [i for i in first if 2 <= i <= 7] == [3, 4, 2, 5, 6, 7]
    assert [i for i in second if 2 <= i <= 7] == [3, 4, 5, 2, 6, 7]

    def family(points):
        polygons = convex_subsets(points)
        return {s for s in polygons if s.bit_count() == 7}, max(s.bit_count() for s in polygons)

    previous, pre_max = family(before)
    next_polygons, post_max = family(after)
    assert chain_audit(before) == (len(previous), pre_max)
    assert chain_audit(after) == (len(next_polygons), post_max)
    triple = subset_mask((left, mid, right))
    assert pre_max == 7 and all(h & triple == triple for h in previous)
    assert post_max == 6 and not next_polygons
    assert len(previous) == data['expected_before'] and data['expected_after'] == 0
    print(f'{len(after)} points with {len(old)} on the old side and {len(side)} on the replacement side')
    print(f'Single swap begins at position {swap+1}; lost {len(previous)} heptagons, gained zero')


if __name__ == '__main__':
    check()
