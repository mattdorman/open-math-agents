"""Replay the four-window incidence bound using only integer masks."""

from collections import Counter
from itertools import combinations, product

GATES = ((0, 2), (2, 5), (6, 8), (10, 12))


def window(left, right):
    """Flank indices run from 0 to 16, with indices 2 and 3 exchanged at the far anchor."""
    return sum(1 << i for i in range(right)
               if left <= (3 if i == 2 else 2 if i == 3 else i))


def gates(mask):
    return sum(1 << k for k, (u, v) in enumerate(GATES)
               if (mask >> u) & (mask >> v) & 1)


def rows(quad):
    a, b, c, d = quad
    full = a & b & c & d
    three = (a & b & c) | (a & b & d) | (a & c & d) | (b & c & d)
    return full.bit_count(), three.bit_count()


def audit():
    masks = {window(l, r) for l, r in product(range(18), repeat=2)}
    assert len(masks) == 153
    options = sorted(((m.bit_count(), gates(m), m) for m in masks), reverse=True)
    caps = {}
    for size, gate_bits, _ in options:
        caps.setdefault(gate_bits, size)
    assert sorted(caps.items()) == [(0, 6), (1, 5), (2, 7), (3, 8), (4, 8),
                                   (6, 11), (7, 12), (8, 10), (12, 13), (14, 16), (15, 17)]

    # This traversal is independent of the Lean near-maximum tables.
    # Repeated windows are allowed. Descending size bounds every remaining column.
    high = []
    def extend(start, picked, used, total):
        remaining = 4 - len(picked)
        if remaining == 0:
            high.append((total, tuple(picked)))
            return
        for i in range(start, len(options)):
            size, gate_bits, mask = options[i]
            if total + remaining * size < 33:
                break
            if used & gate_bits:
                continue
            extend(i, [*picked, mask], used | gate_bits, total + size)

    extend(0, [], 0, 0)
    assert Counter(t for t, _ in high) == {33: 31, 34: 6, 35: 1}
    for total, quad in high:
        full, three = rows(quad)
        if not full:
            assert total == 33 and three == 6
            covered = [{j for j, mask in enumerate(quad) if mask & (1 << i)} for i in range(17)]
            assert [i for i, columns in enumerate(covered) if len(columns) == 3] == list(range(11, 17))
            assert all(covered[i] == covered[12] for i in range(12, 17))

    # Actual finite windows attaining each conditional bound.
    for target, cuts in [(32, ((0,5), (1,12), (7,17), (11,17))),
                         (33, ((0,5), (1,17), (11,17), (11,17)))]:
        assert cuts == tuple(sorted(cuts))
        assert [r for _, r in cuts] == sorted(r for _, r in cuts)
        quad = [window(l, r) for l, r in cuts]
        assert not any(gates(a) & gates(b) for a, b in combinations(quad, 2))
        assert sum(m.bit_count() for m in quad) == target
        full, three = rows(quad)
        assert full == 0 and (three <= 3) == (target == 32)
        if target == 32:
            assert three == 1

    surviving = sum(rows(quad)[0] == 0 for _, quad in high)
    print("153 distinct windows, 11 gate patterns, 38 unordered quadruples with at least 33 hits.")
    print(f"{surviving} have no full row. All have 33 hits, with triple rows exactly at labels 13 through 18.")
    print("In each, labels 14 through 18 meet the same three columns.")
    print("The bounds 33 and 32 each have explicit finite window examples.")


if __name__ == "__main__":
    audit()
