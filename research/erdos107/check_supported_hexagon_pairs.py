"""Check the complete angular-layout classification for two supported hexagons.

The witness file maps each nonforcing word to integer coordinates for a, c,
then the remaining points in increasing angular order about a. L and R mark
the two interior four-sets and B marks simultaneous membership. The first
four-set is lexicographically smaller. Only swapping the two repairs is
quotiented out. The direction of the supporting edge is fixed.
"""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def layout_word(left, right):
    vertices = sorted(set(left) | set(right))
    return "".join(
        "B" if i in left and i in right else "L" if i in left else "R"
        for i in vertices
    )


def forcing_pattern(left, right):
    """The two implications are proved in EdgeChainSplice.lean."""
    for x, y in combinations(sorted(set(left) & set(right)), 2):
        if left.index(x) >= right.index(y) or right.index(x) >= left.index(y):
            return "separated pair"
    if layout_word(left, right) == "LBLRBR":
        return "interlaced replacements"
    return None


def verify_control(coordinates, left, right):
    n = len(set(left) | set(right)) + 2
    assert len(coordinates) == n
    assert all(
        len(point) == 2 and all(type(x) is int for x in point)
        for point in coordinates
    )
    signs = {}
    for triple in combinations(range(n), 3):
        a, b, c = (coordinates[i] for i in triple)
        d = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        assert d != 0, ("collinear", triple)
        signs[triple] = 1 if d > 0 else -1
    assert all(s == 1 for triple, s in signs.items() if triple[0] == 0)

    def convex(subset):
        return all(
            signs[i, j, k] * signs[i, j, l] * signs[i, k, l] * signs[j, k, l] > 0
            for i, j, k, l in combinations(subset, 4)
        )

    for repair in (left, right):
        assert convex((0, 1, *(i + 1 for i in repair)))
    assert not any(convex(seven) for seven in combinations(range(n), 7))


def check():
    data = json.loads(Path(__file__).with_name("supported_hexagon_pairs.json").read_text())
    seen_words = set()
    controls = set()
    counts = Counter()
    for m in range(5, 9):
        points = set(range(1, m + 1))
        for left, right in combinations(combinations(sorted(points), 4), 2):
            if set(left) | set(right) != points:
                continue
            word = layout_word(left, right)
            assert word not in seen_words
            seen_words.add(word)
            pattern = forcing_pattern(left, right)
            counts[len(set(left) & set(right)), pattern or "control"] += 1
            if pattern is None:
                verify_control(data[word], left, right)
                controls.add(word)
    assert set(data) == controls
    assert len(seen_words) == 160 and len(controls) == 147
    for common, expected in enumerate(((35, 0, 0), (70, 0, 0), (35, 9, 1), (7, 3, 0))):
        observed = tuple(counts[common, kind] for kind in (
            "control", "separated pair", "interlaced replacements",
        ))
        assert observed == expected
        print(f"{common} shared interior vertices: {observed[0]} controls, "
              f"{observed[1]} separated pairs, {observed[2]} interlaced replacements")
    print("Verified 160 layouts and 147 exact integer counterexamples.")


if __name__ == "__main__":
    check()
