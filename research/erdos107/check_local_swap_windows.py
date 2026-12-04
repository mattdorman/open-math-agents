"""Replay two exact eight-point examples at a single adjacent angular swap."""

from functools import cache
from itertools import combinations, permutations

from check_angular_exceptions import adjacent_swap, angular_word, sixteen_points, split_point
from check_controls import convex_subsets, determinant


def admits_cuts(points):
    """Test the two independent mixed-triple signs at every cut in one leaf order."""
    assert len(points) == 6

    @cache
    def left(i, j, k):
        area = determinant(points[i], points[j], points[k])
        assert area != 0
        return area > 0

    @cache
    def valid(order):
        if len(order) <= 2:
            return True
        for k in range(1, len(order)):
            first, second = order[:k], order[k:]
            two_first = {left(i, j, l) for i, j in combinations(first, 2) for l in second}
            two_second = {left(i, j, l) for i in first for j, l in combinations(second, 2)}
            if len(two_first) <= 1 and len(two_second) <= 1 and valid(first) and valid(second):
                return True
        return False

    return any(valid(order) for order in permutations(range(6)))


def check(points, expected_windows, expected_heptagons):
    assert len(points) == 8
    assert all(determinant(*triple) for triple in combinations(points, 3))
    assert angular_word(points, 0, 1, range(2, 8)) == adjacent_swap(6, 2)
    windows = tuple(admits_cuts(points[:2] + points[i:i + 4]) for i in (2, 3, 4))
    assert windows == expected_windows
    heptagons = {mask for mask in convex_subsets(points) if mask.bit_count() == 7}
    assert heptagons == expected_heptagons
    print(f"Window results {windows} give {len(heptagons)} convex heptagons.")


def main():
    parabola = [(i, i * i + 5 * i) for i in range(5)]
    points = split_point(parabola, 2)
    all_eight = (1 << 8) - 1
    check(points, (True, True, True), {all_eight ^ (1 << twin) for twin in (4, 5)})

    control = split_point(sixteen_points(False, False), 2)
    check(control[:8], (True, False, True), set())


if __name__ == "__main__":
    main()
