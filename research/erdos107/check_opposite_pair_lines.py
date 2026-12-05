"""Two 17-plus-13 examples in which every flanking choice fails."""

from itertools import combinations

from check_angular_exceptions import adjacent_swap, angular_word, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_local_swap_windows import admits_cuts


def radial_order(eye, points):
    ranks = [sum(determinant(eye, p, q) > 0 for p in points) for q in points]
    order = sorted(range(len(points)), key=ranks.__getitem__)
    assert [ranks[i] for i in order] == list(range(len(points)))
    return order


def opposite_points(seed, reflected, offset, slope_numer, slope_denom, scale):
    """Independently prescribe the two angular projections of a small old cluster."""
    reach = seed[0][1]
    center = (reach + 3, 4 * reach + 13)
    new = seed[2:]
    order = radial_order(center, new)
    first, last = new[order[0]], new[order[-1]]
    a, b = first[1] - center[1], center[0] - first[0]
    c, d = last[1] - center[1], center[0] - last[0]
    assert a * d - b * c > 0
    base = sixteen_points(reflected, reflected)[offset:offset + 13]
    old = []
    for x, y in base:
        u = 1_000_000 * x + 7
        v = slope_denom * y + slope_numer * x
        old.append((scale * center[0] + d * u - b * v,
                    scale * center[1] + a * v - c * u))
    return [(scale * x, scale * y) for x, y in seed], old


def failed_windows(seed):
    slot = 7
    assert angular_word(seed, 0, 1, range(2, 19)) == adjacent_swap(17, slot)
    rays = seed[2:]
    known = {}

    def cut(four):
        six = seed[:2] + list(four)
        signs = tuple(determinant(*t) > 0 for t in combinations(six, 3))
        if signs not in known:
            known[signs] = admits_cuts(six)
        return known[signs]

    count = 0
    for left in combinations(rays[:slot], 2):
        for right in combinations(rays[slot + 2:], 2):
            flank = (*left, *rays[slot:slot + 2], *right)
            assert not all(cut(flank[s:s + 4]) for s in range(3))
            count += 1
    assert count == 588
    family = convex_subsets(seed)
    assert max(mask.bit_count() for mask in family) == 6
    assert not any(mask.bit_count() == 6 and mask & 3 == 3 for mask in family)


def check(seed, old, expected_inversions, expected_reversed_three):
    new = seed[2:]
    assert len(new) == 17 and len(old) == 13
    assert all(determinant(*q) != 0 for q in combinations(seed + old, 3))
    assert all(determinant(*seed[:2], z) < 0 for z in old)
    assert all(determinant(*seed[:2], p) > 0 for p in new)
    assert max(m.bit_count() for m in convex_subsets(seed[:2] + old)) <= 6
    order = radial_order(old[0], new)
    assert all(radial_order(z, new) == order for z in old)
    new = [new[i] for i in order]
    assert radial_order(new[0], old) == list(range(13))
    last_order = radial_order(new[-1], old)
    ranks = [last_order.index(i) for i in range(13)]
    inversions = sum(ranks[i] > ranks[j] for i, j in combinations(range(13), 2))
    reversed_three = any(ranks[i] > ranks[j] > ranks[k] for i, j, k in combinations(range(13), 3))
    assert (inversions, reversed_three) == (expected_inversions, expected_reversed_three)

    # Recover the mixed seven directly from the four-cup and the common
    # observer order.
    stable = next(s for s in combinations(range(13), 7)
                  if all(ranks[i] < ranks[j] for i, j in zip(s, s[1:])))
    four = next(p for p in combinations(new, 4) if all(determinant(*t) > 0 for t in combinations(p, 3)))
    three = next(t for t in combinations([old[i] for i in stable], 3) if determinant(*t) > 0)
    assert all(determinant(*t) > 0 for t in combinations(four + three, 3))
    print(f'{inversions} separating pairs, reversed triple {reversed_three}: mixed four-plus-three heptagon.')


def main():
    seed = split_point(sixteen_points(False, False), 7)
    failed_windows(seed)
    check(*opposite_points(seed, True, 2, -21, 1, 2**22), 7, True)
    check(*opposite_points(seed, False, 0, -3545, 2, 2**24), 30, False)


if __name__ == '__main__':
    main()
