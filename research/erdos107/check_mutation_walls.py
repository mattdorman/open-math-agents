"""Count what a one-triple orientation change could do at the boundary of avoidance."""

from collections import Counter, defaultdict
from itertools import combinations
import json

from check_controls import convex_subsets, determinant, labels
from check_six_hexagons import controls


def wall_counts(family, point_count, size):
    """For every triple, F counts cores extending all pairs and G counts old polygons through it."""
    near = sorted(h for h in family if h.bit_count() == size - 1)
    polygons = [h for h in family if h.bit_count() == size]
    pair_cores = defaultdict(int)
    core_index = {}
    for face in near:
        for i, j in combinations(labels(face), 2):
            pair = (1 << i) | (1 << j)
            core = face ^ pair
            idx = core_index.setdefault(core, len(core_index))
            pair_cores[i, j] |= 1 << idx
    old_at = Counter(t for h in polygons for t in combinations(labels(h), 3))
    links = {}
    for i, j, k in combinations(range(point_count), 3):
        count = (pair_cores[i, j] & pair_cores[i, k] & pair_cores[j, k]).bit_count()
        previous = old_at[i, j, k]
        assert 0 <= previous <= count
        links[i, j, k] = (count, previous)
    return len(polygons), links


def impossible_flipped_relation(points, triple):
    """Find an impossible three-term determinant relation after a proposed sign change."""
    chosen = frozenset(triple)

    def sign(i, j, k):
        value = 1 if determinant(points[i], points[j], points[k]) > 0 else -1
        return -value if frozenset((i, j, k)) == chosen else value

    outside = sorted(set(range(len(points))) - chosen)
    for root in triple:
        i, j = (v for v in triple if v != root)
        for k, l in combinations(outside, 2):
            terms = (sign(root, i, j) * sign(root, k, l),
                     -sign(root, i, k) * sign(root, j, l),
                     sign(root, i, l) * sign(root, j, k))
            if len(set(terms)) == 1:
                return (root, i, j, k, l)
    return None


def main():
    for name, points, _, ids, expected, _ in controls():
        family = convex_subsets(points)
        n = len(points)
        total, links = wall_counts(family, n, 7)
        assert total == expected
        after = {t: total + f - 2 * g for t, (f, g) in links.items()}
        smallest = min(after.values())
        maximal_hit = max(g for f, g in links.values())
        possible = [t for t, (f, g) in links.items() if g == total == f]
        assert possible == [t for t, count in after.items() if count == 0]
        impossible = {t: impossible_flipped_relation(points, t) for t in possible}
        assert all(witness is not None for witness in impossible.values())
        example = next(t for t, count in after.items() if count == smallest)
        print(name, json.dumps(dict(before=total, smallest_after_formal_flip=smallest,
                                     max_heptagons_through_one_triple=maximal_hit,
                                     possible_last_flips=len(possible),
                                     rejected_by_five_point_relation=len(impossible),
                                     example=[ids[i] for i in example])), flush=True)


if __name__ == '__main__':
    main()
