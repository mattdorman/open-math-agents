"""Count every mixed heptagon by positive chains and their endpoint ray orders."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import json

from check_controls import convex_subsets, determinant, subset_mask
from check_opposite_pair_lines import radial_order


def mixed_counts(seed, old):
    """Map each nonempty old label mask to the number of mixed convex sevens using exactly it.

    Every old subset is sorted as seen from a selected seed. The possible
    old orders group candidate seed vertices. The first and last old
    points define two ray orders on these candidates; an increasing cup
    in both orders is counted by extending its last pair.
    """
    seed_orders = [radial_order(y, seed) for y in old]
    old_orders = [radial_order(p, old) for p in seed]
    seed_ranks = [{v:i for i, v in enumerate(order)} for order in seed_orders]
    seed_turn = {t:determinant(*(seed[j] for j in t)) > 0
                 for t in permutations(range(len(seed)), 3)}
    old_turn = {t:determinant(*(old[j] for j in t)) > 0
                for t in permutations(range(len(old)), 3)}

    @cache
    def cup_count(allowed, first, last, need):
        if need == 1:
            return len(allowed)
        order = sorted(allowed, key=seed_ranks[first].__getitem__)
        count = {}
        total = 0
        for pos, v in enumerate(order):
            for before, u in enumerate(order[:pos]):
                if seed_ranks[last][u] > seed_ranks[last][v]:
                    continue
                counts = [0] * (need+1)
                counts[2] = 1
                for z in order[:before]:
                    if (z, u) not in count or not seed_turn[z, u, v]:
                        continue
                    for length in range(3, need+1):
                        counts[length] += count[z, u][length-1]
                count[u, v] = counts
                total += counts[need]
        return total

    layers = Counter()
    for size in range(1, min(len(old), 6)+1):
        for T in combinations(range(len(old)), size):
            keep = frozenset(T)
            groups = defaultdict(list)
            for i, order in enumerate(old_orders):
                restricted = tuple(k for k in order if k in keep)
                groups[restricted].append(i)
            mask = subset_mask(T)
            for perm, vertices in groups.items():
                if len(vertices) < 7-size or not all(old_turn[t] for t in combinations(perm,3)):
                    continue
                count = cup_count(tuple(vertices), perm[0], perm[-1], 7-size)
                if count:
                    layers[mask] += count
    return layers, len(set(map(tuple, seed_orders))), len(set(map(tuple, old_orders)))


def check(name, fixed):
    seed, old = fixed[:19], fixed[19:]
    assert len(seed) == 19 and len(old) == 13
    assert all(determinant(*t) for t in combinations(fixed, 3))
    assert all(determinant(*seed[:2], p) > 0 for p in seed[2:])
    assert all(determinant(*seed[:2], p) < 0 for p in old)
    counts, seed_orders, old_orders = mixed_counts(seed, old)
    forbidden = (1 << 19) - 1
    enumerated = Counter(h >> 19 for h in convex_subsets(fixed)
                         if h.bit_count() == 7 and h & forbidden and h >> 19)
    assert counts == enumerated
    print(f'{name}: {seed_orders} seed orders and {old_orders} old orders; '
          f'all {sum(counts.values()):,} mixed heptagons agree by exact old-label mask.')
    return seed_orders, old_orders, sum(counts.values())


def main():
    folder = Path(__file__).resolve().parent
    frames = json.loads((folder/'five_wedge_frame_points.json').read_text())['stationary']
    assert check('five in one wedge', frames) == (1, 3, 3382)
    diversified = json.loads((folder/'failed_window_coverage.json').read_text())['stationary']
    assert check('different orders on both sides', diversified) == (5, 4, 17770)


if __name__ == '__main__':
    main()
