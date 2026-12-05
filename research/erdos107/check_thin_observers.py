"""Replay a zero-crossing 33-point wall that requires at least four old vertices."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

import check_controls
from check_angular_exceptions import integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant, subset_mask
from check_failed_windows import chart
from check_opposite_pair_lines import radial_order
from check_total_crossings import audit_flip, window_failure_count
from check_weighted_crossings import wall


def coordinates():
    seed = chart(split_point(sixteen_points(False, False), 2), 0, 1)
    center = (-Fraction(1, 1909), -Fraction(1, 10**6))
    order = radial_order(center, seed)
    left, right = seed[order[4]], seed[order[5]]
    # A line through the center and the midpoint of these two rays separates
    # the first five seed labels from the last fourteen.
    dx = 2*center[0] - left[0] - right[0]
    dy = 2*center[1] - left[1] - right[1]
    base = json.loads(Path(check_controls.__file__).with_name('halving_points.json').read_text())[:13]
    spread, scale = 10**22, 10**37
    old = [(center[0] + (spread*x*dx - y*dy)/scale, center[1] + (spread*x*dy + y*dx)/scale)
           for x, y in base]
    fixed, before, after = wall(seed + old)
    return {'stationary': fixed, 'before': before, 'after': after, 'seed_order': order, 'cut': 5}


def containing_subsets(masks):
    """All restrictions of the old side containing at least one witness mask."""
    good = [False] * (1 << 13)
    for mask in masks:
        good[mask] = True
    for i in range(13):
        for mask in range(1 << 13):
            if mask & (1 << i):
                good[mask] |= good[mask ^ (1 << i)]
    return good


def population(points):
    old_parts = [(h >> 19) & ((1 << 13) - 1) for h in convex_subsets(points) if h.bit_count() == 7]
    return Counter(m.bit_count() for m in old_parts), containing_subsets(old_parts)


def replacement_control():
    """The earlier interior-swap control gives the other outcome at the same crossing count."""
    fixture = json.loads(Path(check_controls.__file__).with_name('mutation_saturation.json').read_text())
    source = fixture['source_labels']
    base = fixture['points'].copy()
    base[source.index(6)] = (2151077, 1349586982)
    fixed = [(x, -y) for x, y in base]
    a, c = (source.index(i) for i in (40, 41))
    x, y = (Fraction(s+t, 2) for s, t in zip(fixed[a], fixed[c]))
    drawing = integer_scale([*fixed, (x, y-1), (x, y+1)])
    fixed, before, after = drawing[:-2], drawing[-2], drawing[-1]
    side = [i for i in range(32) if determinant(fixed[c], fixed[a], fixed[i]) > 0]
    old = [i for i in range(32) if determinant(fixed[c], fixed[a], fixed[i]) < 0]
    side = [side[i] for i in radial_order(fixed[c], [fixed[j] for j in side])]
    result = audit_flip(fixed, before, after, side, old, c, a)
    assert window_failure_count(fixed, side, result['slot'], c, a) == (540, 540)
    assert result['crossings'] == result['stationary'] == 0
    assert (result['before'], result['lost'], result['after'], result['gained']) == (180, 180, 190, 190)
    print('Replacement control: zero crossings and 540 failed flank choices; 180 lost, 190 new.')


def main():
    replacement_control()
    data = coordinates()
    expected = Path(__file__).with_name('thin_observer_points.json').read_text()
    assert json.dumps(data, separators=(',', ':')) + '\n' == expected
    fixed, before, after = data['stationary'], data['before'], data['after']
    old = fixed[19:]
    angular = data['seed_order']
    assert angular == [1, 0, 4, 2, 3, *range(5, 19)]
    seed = [fixed[i] for i in angular]
    assert all(radial_order(z, fixed[:19]) == angular for z in old)
    for i, p in enumerate(seed):
        order = list(range(13)) if i < 5 else list(reversed(range(13)))
        assert radial_order(p, old) == order
    assert determinant(*(fixed[i] for i in (4, 2, 3))) > 0
    assert determinant(*(fixed[i] for i in (5, 6, 7))) > 0
    for block, length in ((seed[:5], 4), (seed[5:], 4), (seed, 6)):
        assert not any(all(determinant(*triple) > 0 for triple in combinations(path, 3))
                       for path in combinations(block, length))

    side = list(range(2, 19))
    checks = audit_flip(fixed, before, after, side, range(19, 32))
    assert window_failure_count(fixed, side, checks['slot']) == (78, 78)
    assert checks['crossings'] == checks['new_supported'] == checks['new_sevens'] == checks['old_sevens'] == 0
    assert (checks['before'], checks['after'], checks['lost'], checks['gained']) == (23951, 23918, 33, 0)
    monotone_fours = []
    for indices in combinations(range(13), 4):
        turns = [determinant(*(old[i] for i in triple)) for triple in combinations(indices, 3)]
        if min(turns) > 0 or max(turns) < 0:
            monotone_fours.append(subset_mask(indices))
    predicted = containing_subsets(monotone_fours)
    fixed_counts, available = population(fixed)
    after_counts, after_available = population([*fixed, after])
    assert fixed_counts == {4:20973, 5:2912} and after_counts == {4:21006, 5:2912}
    assert predicted == available == after_available
    misses = Counter(m.bit_count() for m, good in enumerate(available) if not good)
    assert misses == {0:1, 1:13, 2:78, 3:286, 4:540, 5:330, 6:40}
    assert sum(available) == 6904
    assert sum(m.bit_count() == 7 and ok for m, ok in enumerate(available)) == 1716
    six = subset_mask((0, 2, 9, 10, 11, 12))
    assert not available[six]
    print('Zero cross segments; all 78 windows fail. The legal flip loses 33 heptagons and gains zero.')
    print('Every surviving heptagon uses four or five old points. On all 8,192 old-side restrictions,')
    print('a stationary seven exists exactly when a four-cup or four-cap is retained. Seven observers suffice; six can fail.')


if __name__ == '__main__':
    main()
