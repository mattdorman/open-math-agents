"""Check the six-point sign test and two exact 17-plus-13 failed-window flips."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json

from check_angular_exceptions import adjacent_swap, integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_local_swap_windows import admits_cuts
from check_short_swap_obstruction import chain_audit


def side_word(points):
    return tuple(determinant(*triple) > 0 for triple in combinations(points, 3))


def check_six():
    """Compare actual cut searches on all nine observed four-ray sign words."""
    answers = {}
    for slot in range(3):
        for xs, ys in product(combinations(range(7), 4), repeat=2):
            rays = list(zip(xs, (ys[i] for i in adjacent_swap(4, slot))))
            if any(determinant(*triple) == 0 for triple in combinations(rays, 3)):
                continue
            word = side_word(rays)
            if (slot, word) in answers:
                continue
            case = [(0, 256), (-256, 0), *rays]
            separated = admits_cuts(case)
            assert separated == word[3 if slot == 0 else 1]
            answers[slot, word] = separated

    assert len(answers) == 9 and sum(answers.values()) == 3
    return answers


def chart(points, a, c):
    """Apply an oriented similarity sending the anchors to (0,0) and (1,0)."""
    x, y = points[a]
    dx, dy = points[c][0] - x, points[c][1] - y
    square = dx * dx + dy * dy
    return [(Fraction((u-x)*dx + (v-y)*dy, square), Fraction((v-y)*dx - (u-x)*dy, square))
            for u, v in points]


def stationary(slot, clustered):
    rays = chart(split_point(sixteen_points(False, False), slot), 0, 1)
    source = json.loads(Path(__file__).with_name('short_swap_obstruction.json').read_text())
    old_chart = chart(source['after_points'], source['outer_right'], source['outer_left'])
    old = [old_chart[i] for i in source['old_labels']]
    u, v = rays[slot+2:slot+4]
    assert u[0] == v[0] and u[1] < v[1]
    # As the common shear x -> x+h*y increases, each old point crosses
    # the vertical twin line once. Keep six or seven to either side.
    crossings = sorted((u[0]-x)/y for x, y in old)
    cut = 6 if clustered else 7
    shear = (crossings[cut-1] + crossings[cut]) / 2
    moved = [(x + shear*y, y) for x, y in old]
    if clustered:
        # This projectivity fixes both anchors and preserves the flank
        # of every old point. It moves them into cells where each single
        # old point misses every convex six of the nineteen-point seed.
        moved = [((x-32*u[0]*y)/(1-32*y), 17*y/(1-32*y)) for x, y in moved]
    return integer_scale(rays + moved)


def wall(stationary_points):
    """Choose a rational chord point away from all other secants and cross it."""
    pairs = [(stationary_points[i], stationary_points[j]) for i, j in combinations(range(32), 2)
             if (i, j) != (0, 1)]
    for denominator in range(2, len(pairs)+3):
        center = (Fraction(stationary_points[1][0], denominator), Fraction(0))
        if all(determinant(a, c, center) for a, c in pairs):
            break
    else:
        raise AssertionError('Every tested chord point lies on another secant')

    eps = Fraction(1)
    while True:
        before, after = (center[0], eps), (center[0], -eps)
        if all(determinant(a, c, before) * determinant(a, c, after) > 0 for a, c in pairs):
            break
        eps /= 2
    points = integer_scale([*stationary_points, before, after])
    return [*points[:-2], points[-2]], [*points[:-2], points[-1]]


def heptagons(points):
    return {mask for mask in convex_subsets(points) if mask.bit_count() == 7}


def audit(slot, clustered, old_counts, words):
    fixed = stationary(slot, clustered)
    a, c = fixed[:2]
    rays, old = fixed[2:19], fixed[19:]
    assert all(determinant(a, c, z) > 0 for z in rays)
    assert all(determinant(a, c, z) < 0 for z in old)
    assert all(determinant(a, j, k) > 0 for j, k in combinations(rays, 2))
    assert all(determinant(c, rays[j], rays[k]) > 0
               for j, k in combinations(adjacent_swap(17, slot), 2))
    u, v = rays[slot:slot+2]
    left, right = rays[:slot], rays[slot+2:]
    ready_l = [k for j, k in enumerate(left) if any(determinant(l, k, v) > 0 for l in left[:j])]
    ready_r = [r for j, r in enumerate(right) if any(determinant(v, r, t) > 0 for t in right[j+1:])]
    assert ready_l and ready_r
    assert all(determinant(k, u, r) < 0 for k, r in product(ready_l, ready_r))
    choices = 0
    for (l, k), (r, t) in product(combinations(left, 2), combinations(right, 2)):
        six = (l, k, u, v, r, t)
        tests = tuple(words[2-i, side_word(six[i:i+4])] for i in range(3))
        assert tests == (determinant(l,k,v)>0, determinant(k,u,r)>0, determinant(v,r,t)>0)
        assert not all(tests)
        choices += 1

    lo = [z for z in old if determinant(u, v, z) < 0]
    hi = [z for z in old if determinant(u, v, z) > 0]
    assert (len(lo), len(hi)) == ((7,6) if clustered else (6,7))
    mixed_blockers = (sum(determinant(k,u,z)<0 for k,z in product(ready_l,lo)),
                      sum(determinant(z,u,r)<0 for z,r in product(hi,ready_r)))
    assert mixed_blockers == ((0, 0) if clustered else (0, 30))
    # Directly solve the linear inequalities for a common separating line
    # through u, positive at v and the eligible flanks, negative at all old points.
    dx, dy = v[0]-u[0], v[1]-u[1]
    lower, upper = [], []
    for points, sign in (([*ready_l,*ready_r],1), (old,-1)):
        for z in points:
            x, y = z[0]-u[0], z[1]-u[1]
            axial, transverse = sign*(dx*x+dy*y), sign*(dx*y-dy*x)
            assert transverse
            (lower if transverse>0 else upper).append(Fraction(-axial,transverse))
    assert (max(lower) < min(upper)) == (mixed_blockers == (0, 0))

    assert all(determinant(k,v,u)>0 and determinant(v,r,u)>0 and determinant(r,k,u)>0
               for k, r in product(lo, hi))
    for pts, expected_hexagons in ((fixed[:19], 0), ([a,c,*old], 147)):
        family = convex_subsets(pts)
        assert not any(mask.bit_count() >= 7 for mask in family)
        assert sum(mask.bit_count()==6 and mask & 3 == 3 for mask in family) == expected_hexagons

    before, after = wall(fixed)
    assert all((determinant(*(before[i] for i in triple))*determinant(*(after[i] for i in triple)) < 0)
               == (triple == (0, 1, 32)) for triple in combinations(range(33), 3))
    old_family, new_family = heptagons(before), heptagons(after)
    lost = old_family - new_family
    assert len(lost) == 147 and not new_family-old_family
    changing = (1 << 32) | 3
    assert all(mask & changing == changing for mask in lost)
    stationary_seven = [mask for mask in new_family if mask < 1 << 32]
    assert Counter((mask >> 19).bit_count() for mask in stationary_seven) == old_counts
    # Verify all three seven-counts again with the independent upper/lower-chain method.
    for pts, count in ((before,len(old_family)),(after,len(new_family)),(before[:32],len(stationary_seven))):
        span = 1 + max(y for _, y in pts) - min(y for _, y in pts)
        ordered = [(span*x + y,y) for x,y in pts]
        assert chain_audit(ordered)[0] == count
    print(f'Swap {slot+1}, old flanks {len(lo)}+{len(hi)}: all {choices} choices fail; '
          f'{mixed_blockers} mixed separator blockers; 147 lost, 0 gained; '
          f'stationary heptagons by number of old vertices: {old_counts}.')


def main():
    words = check_six()
    audit(7, False, {1: 6, 2: 4954, 3: 12216}, words)
    audit(2, True, {2: 17619, 3: 106666, 4: 74676}, words)


if __name__ == '__main__':
    main()
