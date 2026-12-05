"""Regenerate and check the one-point extension certificate at the crowded wedge."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from build_angular_seventeen import trace_core
from check_aligned_wall import check_resolution
from check_angular_exceptions import integer_scale
from check_controls import convex_subsets, determinant, labels
from check_short_swap_obstruction import chain_audit


OMITTED = {6, 7, 8}
AMBIGUOUS = {4, 5, 29}


def points(directory):
    seed = json.loads((directory / 'thin_observer_points.json').read_bytes())['stationary'][:19]
    wall = json.loads((directory / 'wedge_ten_observers.json').read_bytes())
    ten = [wall['old'][i] for i in (*range(4), *range(7, 13))]
    return [*seed, *ten, wall['after_middle']], wall['before_middle']


def convex_cycle(pts, indices):
    ordered = sorted(indices, key=pts.__getitem__)

    def chain(sequence):
        result = []
        for i in sequence:
            while len(result) >= 2 and determinant(pts[result[-2]], pts[result[-1]], pts[i]) <= 0:
                result.pop()
            result.append(i)
        return result[:-1]

    cycle = chain(ordered) + chain(reversed(ordered))
    assert len(cycle) == len(ordered)
    return cycle


def sources(pts):
    """Every clause is a half-plane assumption, a radial identity or a convex six."""
    atoms = {edge: i for i, edge in enumerate(combinations(range(30), 2), 1)}

    def directed(i, j):
        return atoms[i, j] if i < j else -atoms[j, i]

    used = [i for i in range(30) if i not in OMITTED]
    rules, rows = [[2, 0, 1]], [[-directed(0, 1)]]
    for o in used:
        for a, b, c in combinations([i for i in used if i != o], 3):
            demands = ((o, a, b), (o, a, c), (o, b, c))
            if any(set(triple) == AMBIGUOUS for triple in demands):
                continue
            ab, ac, bc = (determinant(*(pts[i] for i in triple)) for triple in demands)
            assert ab and ac and bc
            # Three terms of the same strict sign cannot sum to zero.
            for sign in (1, -1):
                signs = (sign * bc > 0, sign * ac < 0, sign * ab > 0)
                rules.append([0, o, a, b, c, *(int(v) for v in signs), int(sign > 0)])
                rows.append([(-1 if value else 1) * directed(o, i) for i, value in zip((a, b, c), signs)])
    for mask in sorted(convex_subsets(pts)):
        if mask.bit_count() != 6:
            continue
        six = set(labels(mask))
        if six & OMITTED or AMBIGUOUS <= six:
            continue
        cycle = convex_cycle(pts, six)
        for k in range(6):
            walk = cycle[k:] + cycle[:k]
            rules.append([1, *walk])
            rows.append([-directed(i, j) for i, j in combinations(walk, 2)])
    return rules, rows


def dimacs(rows):
    return f'p cnf 435 {len(rows)}\n' + ''.join(' '.join(map(str, row)) + ' 0\n' for row in rows)


def regenerate(pts, rules, rows, solver, directory):
    path, trace = directory / 'input.cnf', directory / 'proof.lrat'
    for _ in range(4):
        path.write_text(dimacs(rows))
        result = subprocess.run([solver, '-q', '-t', '90', '-w', directory / 'model.txt',
                                 '--lrat', '--no-binary', path, trace], capture_output=True, timeout=100)
        assert result.returncode == 20, result.stderr
        keep, derived = trace_core(trace, len(rows))
        rules = [rules[k-1] for k in keep]
        rows = [rows[k-1] for k in keep]
    numbering = {v: i for i, v in enumerate([*keep, *(i for i, _, _ in derived)], 1)}
    lrat = ''.join(' '.join(map(str, [numbering[i], *clause, 0, *(numbering[h] for h in hints), 0])) + '\n'
                   for i, clause, hints in derived)
    return {'points': pts, 'rules': rules, 'cnf': dimacs(rows), 'lrat': lrat}


def intersection(p, q, r, s):
    """Intersection of the lines pq and rs."""
    a, b = determinant(p, q, r), determinant(p, q, s)
    assert a != b
    t = Fraction(a, a-b)
    return tuple(x + t*(y-x) for x, y in zip(r, s))


def moving_survivor(pts, pre):
    # The three intersections bound a triangle in an open arrangement cell.
    orig = pts[:-1]
    corners = [intersection(orig[0], orig[i], orig[1], orig[j]) for i, j in ((5,22), (5,21), (4,21))]
    z = tuple(sum(p[k] for p in corners) / 3 for k in range(2))
    data = integer_scale([*orig, z, pre, pts[-1]])
    fixed, pre, post = data[:-2], data[-2], data[-1]
    b, new_old = len(fixed), len(orig)
    assert determinant(fixed[0], fixed[1], fixed[new_old]) < 0
    assert all(determinant(fixed[e], fixed[e+1], fixed[new_old]) > 0 for e in (16,17))
    assert chain_audit(fixed) == (0, 6)
    pre_points, post_points = [*fixed, pre], [*fixed, post]
    changed = []
    for t in combinations(range(b+1), 3):
        before, after = (determinant(*(drawing[i] for i in t)) for drawing in (pre_points, post_points))
        assert before and after
        if (before > 0) != (after > 0):
            changed.append(t)
    assert changed == [(0, 1, b)]
    old, current = ({m for m in convex_subsets(drawing) if m.bit_count() == 7}
                    for drawing in (pre_points, post_points))
    assert (len(old), len(current), len(old-current), len(current-old)) == (124, 82, 42, 0)
    assert all(mask >> b & 1 and mask >> new_old & 1 for mask in current)
    assert chain_audit(pre_points) == (124, 7) and chain_audit(post_points) == (82, 7)
    cross = sum(determinant(fixed[0], r, fixed[new_old]) < 0 < determinant(fixed[1], r, fixed[new_old])
                for r in fixed[2:19])
    assert cross == 3
    print('Three crossings. All 82 survivors use the extra old point and the moving label.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='regenerate the proof with the pinned solver')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    data = json.loads((directory / 'wedge_insertion.json').read_bytes())
    pts, before = points(directory)
    assert data['points'] == pts and chain_audit(pts) == (0, 6)
    rules, rows = sources(pts)
    lookup = {tuple(rule): row for rule, row in zip(rules, rows, strict=True)}
    assert len(lookup) == len(rows)
    selected = [lookup[tuple(rule)] for rule in data['rules']]
    assert data['cnf'] == dimacs(selected)
    assert Counter(r[0] for r in data['rules']) == {0:1002, 1:145, 2:1}
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        proof = scratch / 'checked.lrat'
        proof.write_text(data['lrat'])
        assert check_resolution(selected, proof) == 318
        if args.rebuild:
            root = directory.parents[1]
            version = (root / '.oma/formal-conjectures/lean-toolchain').read_text().strip()
            solver = root / '.oma/elan/toolchains' / version.replace('/', '--').replace(':', '---') / 'bin/cadical'
            assert regenerate(pts, rules, rows, solver, scratch) == data
            print('Regenerated the complete certificate with the pinned solver.')
    print('Verified 1,148 geometric clauses and 318 deductions. No demand uses the ambiguous triple.')
    moving_survivor(pts, before)


if __name__ == '__main__':
    main()
