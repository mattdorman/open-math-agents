"""Check the stationary obstruction for thirteen insertions opposite an exceptional seed.

The seed consists of two anchors and seventeen points with one interior
swap in their angular orders. Generate the necessary ordered triple signs
for thirteen independent insertions and check the solver's LRAT refutation
by unit propagation. The optional coordinate-specific check enumerates the
secant cells of the opposite open half-plane that can accept one more point.
The bare check uses only the seed's triple signs and its projection sequence.
"""

from array import array
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import re
import subprocess

from check_angular_exceptions import sixteen_points, split_point
from check_controls import convex_subsets, determinant, labels


def halfplane_cells(points):
    n = len(points)
    pairs = list(combinations(range(n), 2))
    number = {pair: k for k, pair in enumerate(pairs)}
    value = [[determinant(points[i], points[j], q) for q in points] for i, j in pairs]
    assert all(row[t] != 0 for row, (i, j) in zip(value, pairs) for t in range(n) if t not in (i, j))
    assert all(v > 0 for v in value[0][2:])
    family = convex_subsets(points)
    assert not any(s.bit_count() >= 7 or s.bit_count() == 6 and s & 3 == 3 for s in family)
    triples = list(combinations(range(n), 3))
    triple_index = {t: k for k, t in enumerate(triples)}
    hexagons = [[triple_index[t] for t in combinations(labels(s), 3)] for s in sorted(family)
                if s.bit_count() == 6]
    triple_edges = [(number[i, j], number[i, k], number[j, k], value[number[i, j]][k] < 0)
                    for i, j, k in triples]
    cells = {}
    all_cells = set()
    region_count = 1
    for edge, (i, j) in enumerate(pairs):
        # The line of the current pair is p_i + t (p_j - p_i). Every
        # nonparallel secant has one cut. A set collapses concurrent cuts.
        cut_of = [Fraction(-d[i], d[j]-d[i]) if d[i] != d[j] else None for d in value]
        cuts = sorted({t for t in cut_of if t is not None})
        cut_number = {t: k+1 for k, t in enumerate(cuts)}
        bits = (1 << (len(cuts)+1)) - 1
        negative = []
        for k, (d, t) in enumerate(zip(value, cut_of)):
            if t is None:
                assert k == edge or d[i] != 0
                negative.append(bits if d[i] < 0 else 0)
            else:
                lower = (1 << cut_number[t]) - 1
                negative.append(lower if d[i] < d[j] else bits ^ lower)
        # Independent region count from adding the lines one at a time in
        # the open half-plane. Its cut pieces equal one plus the number of
        # distinct previous intersections strictly inside that half-plane.
        hi, hj = value[0][i], value[0][j]
        if edge and (hi != hj or hi < 0):
            earlier = {t for t in cut_of[:edge] if t is not None and hi + t * (hj-hi) < 0}
            region_count += 1 + len(earlier)
        for sign in (1, -1):
            negative[edge] = bits if sign == -1 else 0
            side = negative[0]
            if not side:
                continue
            # For each old triple, the four-point product over that triple
            # and the new point is negative precisely at the marked bits.
            bad = [negative[u] ^ negative[v] ^ negative[w] ^ (bits if old else 0)
                   for u, v, w, old in triple_edges]
            good = side
            for faces in hexagons:
                failed = 0
                for face in faces:
                    failed |= bad[face]
                good &= failed
                if not good:
                    break
            # Each bit gives an open line interval, including both unbounded
            # intervals. An infinitesimal step normal to the current line
            # realizes the indicated signs, since the interval omits all cuts.
            for k in labels(side):
                sig = sum(1 << a for a, row in enumerate(negative) if row >> k & 1)
                all_cells.add(sig)
                if not (good >> k & 1) or sig in cells:
                    continue
                if k == 0:
                    t = cuts[0] - 1
                elif k == len(cuts):
                    t = cuts[-1] + 1
                else:
                    t = Fraction(cuts[k-1].numerator + cuts[k].numerator,
                                 cuts[k-1].denominator + cuts[k].denominator)
                center = tuple(s + t*(u-s) for s, u in zip(points[i], points[j]))
                normal = (sign*(points[i][1]-points[j][1]), sign*(points[j][0]-points[i][0]))
                step = Fraction(1, 2)
                for e, (u, v) in enumerate(pairs):
                    if e == edge:
                        continue
                    along = (points[v][0]-points[u][0])*normal[1] - (points[v][1]-points[u][1])*normal[0]
                    if along:
                        step = min(step, abs(determinant(points[u], points[v], center)/(2*along)))
                witness = tuple(v+step*w for v, w in zip(center, normal))
                for e, (u, v) in enumerate(pairs):
                    assert determinant(points[u], points[v], witness) * (-1 if sig >> e & 1 else 1) > 0
                den = lcm(*(v.denominator for v in witness))
                realized = [tuple(int(v*den) for v in p) for p in [*points, witness]]
                assert all(s.bit_count() < 7 for s in convex_subsets(realized))
                cells[sig] = witness
    # Distinct sign vectors specify convex open regions. Equality with the
    # independently counted regions verifies coverage of the whole half-plane.
    assert len(all_cells) == region_count
    return list(cells), region_count


class Formula:
    """Compact one-based DIMACS clauses."""
    def __init__(self):
        self.atoms = {}
        self.literals = array('i')
        self.ends = array('I', [0])

    def var(self, *key):
        if key not in self.atoms:
            self.atoms[key] = len(self.atoms) + 1
        return self.atoms[key]

    def add(self, *lits):
        self.literals.extend(lits)
        self.ends.append(len(self.literals))

    def row(self, k):
        return self.literals[self.ends[k-1]:self.ends[k]]

    def write(self, path):
        with path.open('w') as out:
            out.write(f'p cnf {len(self.atoms)} {len(self.ends)-1}\n')
            for k in range(1, len(self.ends)):
                out.write(' '.join(map(str, self.row(k))) + ' 0\n')


def sparse_signs(slot):
    """Read the short signed rows that occur in the Lean premise."""
    text = Path(__file__).with_name('SparseSwapCompletion.lean').read_text()
    name = 'firstRows' if slot == 4 else 'secondRows'
    start = text.index(f'def {name} : List Row := [')
    end = text.index('\n]', start)
    rows = {}
    for a,b,c,value in re.findall(r'⟨(\d+),(\d+),(\d+),(true|false)⟩', text[start:end]):
        key = int(a), int(b), int(c)
        assert 0 <= key[0] < key[1] < key[2] < 19 and key not in rows
        rows[key] = value == 'true'
    assert len(rows) == (31 if slot == 4 else 33)
    assert slot == 5 or all(1 not in key for key in rows)
    return rows


def stationary_formula(points, cells, count, selected=None):
    # An orientation-preserving chart has x=height+epsilon*along and
    # y=-along. For sufficiently small positive epsilon all opposite-side
    # labels come first. The prescribed seed heights and the along-edge
    # tie-break order the remaining labels, starting with both anchors.
    n = len(points) + count
    a, c = points[:2]
    dx, dy = c[0]-a[0], c[1]-a[1]
    seed_order = sorted(range(len(points)), key=lambda i: (determinant(a, c, points[i]),
                        dx*(points[i][0]-a[0]) + dy*(points[i][1]-a[1])))
    assert seed_order[:2] == [0, 1]
    cnf = Formula()

    def turn(i, j, k):
        sig = -1 if ((i > j) + (i > k) + (j > k)) % 2 else 1
        return sig * cnf.var('t', *sorted((i, j, k)))

    for i, j, k in combinations(range(n), 3):
        turn(i, j, k)
    for i, j, k in combinations(range(len(points)), 3):
        if selected is not None and (i,j,k) not in selected:
            continue
        sig = determinant(*(points[seed_order[v]] for v in (i, j, k)))
        assert selected is None or (sig > 0) == selected[i,j,k]
        cnf.add((1 if sig > 0 else -1) * turn(count+i, count+j, count+k))
    for i in range(count):
        cnf.add(-turn(count, count+1, i))
    for four in combinations(range(n), 4):
        packet = [turn(*t) for t in combinations(four, 3)]
        # For increasing abscissae the four triple signs have at most one change.
        for x, y, z in combinations(packet, 3):
            cnf.add(-x, y, -z)
            cnf.add(x, -y, z)

    def chain(s, length, i, j, k):
        return s*turn(i, j, k) if length == 3 else cnf.var('chain', s, length, i, j, k)

    for s in (1, -1):
        for i, j, k in combinations(range(n), 3):
            for length in range(3, 7):
                if j-i < length-2:
                    continue
                # A chain starts at i and ends through the ordered pair j,k.
                x = chain(s, length, i, j, k)
                cnf.add(-x, cnf.var('max', s, length, i, k))
                for l in range(k+1, n):
                    stop = -s*turn(j, k, l)
                    if length == 6:
                        cnf.add(-x, stop)
                    else:
                        cnf.add(-x, stop, chain(s, length+1, i, k, l))
    for i, k in combinations(range(n), 2):
        for length in (3, 4, 5, 6):
            other = 9-length
            if k-i >= max(length, other)-1:
                # A cup and a cap with the same endpoints lie strictly on
                # opposite sides of that chord. Their union has seven vertices.
                cnf.add(-cnf.var('max', 1, length, i, k), -cnf.var('max', -1, other, i, k))
    if cells is not None:
        index = [count+seed_order.index(i) for i in range(len(points))]
        for i in range(count):
            cnf.add(*(cnf.var('cell', i, m) for m in range(len(cells))))
            for k, (u, v) in enumerate(combinations(range(len(points)), 2)):
                x = turn(i, index[u], index[v])
                for m, sig in enumerate(cells):
                    cnf.add(-cnf.var('cell', i, m), -x if sig >> k & 1 else x)
    return cnf


def rup_replay(cnf, path):
    """Check the reachable unit-propagation deductions in a binary LRAT trace."""
    data = path.read_bytes()
    original = len(cnf.ends)-1
    starts, hints = array('I'), array('I')

    def integer(pos):
        val = shift = 0
        while pos < len(data) and shift < 35:
            b = data[pos]
            pos += 1
            val |= (b & 127) << shift
            if b < 128:
                assert val <= 0xffffffff and val != 1
                return (-1 if val & 1 else 1) * (val >> 1), pos
            shift += 7
        raise ValueError('Invalid LRAT integer')

    def entries(pos):
        while True:
            x, pos = integer(pos)
            if not x:
                break
            yield x

    def skip(pos):
        end = data.find(b'\0', pos)
        assert end >= pos
        return end+1

    pos, empty = 0, None
    while pos < len(data):
        op = data[pos]
        pos += 1
        if op == ord('d'):
            pos = skip(pos)
            continue
        assert op == ord('a')
        line, pos = integer(pos)
        assert line == original+len(starts)+1
        starts.append(pos)
        is_empty = data[pos] == 0
        pos = skip(pos)
        hints.append(pos)
        pos = skip(pos)
        if is_empty:
            empty = line
            break
    assert empty is not None
    used = bytearray(empty+1)
    used[empty] = 1
    for line in range(empty, original, -1):
        if used[line]:
            for h in entries(hints[line-original-1]):
                assert 0 < h < line
                used[h] = 1
    learned = {}
    rows = {}
    nvar = len(cnf.atoms)
    steps = reasons = 0
    for line in range(original+1, empty+1):
        if not used[line]:
            continue
        clause = tuple(entries(starts[line-original-1]))
        assert all(0 < abs(z) <= nvar for z in clause)
        learned[line] = clause
        values = {-z for z in clause}
        contradiction = any(-z in values for z in values)
        for h in entries(hints[line-original-1]):
            if contradiction:
                break
            if h <= original:
                if h not in rows:
                    rows[h] = tuple(cnf.row(h))
                reason = rows[h]
            else:
                reason = learned[h]
            unit = 0
            for z in reason:
                assert z not in values
                if -z not in values:
                    assert unit == 0 or unit == z
                    unit = z
            if unit == 0:
                contradiction = True
            else:
                values.add(unit)
            reasons += 1
        assert contradiction
        steps += 1
    assert not learned[empty]
    return steps, reasons


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--cells-only', action='store_true')
    parser.add_argument('--sparse', action='store_true',
                        help='use only the signed rows listed in SparseSwapCompletion.lean')
    parser.add_argument('--use-cells', action='store_true',
                        help='also impose the admissible coordinate-specific secant-cell signatures')
    parser.add_argument('--slot', choices=(4, 5), type=int, default=4,
                        help='zero-based position of the adjacent swap in the fixed seed')
    args = parser.parse_args()
    if args.sparse and (args.cells_only or args.use_cells):
        parser.error('sparse refutations use no cell assumptions')
    points = split_point(sixteen_points(False, False), args.slot)
    cells = None
    if args.use_cells or args.cells_only:
        cells, total = halfplane_cells(points)
        assert (len(cells), total) == (58, 170)
        print(f'Swap {args.slot}: {len(cells)} admissible cells among {total} opposite-side cells', flush=True)
    if args.cells_only:
        return
    root = Path(__file__).resolve().parents[2]
    if args.solver:
        solver = args.solver.resolve()
    else:
        version = (root/'.oma/formal-conjectures/lean-toolchain').read_text().strip()
        solver = root/'.oma/elan/toolchains'/version.replace('/', '--').replace(':', '---')/'bin/cadical'
    selected = sparse_signs(args.slot) if args.sparse else None
    cnf = stationary_formula(points, cells, 13, selected)
    if selected is not None:
        print(f'Using just {len(selected)} signed seed triples.', flush=True)
    with TemporaryDirectory() as tmp:
        formula, proof = Path(tmp)/'stationary.cnf', Path(tmp)/'stationary.blrat'
        cnf.write(formula)
        run = subprocess.run([solver, '-q', '-n', '--lrat', formula, proof],
                             capture_output=True, text=True, timeout=240)
        assert run.returncode == 20, run.stdout+run.stderr
        steps, reasons = rup_replay(cnf, proof)
    print(f'Swap {args.slot}, 13 opposite-side labels: verified {steps} deductions and {reasons} unit hints')


if __name__ == '__main__':
    main()
