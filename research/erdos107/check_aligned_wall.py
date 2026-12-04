"""Replay the sharp common-order threshold at a supporting edge.

The 16-point witness comes from an actual 32-point wall. For 17 points the
Boolean test checks a special case of Baek's four-cap theorem, reflected
vertically. Generate a refutation with the Lean toolchain's CaDiCaL and
independently verify the unit-propagation deductions leading to the empty
clause. No solver output is needed to verify the 16-point witness.
"""

from itertools import combinations
from math import comb
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from check_controls import determinant


def variables(n):
    return {triple: i for i, triple in enumerate(combinations(range(n), 3), 1)}


def constraints(n, variable):
    for four in combinations(range(n), 4):
        packet = [variable[t] for t in combinations(four, 3)]
        # The four x-ordered triple signs have at most one change.
        for a, b, c in combinations(packet, 3):
            yield (-a, b, -c)
            yield (a, -b, c)
        # Two consecutive positive turns would form a four-cup.
        yield (-packet[0], -packet[-1])
    for seven in combinations(range(n), 7):
        # Seven vertices of a cap already form a heptagon.
        yield tuple(variable[seven[k:k+3]] for k in range(5))
        # A six-cap and a point below its chord, between its endpoints,
        # form a heptagon. The point below is one of the five inner labels.
        for j in range(1, 6):
            cap = seven[:j] + seven[j+1:]
            yield (*(variable[cap[k:k+3]] for k in range(4)), -variable[seven[0], seven[j], seven[-1]])


def check_sixteen(directory):
    base = json.loads((directory / 'mutation_saturation.json').read_text())
    pts = base['points']
    a, b, c = [base['source_labels'].index(i) for i in (9, 11, 12)]

    def turn(i, j, k):
        return determinant(pts[i], pts[j], pts[k])

    side = [i for i in range(len(pts)) if i not in (a, b, c) and turn(c, a, i) > 0]
    order = sorted(side, key=lambda j: sum(turn(c, i, j) > 0 for i in side))
    assert len(order) == 16
    assert all(turn(c, i, j) > 0 and turn(a, i, j) > 0 for i, j in combinations(order, 2))
    var = variables(16)
    evaluation = {}
    for (i, j, k), v in var.items():
        value = turn(order[i], order[j], order[k])
        assert value != 0
        evaluation[v] = value > 0
    assert all(any(evaluation[abs(lit)] == (lit > 0) for lit in row) for row in constraints(16, var))
    return [base['source_labels'][i] for i in order]


def check_resolution(rows, proof):
    # Only clauses used in the final contradiction need to be checked.
    original_count = len(rows)
    learned = {}
    end = None
    with proof.open() as stream:
        for line in stream:
            fields = line.split()
            if fields[1] == 'd':
                continue
            rec = list(map(int, fields))
            index = rec[0]
            split = rec.index(0, 1)
            assert index > original_count and index not in learned and rec[-1] == 0
            learned[index] = (rec[1:split], rec[split+1:-1])
            if split == 1:
                end = index
                break
    assert end is not None
    needed = set()
    stack = [end]
    while stack:
        index = stack.pop()
        if index <= original_count or index in needed:
            continue
        needed.add(index)
        _, hints = learned[index]
        assert hints and all(0 < j < index for j in hints)
        stack.extend(hints)
    for index in sorted(needed):
        clause, hints = learned[index]
        values = {-lit for lit in clause}
        assert len(values) == len(clause) and not any(-lit in values for lit in values)
        for j, hint in enumerate(hints):
            reason = rows[hint-1] if hint <= original_count else learned[hint][0]
            assert not any(lit in values for lit in reason)
            open_literals = [lit for lit in reason if -lit not in values]
            if j == len(hints)-1:
                assert not open_literals
            else:
                unit, = open_literals
                values.add(unit)
    return len(needed)


def check_seventeen(solver):
    variable = variables(17)
    rows = list(constraints(17, variable))
    assert len(rows) == 9 * comb(17, 4) + 6 * comb(17, 7)
    with TemporaryDirectory() as temp:
        path = Path(temp) / 'ordered.cnf'
        proof = Path(temp) / 'ordered.lrat'
        with path.open('w') as stream:
            stream.write(f'p cnf {len(variable)} {len(rows)}\n')
            for row in rows:
                stream.write(' '.join(map(str, row)) + ' 0\n')
        result = subprocess.run([solver, '-q', '-n', '--lrat', '--no-binary', str(path), str(proof)],
                                capture_output=True, text=True, timeout=120)
        assert result.returncode == 20, result.stderr
        return len(rows), check_resolution(rows, proof)


def main():
    directory = Path(__file__).resolve().parent
    print('16 aligned side points:', check_sixteen(directory))
    solver = sys.argv[1] if len(sys.argv) > 1 else which('cadical')
    if solver is None:
        toolchain = (directory.parents[1] / '.oma/formal-conjectures/lean-toolchain').read_text().strip()
        slug = toolchain.replace('/', '--').replace(':', '---')
        solver = directory.parents[1] / '.oma/elan/toolchains' / slug / 'bin/cadical'
    rows, steps = check_seventeen(solver)
    print(f'17 aligned points: verified contradiction from {rows} input clauses in {steps} deductions')


if __name__ == '__main__':
    main()
