"""Replay a compact finite certificate using only Python standard-library integer arithmetic."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys

def determinant(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

def execute(path):
    artifact = json.loads(Path(path).read_text())
    rows = artifact['cnf'].splitlines()
    header = rows[0].split()
    assert header[:3] == ['p', 'cnf', '496'] and int(header[3]) == len(rows) - 1
    artifact['clauses'] = []
    for line in rows[1:]:
        row = list(map(int, line.split()))
        assert row[-1] == 0
        artifact['clauses'].append(row[:-1])
    artifact['proof'] = []
    for number, line in enumerate(artifact['lrat'].splitlines(), len(rows)):
        record = list(map(int, line.split()))
        assert record[0] == number and record[-1] == 0
        split = record.index(0, 1)
        artifact['proof'].append((record[1:split], record[split + 1:-1]))
    points = artifact['points']
    n = len(points)
    assert n == 32
    sign = {}
    for i, j, k in combinations(range(n), 3):
        D = determinant(points[i], points[j], points[k])
        assert D != 0
        for tri in [(i, j, k), (j, k, i), (k, i, j)]:
            sign[tri] = 1 if D > 0 else -1
        for tri in [(j, i, k), (i, k, j), (k, j, i)]:
            sign[tri] = -1 if D > 0 else 1
    variable = [None, *combinations(range(n), 2)]
    clauses = [None]
    counts = [0, 0]
    for row in artifact['clauses']:
        assert all((0 < abs(lit) < len(variable) for lit in row))
        assignment = {}
        for lit in row:
            i, j = variable[abs(lit)]
            assert (i, j) not in assignment
            assignment[i, j] = -1 if lit > 0 else 1
            assignment[j, i] = -assignment[i, j]
        if len(row) == 3:
            pairs = [set(variable[abs(lit)]) for lit in row]
            anchor, = set.intersection(*pairs)
            i, j, k = sorted(set.union(*pairs) - {anchor})
            terms = (sign[anchor, i, j] * assignment[anchor, k], -sign[anchor, i, k] * assignment[anchor, j], sign[anchor, j, k] * assignment[anchor, i])
            assert len(set(terms)) == 1
            counts[0] += 1
        else:
            assert len(row) == 15
            ids = {i for pair in assignment for i in pair}
            assert len(ids) == 6
            order = sorted(ids, key=lambda i: -sum((assignment[i, j] > 0 for j in ids if j != i)))
            assert all((assignment[i, j] > 0 for i, j in combinations(order, 2)))
            assert all((sign[t] > 0 for t in combinations(order, 3)))
            counts[1] += 1
        clauses.append(row)
    initial = len(clauses) - 1
    assert artifact['proof'] and artifact['proof'][-1][0] == []
    for row, hints in artifact['proof']:
        assert list(dict.fromkeys(row)) == row and (not any((-lit in row for lit in row)))
        assert all((0 < abs(lit) < len(variable) for lit in row))
        values = {abs(lit): lit < 0 for lit in row}
        assert hints
        for k, h in enumerate(hints):
            assert 0 < h < len(clauses)
            uns = []
            for lit in clauses[h]:
                if abs(lit) not in values:
                    uns.append(lit)
                else:
                    assert values[abs(lit)] != (lit > 0)
            if k + 1 == len(hints):
                assert not uns
            else:
                assert len(uns) == 1
                lit = uns[0]
                values[abs(lit)] = lit > 0
        clauses.append(row)
    forbidden = {q for q in combinations(range(n), 4) if sign[q[0], q[1], q[2]] * sign[q[0], q[1], q[3]] * sign[q[0], q[2], q[3]] * sign[q[1], q[2], q[3]] < 0}
    rows = [0] * 8

    def extend(chosen, lo):
        rows[len(chosen)] += 1
        if len(chosen) == 7:
            return
        triples = list(combinations(chosen, 3))
        for v in range(lo, n):
            if all(((*t, v) not in forbidden for t in triples)):
                extend((*chosen, v), v + 1)
    extend((), 0)
    assert rows[-1] == 0 and rows[-2] > 0
    print(json.dumps(dict(points=n, convex_counts=rows, radial_rows=counts[0], heptagon_rows=counts[1], rup_steps=len(clauses) - 1 - initial, artifact_sha256=sha256(Path(path).read_bytes()).hexdigest())))
if __name__ == '__main__':
    execute(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('mutation_saturation.json'))
