"""Regenerate the kernel certificate for a cap shared by both angular dropouts."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from build_angular_seventeen import trace_core
from check_aligned_wall import check_resolution


def source_clauses():
    variables = {}
    rules, rows = [], []
    slots = tuple(range(2, 14))

    def var(code):
        if code not in variables:
            variables[code] = len(variables) + 1
        return variables[code]

    def index(kind, a, b, c):
        return ((kind * 17 + a) * 17 + b) * 17 + c

    def red(a, b, c):
        return var(index(0, a, b, c))

    def cap(k, a, b, c):
        return -red(a, b, c) if k == 0 else var(index(k, a, b, c))

    def add(rule, *row):
        rules.append(rule)
        rows.append(row)

    marks = [var(index(4, 0, 0, i)) for i in range(16)]
    add((0,), *(marks[i] for i in slots))
    for i, j in combinations(slots, 2):
        add((1, i, j), -marks[i], -marks[j])
    for s in slots:
        for i in range(s):
            add((2, s, i), -marks[s], -red(i, s, s + 1))
        for i in range(s + 2, 17):
            add((3, s, i), -marks[s], red(s, s + 1, i))

    for a, b, c, d in combinations(range(17), 4):
        four = (a, b, c, d)
        add((4, *four), -red(a, b, c), -red(b, c, d),
            *(marks[s] for s in slots if s in four and s + 1 in four))
        for k in range(4):
            if b - a < k + 1:
                continue
            base = (-cap(k, a, b, c), red(b, c, d))
            if k == 3:
                add((5, *four), *base)
            else:
                add((6, k, *four), *base, cap(k + 1, a, c, d))

    for a, b, c in combinations(range(17), 3):
        if b - a >= 4:
            for m in range(a + 1, c):
                add((7, a, b, c, m), -cap(3, a, b, c), -red(a, m, c))
        if b - a >= 3:
            for i, j in combinations(range(a + 1, c), 2):
                four = (a, i, j, c)
                if any(s in four and s + 1 in four for s in slots):
                    add((8, a, b, c, i, j), -cap(2, a, b, c),
                        -red(a, i, j), -red(i, j, c))

    for six in combinations(range(17), 6):
        if any(s not in six and s + 1 not in six for s in slots):
            add((9, *six), *(red(*six[k:k + 3]) for k in range(4)),
                *(marks[s] for s in slots if s in six or s + 1 in six))
    return variables, rules, rows


def certificate(solver):
    variables, rules, rows = source_clauses()
    selected = list(range(len(rows)))
    with TemporaryDirectory() as temp:
        cnf, proof = (Path(temp) / name for name in ('formula.cnf', 'proof.lrat'))
        for round_number in range(4):
            current = [rows[i] for i in selected]
            with cnf.open('w') as stream:
                print('p cnf', len(variables), len(current), file=stream)
                for clause in current:
                    print(*clause, 0, file=stream)
            result = subprocess.run([solver, '-q', '-n', '--lrat', '--no-binary', cnf, proof],
                                    capture_output=True, text=True, timeout=180)
            assert result.returncode == 20, result.stdout[-500:] + result.stderr[-500:]
            sources, deductions = trace_core(proof, len(current))
            if round_number == 3:
                assert check_resolution(current, proof) == len(deductions)
            selected = [selected[i - 1] for i in sources]

    clause_ids = {old: new for new, old in enumerate([*sources, *(i for i, _, _ in deductions)])}
    codes = {v: k for k, v in variables.items()}
    data = bytearray(b'CS6\x01')

    def uint(value):
        assert value >= 0
        while value >= 128:
            data.append(128 + value % 128)
            value //= 128
        data.append(value)

    def sequence(values):
        uint(len(values))
        for n in values:
            uint(n)

    uint(len(selected))
    uint(len(deductions))
    for i in selected:
        sequence(rules[i])
    for _, clause, hints in deductions:
        sequence([2 * codes[abs(lit)] + (lit < 0) for lit in clause])
        sequence([clause_ids[h] for h in hints])
    print(f'{len(selected):,} interpreted sources and {len(deductions):,} replayed deductions.')
    return bytes(data)


def main():
    folder = Path(__file__).resolve().parent
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    solver = args.solver
    if solver is None:
        pin = (folder.parents[1] / '.oma/formal-conjectures/lean-toolchain').read_text().strip()
        solver = folder.parents[1] / '.oma/elan/toolchains' / pin.replace('/', '--').replace(':', '---') / 'bin/cadical'
    data = certificate(solver)
    if args.output is None:
        assert data == (folder / 'common_six_cap.rup').read_bytes()
        print(f'Reproduced all {len(data):,} certificate bytes.')
    else:
        args.output.write_bytes(data)


if __name__ == '__main__':
    main()
