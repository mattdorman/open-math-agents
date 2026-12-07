"""Independently replay RUP1 deductions and regenerate their canonical LRAT proof."""

from array import array
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from packed_rup import additions


def check_packed_proof(rows, packed):
    """Keep the clauses needed by later deductions. Hints live for one deduction."""
    original = len(rows)
    database = [None, *rows]
    empty = False
    for i, clause, hints in additions(packed):
        assert i == len(database) and hints and not empty
        values = {-v for v in clause}
        assert not any(-v in values for v in values)
        for j, hint in enumerate(hints):
            assert 0 < hint < i
            reason = database[hint]
            assert not any(v in values for v in reason)
            rest = [v for v in reason if -v not in values]
            if j + 1 == len(hints):
                assert not rest
            else:
                unit, = rest
                values.add(unit)
        database.append(clause)
        empty = not clause
    assert empty
    return len(database) - original - 1


def parse_addition(stream, position, expected):
    stream.seek(position)
    row = [int(x) for x in stream.readline().split()]
    assert row[0] == expected and row[-1] == 0
    split = row.index(0, 1)
    return row[1:split], row[split+1:-1]


def reachable_steps(trace, n):
    """Renumber the ancestors of the solver's empty clause in increasing ID order."""
    offsets = array('q', [-1]) * (n + 1)
    with trace.open('rb') as stream:
        while True:
            position = stream.tell()
            line = stream.readline()
            if not line:
                raise ValueError('Solver trace has no empty clause')
            idx, first, _ = line.split(maxsplit=2)
            if first == b'd':
                continue
            i = int(idx)
            assert i > n
            if i >= len(offsets):
                offsets.extend([-1] * (i - len(offsets) + 1))
            offsets[i] = position
            if first == b'0':
                break
        empty = i
        needed = bytearray(empty + 1)
        needed[empty] = 1
        for i in range(empty, n, -1):
            if needed[i]:
                assert offsets[i] >= 0
                _, hints = parse_addition(stream, offsets[i], i)
                for h in hints:
                    assert 0 < h < i
                    needed[h] = 1
        numbered = array('I', [0]) * (empty + 1)
        following = n
        for i in range(n + 1, empty + 1):
            if needed[i]:
                following += 1
                numbered[i] = following
                clause, hints = parse_addition(stream, offsets[i], i)
                yield following, clause, [h if h <= n else numbered[h] for h in hints]


def regenerate(folder, cnf, n, packed, expected_digest):
    root = folder.parents[1]
    version = (root / '.oma/formal-conjectures/lean-toolchain').read_text().strip()
    solver = root / '.oma/elan/toolchains' / version.replace('/', '--').replace(':', '---') / 'bin/cadical'
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        source, trace = work / 'input.cnf', work / 'rebuild.lrat'
        source.write_text(cnf)
        result = subprocess.run([solver, '-q', '-n', '--lrat', '--no-binary', source, trace],
                                capture_output=True, timeout=600)
        assert result.returncode == 20, result.stderr.decode()[:200]
        count = 0
        digest = sha256()
        for stored, rebuilt in zip_longest(additions(packed), reachable_steps(trace, n)):
            assert stored is not None and stored == rebuilt
            i, clause, hints = rebuilt
            line = ' '.join(map(str, [i, *clause, 0, *hints, 0])) + '\n'
            digest.update(line.encode())
            count += 1
        assert digest.hexdigest() == expected_digest
        print(f'The pinned solver reproduces all {count:,} deductions in canonical text order.')
