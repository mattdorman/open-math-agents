"""Recompute the seven-color split certificate from the mixed-turn rules."""

from functools import cache
from itertools import product
from pathlib import Path


SIGNS = tuple(product((False, True), repeat=2))
ZERO_ORDER = (0,) * 7
ANCHORS = 15


@cache
def optimum(up, down):
    best = 1
    cuts = []
    for ul, dl, ur, dr in product(range(1, up+1), range(1, down+1),
                                  range(1, up+1), range(1, down+1)):
        if ul + dl >= up + down or ur + dr >= up + down:
            continue
        for s, t in SIGNS:
            if (ul if s else 1) + (ur if t else 1) > up:
                continue
            if (1 if s else dl) + (1 if t else dr) > down:
                continue
            if (ul if s else dl) + (ur if t else dr) > 6:
                continue
            n = optimum(ul, dl)[0] + optimum(ur, dr)[0]
            if n > best:
                best = n
                cuts = []
            if n == best:
                cuts.append((ul, dl, ur, dr, s, t))
    return best, tuple(cuts)


def requirements():
    triples = [(0, 1, i) for i in (2, 3, 4, 5)] + [(1, 0, 6), (0, 2, 3), (1, 3, 2)]
    for endpoint, twin in product((0, 1), (2, 3)):
        triples.extend([(endpoint, 4, twin), (endpoint, twin, 5)])
    table = [[0]*7 for _ in range(7)]
    for i, j, k in triples:
        table[i][j] |= 1 << k
        table[j][k] |= 1 << i
        table[k][i] |= 1 << j
    return triples, table


RULES, POSITIVE = requirements()


def child_rows(rows, here, other, sign):
    result = []
    for i in range(7):
        added = sum(1 << j for j in range(7)
                    if other & (POSITIVE[i][j] if sign else POSITIVE[j][i]))
        result.append((rows[i] | added) & here if here & (1 << i) else 0)
    return tuple(result)


def mutual(rows):
    return any(rows[i] >> j & rows[j] >> i & 1 for i, j in product(range(7), repeat=2))


@cache
def partitions(mask):
    return tuple((l, r) for l in range(1,128) for r in range(1,128)
                 if l | r == mask and not (l & r & ANCHORS))


@cache
def choices(mask, rows, s, t):
    result = []
    for left, right in partitions(mask):
        if any(right >> i & 1 and rows[i] & left for i in range(7)):
            continue
        a = child_rows(rows, left, right, s)
        b = child_rows(rows, right, left, t)
        if not mutual(a) and not mutual(b):
            result.append((left, a, right, b))
    return tuple(result)


def failed_states():
    failed = set()

    @cache
    def possible(up, down, mask, rows):
        n, cuts = optimum(up, down)
        occupied = mask.bit_count()
        if n < occupied or mask < 16 and n != occupied:
            return False
        if not any(all(mask >> i & 1 for i in triple) for triple in RULES):
            return True
        for ul, dl, ur, dr, s, t in cuts:
            for left, a, right, b in choices(mask, rows, s, t):
                if possible(ul, dl, left, a) and possible(ur, dr, right, b):
                    return True
        failed.add((up, down, mask, rows))
        return False

    assert not possible(6, 6, 127, ZERO_ORDER)
    return failed


def witness_rows(mask, rows, s, t, index):
    successors = []
    hints = []
    for left, right in partitions(mask):
        for i, j in product(range(7), repeat=2):
            if right >> i & 1 and left >> j & 1 and rows[i] >> j & 1:
                hint = 7*i + j
                break
        else:
            a = child_rows(rows, left, right, s)
            b = child_rows(rows, right, left, t)
            for i, j in product(range(7), repeat=2):
                if a[i] >> j & a[j] >> i & 1:
                    hint = 49 + 7*i + j
                    break
                if b[i] >> j & b[j] >> i & 1:
                    hint = 98 + 7*i + j
                    break
            else:
                hint = 147 + len(successors)
                successors.append((index[left, a], index[right, b]))
        hints.append(hint)
    return successors, int.from_bytes(bytes(hints), 'little')


def lean_list(values):
    return '[' + ','.join(map(str, values)) + ']'


def numeric_section():
    failed = failed_states()
    shapes = sorted({(m, r) for u, d, m, r in failed})
    children = {(m,r) for parent,rows in shapes for s,t in SIGNS
                for left,a,right,b in choices(parent,rows,s,t) for m,r in [(left,a),(right,b)]}
    catalog = shapes + sorted(children - set(shapes))
    assert (len(failed), len(shapes), len(catalog)) == (527, 45, 66)
    index = {key: i for i, key in enumerate(catalog)}
    flags = [sum(1 << (7*u+d) for u,d,mm,rr in failed if m == mm and r == rr) for m,r in catalog]
    lines = ['private abbrev Key := Fin 66', 'private def catalog : Array State := #[']
    lines += ['  ⟨' + str(m) + ',' + lean_list(r) + '⟩' + (',' if i+1<len(catalog) else ']')
              for i, (m,r) in enumerate(catalog)]
    lines += ['', 'private def shape (i : Key) : State := catalog[i.val]?.getD default',
              'private def flags : Array ℕ := #'+lean_list(flags),
              'private def successors : ℕ → Bool → Bool → List (Key × Key)']
    hints = []
    cases = alternatives = 0
    for i, (mask, rows) in enumerate(shapes):
        for s, t in SIGNS:
            result, packed = witness_rows(mask, rows, s, t, index)
            key = f'  | {i}, {str(s).lower()}, {str(t).lower()} => '
            if result:
                lines.append(key + lean_list(f'({a},{b})' for a,b in result))
            hints.append(key + str(packed))
            alternatives += len(result)
            cases += len(partitions(mask))
    lines += ['  | _, _, _ => []', '',
              '/-- Each byte supplies either a contradicted pair of colors or the index of',
              'a surviving mask split in the successor list. -/',
              'private def hints : ℕ → Bool → Bool → ℕ', *hints, '  | _, _, _ => 0']
    assert (cases, alternatives) == (29016, 904)
    return '\n'.join(lines)


if __name__ == '__main__':
    source = Path(__file__).with_name('MarkedSplitAudit.lean').read_text()
    start = source.index('private abbrev Key')
    end = source.index('private def supportMasks', start)
    assert source[start:end].strip() == numeric_section()
    print('Reproduced 527 excluded budget states, 29,016 mask and sign cases, and 904 admissible outcomes.')
