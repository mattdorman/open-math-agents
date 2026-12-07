"""Replay the eleven-label determinant-product obstruction with integer arithmetic."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re


def unpack(labels, packed_hex):
    triples = list(combinations(labels, 3))
    packed = bytes.fromhex(packed_hex)
    bits = int.from_bytes(packed, 'little')
    assert len(packed) == (len(triples) + 7) // 8 and bits.bit_length() <= len(triples)
    table = {}
    for i, (a, b, c) in enumerate(triples):
        positive = bool((bits >> i) & 1)
        table[a, b, c] = table[b, c, a] = table[c, a, b] = positive
        table[a, c, b] = table[c, b, a] = table[b, a, c] = not positive
    return table


def verify_table(labels, table):
    for o in labels:
        for a, b, c, d in combinations((i for i in labels if i != o), 4):
            first = table[o, a, b] == table[o, c, d]
            middle = table[o, a, c] != table[o, b, d]
            last = table[o, a, d] == table[o, b, c]
            assert 0 < first + middle + last < 3

    blocked = defaultdict(int)
    for i, j, k, l in combinations(labels, 4):
        a, b, c, d = table[i, j, k], table[i, j, l], table[i, k, l], table[j, k, l]
        assert (a, b, c, d) not in ((True, False, True, False), (False, True, False, True))
        if (a == b) != (c == d):
            blocked[i, j, k] |= 1 << l

    counts = Counter()

    def extend(chosen, remaining):
        counts[len(chosen)] += 1
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            j = bit.bit_length() - 1
            eligible = remaining
            for a, b in combinations(chosen, 2):
                eligible &= ~blocked[a, b, j]
            extend((*chosen, j), eligible)

    extend((), sum(1 << i for i in labels))
    assert max(counts) == 6
    return counts[6]


def prior_gadget(source):
    text = (source / 'NineBracketCut.lean').read_text()
    part = text.split('def rows : Fin 9 → Row := ![', 1)[1].split(']', 1)[0]
    matches = re.findall(r'⟨\((\d+,\d+,\d+)\),\((\d+,\d+,\d+)\),(false|true)⟩', part)
    assert len(matches) == 27
    terms = [(tuple(map(int, a.split(','))), tuple(map(int, b.split(','))), negative == 'true')
             for a, b, negative in matches]
    return [(terms[i], terms[i + 1]) for i in range(0, 27, 3)]


def prior_passes(nine, table, gadget):
    for left, right in gadget:
        def term(item):
            a, b, negative = item
            first = table[tuple(nine[i] for i in a)]
            second = table[tuple(nine[i] for i in b)]
            return (first == second) != negative
        if term(left) != term(right):
            return True
    return False


def key(a, b, c):
    return tuple(sorted((a, b, c)))


def deletion_check(local, potentials):
    """A potential strict on every allowed GP comparison excludes any balanced family.

    Its integer sums would strictly increase from the small column to the large
    one, while cancellation requires equal sums. This tests the bracket-product
    criterion on proper restrictions. Geometric realizability is a separate question.
    """
    assert len(potentials) == 11
    inequalities = 0
    for omit, values in enumerate(potentials):
        retained = [i for i in range(11) if i != omit]
        assert len(values) == 120 and all(type(x) is int and x >= 0 for x in values)
        height = dict(zip(combinations(retained, 3), values, strict=True))
        for o in retained:
            for a, b, c, d in combinations((i for i in retained if i != o), 4):
                groups = [((o, a, b), (o, c, d)), ((o, a, c), (o, b, d)), ((o, a, d), (o, b, c))]
                signs = [(local[u] == local[v]) != (k == 1) for k, (u, v) in enumerate(groups)]
                assert sum(signs) in (1, 2)
                largest = signs.index(sum(signs) == 1)
                sizes = [height[key(*u)] + height[key(*v)] for u, v in groups]
                for i in range(3):
                    if i != largest:
                        assert sizes[i] < sizes[largest]
                        inequalities += 1
    assert inequalities == 27_720


def new_cut(data, table, local, atoms):
    labels = data['minorLabels']
    rows = data['rows']
    assert len(rows) == len(set(map(tuple, rows))) == 30
    small, large = Counter(), Counter()
    parities = []
    demands = {}
    for o, a, b, c, d in rows:
        assert len({o, a, b, c, d}) == 5
        source = [(o, a, b), (o, c, d), (o, a, d), (o, b, c)]
        signs = [local[t] for t in source]
        assert sum(signs) % 2 == 0
        small.update([key(o, a, b), key(o, c, d)])
        large.update([key(o, a, c), key(o, b, d)])
        parity = sum(i > j for triple in source for i, j in combinations(triple, 2)) % 2
        parities.append({'triples': [list(key(*t)) for t in source], 'forbiddenXor': parity})
        for t in source:
            actual = tuple(sorted(labels[i] for i in t))
            demands[actual] = table[actual]
    assert small == large and sum(small.values()) == 60
    clause = []
    for t, bit in sorted(demands.items()):
        if t[-1] < 20:
            continue
        if t[:2] == (0, 1):
            assert not bit
        elif t[0] == 0 and t[1] >= 20:
            assert bit
        else:
            clause.append((-1 if bit else 1) * atoms[t])
    assert len(demands) == 90 and len(clause) == 76
    return {'labels': labels, 'relations': parities, 'clause': clause}


def main():
    folder = Path(__file__).resolve().parent
    args = ArgumentParser(description=__doc__)
    args.add_argument('--source', type=Path, default=folder, help='directory containing the existing 107 checkers')
    args.add_argument('--model', type=Path, help='also match the archived two-observer SAT output byte for byte')
    args.add_argument('--write-cut', type=Path, help='write the relabelable parity layout and the current DIMACS cut')
    option = args.parse_args()
    import sys
    sys.path.insert(0, str(option.source))
    from check_controls import determinant
    from check_wedge_two_insertions import insertion_atoms

    data = json.loads((folder / 'eleven_bracket_obstruction.json').read_bytes())
    labels = data['stationaryLabels']
    assert labels == [*range(19), *range(20, 33)]
    table = unpack(labels, data['stationarySignsLE'])
    frame = json.loads((option.source / 'flank_four_geometry.json').read_bytes())['points']
    for t in combinations(range(19), 3):
        assert table[t] == (determinant(*(frame[i] for i in t)) > 0)
    old = range(20, 33)
    assert all(not table[0, 1, z] for z in old)
    assert all(table[0, i, j] for i, j in combinations(old, 2))
    changed = {(r, z) for r in range(2, 19) for z in old if table[0, r, z] != table[1, r, z]}
    assert len(changed) == 16 and {z for _, z in changed} == {23, 31}
    sixes = verify_table(labels, table)

    atoms = insertion_atoms(20, 33)
    if option.model:
        raw = option.model.read_bytes()
        assert sha256(raw).hexdigest() == data['modelSHA256']
        status, bits = raw.decode().splitlines()
        assert status == '10' and len(bits) >= len(atoms)
        for t in combinations(labels, 3):
            if t[-1] >= 20 and t[:2] != (0, 1) and not (t[0] == 0 and t[1] >= 20):
                assert table[t] == (bits[atoms[t] - 1] == '1')

    prior = data['priorNineEmbeddings']
    assert len(prior) == len(set(map(tuple, prior))) == 384
    gadget = prior_gadget(option.source)
    for nine in prior:
        assert len(set(nine)) == len(nine) == 9 and set(nine) <= set(labels)
        assert prior_passes(nine, table, gadget)
    minor = data['minorLabels']
    assert sorted(set(minor)) == minor and len(minor) == 11
    local = unpack(range(11), data['minorSignsLE'])
    for i, j, k in combinations(range(11), 3):
        assert local[i, j, k] == table[minor[i], minor[j], minor[k]]
    cut = new_cut(data, table, local, atoms)
    deletion_check(local, data['deletionPotentials'])
    if option.write_cut:
        option.write_cut.write_text(json.dumps(cut, separators=(',', ':')) + '\n')
    print(f'The abstract 32-label table has {sixes:,} convex sixes and no seven. It passes all 384 earlier cuts.')
    print('Thirty strict product comparisons cancel on eleven labels. All 27,720 single-deletion inequalities pass.')


if __name__ == '__main__':
    main()
