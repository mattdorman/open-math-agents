"""Check integer witnesses for the full avoiding family, including unlabeled order types."""

from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json

from check_controls import determinant
from check_seed_family_controls import turn

DIGEST = '9b46e12a8eebaa4b5c78cd42289f9705552317ca1f5d48953dd7d1d8e1111a97'
EDGES = ((0,1), (1,2), (2,6), (3,9), (4,13), (8,9), (10,11), (11,12), (12,13))
TRIGGERS = (0,10,11,12,13)
TRIPLES = tuple(combinations(range(19), 3))
SEVEN = (3,6,7,23,29,31,19)


def signs(points):
    rows = [[0]*len(points) for _ in points]
    for a, b, c in combinations(range(len(points)), 3):
        value = determinant(points[a], points[b], points[c])
        assert value, (a, b, c)
        if value < 0:
            b, c = c, b
        rows[a][b] |= 1 << c
        rows[b][c] |= 1 << a
        rows[c][a] |= 1 << b
    return rows


def canonical(rows):
    """Minimum sorted triple word over all hull roots and both orientations.

    At a hull vertex all other rays fit in an open semicircle, where their
    signs give a unique linear order. The transitivity test identifies
    these roots. Any relabeling carries the set of enumerated words to
    itself, and a reflection exchanges the two choices of orientation.
    Conversely, equal words supply a sign-preserving or reversing bijection.
    """
    n = len(rows)
    full = (1 << n)-1
    words = []
    for root in range(n):
        others = [i for i in range(n) if i != root]
        for mirror in (False, True):
            def positive(a, b):
                return rows[b][a] if mirror else rows[a][b]

            order = sorted(others, key=lambda j: (positive(j, root) & full).bit_count())
            if not all(positive(root, a) & (1 << b) for a, b in combinations(order, 2)):
                continue
            names = [root, *order]
            words.append(bytes((positive(names[a], names[b]) >> names[c]) & 1
                               for a, b, c in TRIPLES))
    assert words
    return min(words)


def old_points():
    offsets = [(1,116), (3,96), (4,65), (5,78), (11,122), (10,107), (7,64),
               (9,82), (12,79), (13,81), (6,-23), (8,-101), (2,-56)]
    return [(3*10**15*k+d, 10**15*k) for k, d in offsets]


def run(directory):
    raw = (directory/'guarded_seed_realizations.json').read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    data = json.loads(raw)
    points = json.loads((directory/'zero_crossing_thirteen.json').read_text())['points'][:19]
    factor = gcd(*(abs(v) for p in points for v in p))
    base = [(x // factor, y // factor) for x, y in points]
    guards = [tuple(t) for t in data['free']]
    assert len(guards) == len(set(guards)) == 14
    base_sign = {t: turn(base, *t) > 0 for t in TRIPLES}
    bits = {t: 1 << j for j, t in enumerate(guards)}
    codes = {n for n in range(1 << 14)
             if not any(n & (1 << t) for t in TRIGGERS)
             and not any((n & (1 << a)) and (n & (1 << b)) for a, b in EDGES)}
    observed = [item['word'] for item in data['realizations']]
    assert observed == sorted(codes) and len(observed) == 200

    # These quartets use only frozen triple signs, even before imposing the
    # graph restrictions on the nine nontrigger bits.
    variable = {t for i, t in enumerate(guards) if i not in TRIGGERS}
    blockers = {q for q in combinations(range(19), 4)
                if all(t not in variable for t in combinations(q, 3))
                and sum(base_sign[t] for t in combinations(q, 3)) % 2}
    assert len(blockers) == 1522
    assert all(any(q in blockers for q in combinations(s, 4)) for s in combinations(range(19), 7))

    canonical_words = set()
    old = old_points()
    for item in data['realizations']:
        code = item['word']
        seed = list(base)
        moved = set()
        for i, dx, dy in item['delta']:
            assert 0 <= i < 19 and i not in moved
            moved.add(i)
            x, y = base[i]
            seed[i] = (x+dx, y+dy)
        rows = signs(seed)
        for a, b, c in TRIPLES:
            flipped = bool(bits.get((a, b, c), 0) & code)
            assert bool(rows[a][b] & (1 << c)) == (base_sign[a,b,c] ^ flipped)
        key = canonical(rows)
        assert key not in canonical_words
        canonical_words.add(key)

        cloud = seed + old
        combined = signs(cloud)
        assert all(combined[0][1] & (1 << i) for i in range(2, 19))
        assert not any(combined[0][1] & (1 << i) for i in range(19, 32))
        assert all(combined[0][a] & (1 << b) for a, b in combinations(range(19, 32), 2))
        crossed = {(r,z) for r in range(2, 19) for z in range(19, 32)
                   if bool(combined[r][z] & 1) != bool(combined[r][z] & 2)}
        assert crossed == {(2,29),(2,30),(2,31)}
        assert all(combined[a][b] & (1 << c) for a, b, c in combinations(SEVEN, 3))
    assert len(canonical_words) == 200
    print('200 exact general-position seeds represent 200 distinct unlabeled order types, including reflections.')
    print('1,522 common nonconvex quartets cover every seven-subset in every seed.')
    print('The same 13 opposite points give three crossings and one common cyclic heptagon in all 200 extensions.')


if __name__ == '__main__':
    run(Path(__file__).resolve().parent)
