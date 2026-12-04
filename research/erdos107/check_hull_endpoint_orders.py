"""Exact replay of abstract hull-endpoint obstructions on 31 angular labels.

The distinguished hull observer A lies outside the word. Thirteen old labels
precede endpoint C=13 and seventeen replacement-side labels follow it.
The files contain order data and do not assert straight-line realizability.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import json


def triples(hex_word):
    n = 31
    bits = int(hex_word, 16)
    assert bits.bit_length() <= comb(n, 3)
    return {triple: bool((bits >> i) & 1) for i, triple in enumerate(combinations(range(n), 3))}


def chirotope(signs):
    # Include A as label 31. The angular order about A is 0 through 30.
    n = 32
    orient = [[[False] * n for _ in range(n)] for _ in range(n)]
    for i, j, k in combinations(range(n), 3):
        sign = True if k == 31 else signs[i, j, k]
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            orient[a][b][c] = sign
            orient[b][a][c] = not sign
    for o, row in enumerate(orient):
        other = [i for i in range(n) if i != o]
        for a, b, c, d in combinations(other, 4):
            first = row[a][b] == row[c][d]
            second = row[a][c] != row[b][d]
            third = row[a][d] == row[b][c]
            assert not first == second == third


def check(word, swap):
    v = triples(word)
    forbidden = defaultdict(int)
    for four in combinations(range(31), 4):
        a, b, c, d = four
        packet = [v[t] for t in combinations(four, 3)]
        assert sum(x != y for x, y in zip(packet, packet[1:])) <= 1
        if packet[0] != packet[1] or packet[2] != packet[3]:
            forbidden[a, b, c] |= 1 << d

    suffix = range(14, 31)
    changed = (14 + swap, 15 + swap)
    assert all(v[13, i, j] == ((i, j) != changed) for i, j in combinations(suffix, 2))
    assert not any(all(v[t] for t in combinations(four, 3)) for four in combinations(suffix, 4)
                   if not set(changed) <= set(four))
    anchored = [p for p in combinations(range(13), 4)
                if all(v[t] for t in combinations((*p, 13), 3))]
    assert anchored

    # Enumerate each increasing convex subset once. A candidate extension is
    # removed as soon as a forbidden quartet with the prefix is completed.
    counts = Counter()
    def visit(prefix, candidates):
        size = len(prefix)
        counts[size] += 1
        assert size <= 6
        if size == 6:
            assert not all(v[t] for t in combinations(prefix, 3))
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            last = bit.bit_length() - 1
            remaining = candidates
            for i, j in combinations(prefix, 2):
                remaining &= ~forbidden[i, j, last]
            visit((*prefix, last), remaining)
    visit((), (1 << 31) - 1)
    assert counts[6]
    chirotope(v)
    return len(anchored), counts[6]


def bracket_circuit(word, vertices, rows):
    # In every real drawing A-B+C=0 for the three signed products from
    # one pivot and four other labels. The unique sign bounds each of
    # the other two products strictly in absolute value.
    sig = {t: 1 if x else -1 for t, x in triples(word).items()}
    def sign(t):
        parity = sum(i > j for i, j in combinations(t, 2))
        return sig[tuple(sorted(t))] * (-1)**parity
    assert len(vertices) == len(set(vertices)) == 9 and max(vertices) < 31
    balance = Counter()
    for row in rows:
        o, a, b, c, d = (vertices[i] for i in row[:5])
        big, small = row[5:]
        pairs = [((o,a,b), (o,c,d)), ((o,a,c), (o,b,d)), ((o,a,d), (o,b,c))]
        signs = [sign(x)*sign(y)*(-1 if k == 1 else 1) for k,(x,y) in enumerate(pairs)]
        assert 0 <= big < 3 and 0 <= small < 3 and big != small
        assert signs.count(signs[big]) == 1 and signs[small] != signs[big]
        for index, exponent in [(big, 1), (small, -1)]:
            for t in pairs[index]:
                balance[tuple(sorted(t))] += exponent
    assert len(rows) == 9 and not any(balance.values())


def main():
    records = json.loads(Path(__file__).with_name('hull_endpoint_orders.json').read_text())
    results = {}
    for pos, word in records['words'].items():
        k = int(pos)
        assert 2 <= k <= 13
        results[k] = check(word, k)
        bracket_circuit(word, records['circuit']['embeddings'][pos], records['circuit']['relations'])
    assert results[6] == (32, 5846)
    # Confirm that the rank certificate in the Lean file encodes the same
    # ordered triples as the independently supplied word for position 6.
    src = Path(__file__).with_name('HullEndpointSignWitness.lean').read_text()
    rows = src.split('private def data : Array Nat := #[', 1)[1].split(']', 1)[0]
    packed = [int(num.strip(), 16) for num in rows.split(',')]
    assert len(packed) == 31**2
    assert all(bool((packed[31*i+j] >> (7*k)) & 1) == value
               for (i, j, k), value in triples(records['words']['6']).items())
    print('Swap starts (one-based):', [k + 1 for k in sorted(results)])
    print('Position 7: 32 old five-cups, 5,846 inner hexagons, zero heptagons')
    print('Every table passes the five-label sign tests and violates a nine-label product inequality.')


if __name__ == '__main__':
    main()
