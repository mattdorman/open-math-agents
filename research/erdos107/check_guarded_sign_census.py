"""Count the sign profiles in the fourteen-triangle seed family using exact integer masks."""
from itertools import combinations
import json
from pathlib import Path

from check_controls import determinant


def main():
    folder = Path(__file__).resolve().parent
    samples = json.loads((folder / 'guarded_seed_realizations.json').read_bytes())
    free = [tuple(t) for t in samples['free']]
    assert len(free) == len(set(free)) == 14
    reference = json.loads((folder / 'seed_family_ranked.json').read_bytes())['points'][:19]
    count = 1 << len(free)
    all_words = (1 << count) - 1
    switches = [sum(1 << m for m in range(count) if m >> j & 1) for j in range(14)]
    positive = {}
    for a, b, c in combinations(range(19), 3):
        det = determinant(reference[a], reference[b], reference[c])
        assert det
        bits = all_words if det > 0 else 0
        if (a, b, c) in free:
            bits ^= switches[free.index((a, b, c))]
        for t in ((a,b,c), (b,c,a), (c,a,b)):
            positive[t] = bits
        for t in ((a,c,b), (c,b,a), (b,a,c)):
            positive[t] = all_words ^ bits

    valid = all_words
    convex_four = {}
    for q in combinations(range(19), 4):
        a, b, c, d = [positive[t] for t in combinations(q, 3)]
        # A positive product characterizes convexity of four ordinary points.
        convex_four[q] = all_words ^ a ^ b ^ c ^ d
        valid &= ~((a & ~b & c & ~d) | (~a & b & ~c & d))
    assert valid.bit_count() == 12288
    for origin in range(19):
        for a, b, c, d in combinations([i for i in range(19) if i != origin], 4):
            x = positive[origin,a,b] ^ positive[origin,c,d]
            y = positive[origin,a,c] ^ positive[origin,b,d]
            z = positive[origin,a,d] ^ positive[origin,b,c]
            valid &= ~((x ^ y) & ~(x ^ z))
    edges = [(0,1), (1,2), (2,6), (3,9), (4,13), (8,9), (10,11), (11,12), (12,13)]
    graph = all_words
    for i, j in edges:
        graph &= ~(switches[i] & switches[j])
    assert graph == valid and valid.bit_count() == 2080

    has_seven = 0
    for seven in combinations(range(19), 7):
        possible = valid
        for q in combinations(seven, 4):
            possible &= convex_four[q]
            if not possible:
                break
        has_seven |= possible
    avoided = valid & ~has_seven
    inactive = valid
    for j in (0,10,11,12,13):
        inactive &= ~switches[j]
    assert avoided == inactive and has_seven.bit_count() == 1880
    indices = {m for m in range(count) if avoided >> m & 1}
    assert len(indices) == 200
    assert indices == {r['word'] for r in samples['realizations']}
    print('Of 16,384 binary profiles, 2,080 pass the four- and five-point sign constraints.')
    print('Exactly 200 of these profiles have no seed heptagon. All 200 are present in the coordinate controls.')


if __name__ == '__main__':
    main()
