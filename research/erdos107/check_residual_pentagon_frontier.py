"""Replay the anchored pentagon frontier directly on the 48 integer residual seeds."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json

from check_guarded_seed_realizations import DIGEST, signs


FRONT = ((2, 3, 4), (4, 6, 7), (8, 9, 10), (12, 13, 14))


def residual_seeds(directory):
    raw = (directory / 'guarded_seed_realizations.json').read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    rows = json.loads(raw)['realizations']
    rows = [row for row in rows if not any(row['word'] & (1 << i) for i in (6, 8, 9))]
    assert len(rows) == len({row['word'] for row in rows}) == 48
    seed = json.loads((directory / 'zero_crossing_thirteen.json').read_text())['points'][:19]
    factor = gcd(*(abs(x) for p in seed for x in p))
    base = [(x // factor, y // factor) for x, y in seed]
    for row in rows:
        points = list(base)
        for i, dx, dy in row['delta']:
            x, y = points[i]
            points[i] = (x + dx, y + dy)
        yield row['word'], points


def supported_chains(turns):
    return [q for q in combinations(range(2, 19), 3)
            if all(turns[a][b] & (1 << c) for a, b, c in combinations((0, 1, *q), 3))]


def dominates(turns, a, b):
    def earlier(anchor, i, j):
        return i == j or bool(turns[anchor][i] & (1 << j))
    return earlier(0, a[-1], b[-1]) and earlier(1, b[0], a[0])


def run(directory):
    hist = Counter()
    for _, points in residual_seeds(directory):
        turns = signs(points)
        chains = supported_chains(turns)
        assert all(q in chains for q in FRONT)
        assert all(any(dominates(turns, f, q) for f in FRONT) for q in chains)
        assert all(f == q or not dominates(turns, q, f) for f in FRONT for q in chains)
        hist[len(chains)] += 1
    assert dict(hist) == {218: 1, 219: 5, 220: 11, 221: 14, 222: 11, 223: 5, 224: 1}
    print('Checked 680 flank triples in each of 48 integer order types.')
    print('All four maximal chains:', FRONT)
    print('Positive chains per seed and number of seeds:', sorted(hist.items()))


if __name__ == '__main__':
    run(Path(__file__).resolve().parent)
