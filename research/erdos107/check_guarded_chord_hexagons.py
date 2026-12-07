"""Count hexagons supported by the anchor chord in the 200 checked integer seeds."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json

from check_guarded_seed_realizations import DIGEST, EDGES, TRIGGERS, signs


def anchored_hexagon(points, turns, flanks):
    labels = sorted((0, 1, *flanks), key=points.__getitem__)

    def chain(order):
        hull = []
        for vertex in order:
            while len(hull) >= 2 and not turns[hull[-2]][hull[-1]] & (1 << vertex):
                hull.pop()
            hull.append(vertex)
        return hull

    hull = chain(labels)[:-1] + chain(reversed(labels))[:-1]
    if len(hull) != 6:
        return False
    i = hull.index(0)
    return hull[(i - 1) % 6] == 1 or hull[(i + 1) % 6] == 1


def run(directory):
    data = (directory / 'guarded_seed_realizations.json').read_bytes()
    assert sha256(data).hexdigest() == DIGEST
    table = json.loads(data)
    seed = json.loads((directory / 'zero_crossing_thirteen.json').read_text())['points'][:19]
    scale = gcd(*(abs(x) for point in seed for x in point))
    base = [(x // scale, y // scale) for x, y in seed]
    guards = [tuple(triple) for triple in table['free']]
    windows = list(combinations(range(2, 19), 4))
    assert len(windows) == 2380
    codes = {n for n in range(1 << 14) if not any(n & (1 << t) for t in TRIGGERS)
             and not any(n & (1 << i) and n & (1 << j) for i, j in EDGES)}
    rows = table['realizations']
    assert len(rows) == len(codes) == 200 and {r['word'] for r in rows} == codes
    histogram = Counter()
    for row in rows:
        points = list(base)
        for i, dx, dy in row['delta']:
            points[i] = (base[i][0] + dx, base[i][1] + dy)
        turns = signs(points)
        found = {window for window in windows if anchored_hexagon(points, turns, window)}
        expected = {(a, *guards[g]) for g, last in ((6, 5), (8, 8), (9, 8))
                    if row['word'] & (1 << g) for a in range(2, last + 1)}
        assert found == expected, row['word']
        histogram[len(found)] += 1
    assert histogram == {0: 48, 4: 32, 7: 72, 11: 48}
    print('Checked 2,380 flank choices for each of 200 integer seeds.')
    print('Supporting hexagons per seed and number of seeds:', sorted(histogram.items()))


if __name__ == '__main__':
    run(Path(__file__).resolve().parent)
