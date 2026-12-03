"""Replay the compact shift-seven proof using just the public controls, this JSON record, and Python."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json, sys

def run(controls, certificate):
    data = json.loads(Path(controls).read_text())
    src = data['sources']['binomial']['points']
    seed = data['configurations'][0]
    d = json.loads(Path(certificate).read_text())
    L = d['labels']
    O = d['order']
    r = d['angular_root']
    marks = d.get('marks', seed['corners'])
    assert L == sorted(set(seed['labels']) - {0} | {7}) and marks == [62, 56, 41] and (r == 62) and (set(O) == set(L) - {r}) and (len(O) == 32)

    def cross(i, j, k):
        a, b = src[i]
        c, e = src[j]
        u, v = src[k]
        return (c - a) * (v - b) - (e - b) * (u - a)
    assert all((cross(*s) != 0 for s in combinations(L, 3)))
    assert all((cross(r, i, j) > 0 for i, j in combinations(O, 2)))
    assert all((cross(a, b, c) > 0 for a, b in zip(marks, marks[1:]) for c in L if c not in (a, b)))

    def hull(t):
        t = sorted(t, key=src.__getitem__)
        z = []
        for a in (t, t[::-1]):
            h = []
            for b in a:
                while len(h) > 1 and cross(h[-2], h[-1], b) <= 0:
                    h.pop()
                h.append(b)
            z.extend(h[:-1])
        return z

    def convex(t):
        return len(set(t)) == len(t) and len(hull(t)) == len(t)
    atoms = {int(i): tuple(x) for i, x in d['atoms'].items()}
    assert len(atoms) == len(set(atoms.values()))

    def metadata(i):
        kind, *s = atoms[i]
        if kind == 'sign':
            assert len(s) == 3 and 0 <= s[0] < s[1] < s[2] < 32
        elif kind == 'edge':
            col, o, a, b, k = s
            assert type(col) is bool and 0 <= o < a < b < 32 and (4 <= k <= (6 if col else 5))
        else:
            assert kind == 'reach'
            col, a, b, k = s
            assert type(col) is bool and 0 <= a < b < 32 and (3 <= k <= (6 if col else 5))
    for i in atoms:
        metadata(i)

    def as_state(lit):
        meaning = atoms[abs(lit)]
        if meaning[0] == 'sign':
            return (lit > 0, *meaning[1:], 3)
        assert lit > 0 and meaning[0] == 'edge'
        return meaning[1:]
    srcs = set()

    def check(row, tag):
        k, *args = tag
        values = [atoms[abs(lit)] for lit in row]
        if k == 'source':
            H, t = args
            h = set(H)
            assert len(H) == 6 and h <= set(L) and (r in h) and convex(H) and any((len(h.intersection(p)) == 1 for p in zip(marks, marks[1:])))
            order = [i for i in O if i in h]
            assert tuple(t) in set(zip(order, order[1:], order[2:]))
            assert len(row) == 1 and row[0] < 0 and (values == [('sign', *(O.index(i) for i in t))])
            assert cross(*t) > 0
            srcs.add(tuple(sorted(H)))
        elif k == 'packet':
            q = args[0]
            assert len(q) == 4 and [i for i in O if i in q] == q
            packet = [tuple((O.index(y) for y in t)) for t in combinations(q, 3)]
            assert all((v[0] == 'sign' for v in values))
            places = [packet.index(v[1:]) for v in values]
            assert len(set(places)) == 3 and places == sorted(places)
            assert [z > 0 for z in row] in ([False, True, False], [True, False, True])
        elif k == 'state_implies_reach':
            col, o, a, b, k = args
            assert len(row) == 2 and as_state(-row[0]) == (col, o, a, b, k)
            assert row[1] > 0 and values[1] == ('reach', col, o, b, k)
        elif k == 'extend_chain' or k == 'forbidden_chain':
            col, o, a, b, c, length = args
            assert as_state(-row[0]) == (col, o, a, b, length) and values[1] == ('sign', a, b, c) and ((row[1] < 0) == col)
            if k == 'extend_chain':
                assert len(row) == 3 and row[2] > 0 and (values[2] == ('edge', col, o, b, c, length + 1))
            else:
                assert len(row) == 2 and length == (6 if col else 5)
        elif k == 'forbidden_opposite_chains':
            a, b, j, k = args
            assert len(row) == 2 and all((z < 0 for z in row)) and (j + k == 9)
            assert values[0][0] == 'reach' and values[1][0] == 'reach' and (values[0][1] != values[1][1])
            assert values[0][2:] == (a, b, j) and values[1][2:] == (a, b, k)
        else:
            raise ValueError(k)
    assert len(d['initial']) == len(d['justifications'])
    db = {}
    for i, (c, tag) in enumerate(zip(d['initial'], d['justifications']), 1):
        check(c, tag)
        db[i] = set(c)
    count = 0
    for i, c, hs in d['learned']:
        assert i not in db and all((0 < q < i and q in db for q in hs))
        blocked = set(c)
        for q in hs:
            rest = db[q] - blocked
            count += 1
            if not rest:
                break
            assert len(rest) == 1
            blocked.add(-next(iter(rest)))
        else:
            raise ValueError(('missing RUP conflict', i))
        db[i] = set(c)
    assert db[max(db)] == set() and count == d['used_hints']
    assert set(map(tuple, d['source_hexagons'])) == srcs
    for h in d['actual_exits']:
        assert len(h) == 7 and set(h) <= set(L) and convex(h)
    print('Verified', len(srcs), 'marked source hexagons,', len(atoms), 'atoms,', len(d['initial']), 'input clauses,', len(d['learned']), 'RUP additions and', count, 'hints; actual heptagons', d['actual_exits'])
if __name__ == '__main__':
    here = Path(__file__).resolve().parent
    run(Path(sys.argv[1]) if len(sys.argv) > 1 else here / 'controls.json', Path(sys.argv[2]) if len(sys.argv) > 2 else here / 'shifted_chain_certificate.json')
