"""Verify parity-only repair evidence with the Python standard library.

Put this file and repair_parity_evidence.json beside the public check_controls.py
and controls.json, or pass their directory with --controls-dir.
"""
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

def labels(mask):
    while mask:
        bit = mask & -mask
        yield (bit.bit_length() - 1)
        mask ^= bit

def mask(sequence):
    return sum((1 << i for i in sequence))

def parts(h, k):
    return [mask(q) for q in combinations(labels(h), k)]

def check_model(model, public, dataset):
    case = next((c for c in dataset['configurations'] if c['name'] == model['case']))
    ids = case['labels']
    n = len(ids)
    assert ids == model['labels'] and case['corners'] == model['corners']
    original = public.integer_points(dataset['sources'][case['source']]['points'])
    family = public.convex_subsets([original[i] for i in ids])
    corners = [ids.index(i) for i in model['corners']]
    edges = [mask(pair) for pair in zip(corners, corners[1:])]
    repairs = sorted((h for h in family if h.bit_count() == 6 and any(((h & e).bit_count() == 1 for e in edges))))
    assert len(repairs) == model['positive_repairs']
    assert sha256(json.dumps(repairs, separators=(',', ':')).encode()).hexdigest() == model['repair_list_sha256']
    word = int(model['defect_bits_hex'], 16)
    assert 0 <= word < 1 << comb(n, 4)
    encoded = word.to_bytes((comb(n, 4) + 7) // 8, 'little')
    positive = {q for i, q in enumerate(combinations(range(n), 4)) if not encoded[i // 8] >> i % 8 & 1}
    assert all((set(combinations(labels(h), 4)) <= positive for h in repairs))
    for five in combinations(range(n), 5):
        assert sum((q not in positive for q in combinations(five, 4))) % 2 == 0
    total = 0
    positive_six = 0
    for six in combinations(range(n), 6):
        total += n - 1 - six[-1]
        if not all((q in positive for q in combinations(six, 4))):
            continue
        positive_six += 1
        for j in range(six[-1] + 1, n):
            assert any(((*q, j) not in positive for q in combinations(six, 3)))
    assert total == comb(n, 7)
    return dict(repairs=len(repairs), positive_quads=len(positive), positive_sixes=positive_six, five_sets=comb(n, 5), seven_sets=total, positive_sevens=0)

def check_trace(trace, determinant):
    n = trace['n']
    points = trace['points']
    ids = trace['labels']
    sources = set(trace['sources'])
    values = {}
    assert n == len(points) == len(ids) == len(set(ids))
    assert all((determinant(*t) != 0 for t in combinations(points, 3)))

    @cache
    def actual(q):
        a, b, c, d = (points[i] for i in labels(q))
        return int(determinant(a, b, c) * determinant(a, b, d) * determinant(a, c, d) * determinant(b, c, d) < 0)
    for h in sources:
        assert h.bit_count() == 6 and h < 1 << n and all((actual(q) == 0 for q in parts(h, 4)))
        chosen = {ids[i] for i in labels(h)}
        assert any((len(chosen.intersection(edge)) == 1 for edge in trace['marked_edges']))
    exits = set()

    def step(q, v, reason):
        assert q.bit_count() == 4 and 0 <= q < 1 << n and (v in (0, 1))
        kind, *d = reason
        if kind == 'source':
            h, = d
            assert h in sources and (not q & ~h) and (v == 0)
        elif kind == 'pentad':
            h, = d
            assert h.bit_count() == 5 and (not q & ~h)
            assert sum((values[t] for t in parts(h, 4) if t != q)) % 2 == v
        elif kind == 'no_seven':
            core, triple = d
            assert core.bit_count() == 4 and triple.bit_count() == 3 and (not core & triple) and (v == 1)
            assert not triple & ~q and (not (q ^ triple) & ~core)
            for pair in parts(triple, 2):
                six = core | pair
                assert six in sources or all((values[t] == 0 for t in parts(six, 4)))
            if all((actual(t) == 0 for t in parts(core | triple, 4))):
                exits.add(core | triple)
        else:
            raise ValueError(kind)
    for q, v, why in trace['facts']:
        assert q not in values
        step(q, v, why)
        values[q] = v
    kind, *d = trace['end']
    if kind == 'positive_seven':
        h, = d
        assert h.bit_count() == 7 and all((values[q] == 0 for q in parts(h, 4)))
        if all((actual(q) == 0 for q in parts(h, 4))):
            exits.add(h)
    elif kind == 'odd_pentad':
        h, = d
        assert h.bit_count() == 5 and sum((values[q] for q in parts(h, 4))) % 2
    elif kind == 'clash':
        q, v, why = d
        step(q, v, why)
        assert values[q] != v
    else:
        raise ValueError(kind)
    assert exits
    return dict(control=trace['control'], vertices=n, source_hexagons=len(sources), quad_facts=len(values), actual_heptagons=[[ids[i] for i in labels(h)] for h in sorted(exits)])

def main():
    here = Path(__file__).resolve().parent
    p = ArgumentParser(description=__doc__)
    default = here
    p.add_argument('--controls-dir', type=Path, default=default)
    p.add_argument('evidence', nargs='?', type=Path, default=here / 'repair_parity_evidence.json')
    args = p.parse_args()
    sys.path.insert(0, str(args.controls_dir))
    import check_controls as public
    data = json.loads(args.evidence.read_text())
    print(json.dumps(check_model(data['replacement_model'], public, json.loads((args.controls_dir / 'controls.json').read_text()))), flush=True)
    for trace in data['forcing_certificates']:
        print(json.dumps(check_trace(trace, public.determinant)), flush=True)
if __name__ == '__main__':
    main()
