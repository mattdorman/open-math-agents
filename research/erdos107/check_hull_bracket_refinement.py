"""Verify the learned nine-point cuts and all subsequent SAT sign witnesses."""

from base64 import b64decode
from itertools import combinations
from pathlib import Path
import json
import re

from check_hull_endpoint_orders import bracket_circuit, check, triples


def encoded_term(term, negative):
    x, y = term
    parity = (negative + sum(i > j for t in term for i, j in combinations(t, 2))) % 2
    return tuple(sorted(x)), tuple(sorted(y)), bool(parity)


def terms(row, mapping):
    o, a, b, c, d = (mapping[i] for i in row[:5])
    big, small = row[5:]
    products = [((o,a,b), (o,c,d)), ((o,a,c), (o,b,d)), ((o,a,d), (o,b,c))]
    return tuple(encoded_term(products[i], int(i == 1)) for i in (small, 3-big-small, big))


def pattern(rows, embed):
    conditions = []
    for row in rows:
        u, v, _ = terms(row, embed)
        conditions.append((tuple(sorted((u[0], u[1], v[0], v[1]))), u[2] != v[2]))
    return tuple(sorted(conditions))


def triggers(signs, conditions):
    return all((sum(signs[t] for t in atoms) % 2 == 1) == odd for atoms, odd in conditions)


def confirm_lean_rule(directory, rows):
    text = (directory / 'NineBracketCut.lean').read_text()
    table = text.split('def rows : Fin 9 → Row := ![', 1)[1].split(']', 1)[0]
    tokens = re.findall(r'⟨\((\d+,\d+,\d+)\),\((\d+,\d+,\d+)\),(true|false)⟩', table)
    actual = [(tuple(map(int, x.split(','))), tuple(map(int, y.split(','))), s == 'true') for x, y, s in tokens]
    expected = [item for row in rows for item in terms(row, tuple(range(9)))]
    assert actual == expected


def main():
    directory = Path(__file__).resolve().parent
    rows = json.loads((directory / 'hull_endpoint_orders.json').read_text())['circuit']['relations']
    trace = json.loads((directory / 'hull_bracket_refinement.json').read_text())
    confirm_lean_rule(directory, rows)
    cuts = set()
    for i, step in enumerate(trace['rounds'], 1):
        signs = triples(step['word'])
        old_cups, _ = check(step['word'], trace['swap'])
        assert all(not triggers(signs, c) for c in cuts)
        raw = b64decode(step['embeddings'], validate=True)
        assert len(raw) % 9 == 0
        for j in range(0, len(raw), 9):
            embed = raw[j:j+9]
            bracket_circuit(step['word'], embed, rows)
            c = pattern(rows, embed)
            assert c not in cuts and triggers(signs, c)
            cuts.add(c)
        print(f'Round {i} verified {len(raw)//9} new cuts, {len(cuts)} total, '
              f'{old_cups} old five-cups.')
    final = trace['final']
    signs = triples(final['word'])
    check(final['word'], trace['swap'])
    assert len(cuts) == 1920 and all(not triggers(signs, c) for c in cuts)
    bracket_circuit(final['word'], final['freshMinor'], rows)
    assert pattern(rows, final['freshMinor']) not in cuts
    print('The final word passes all 1,920 learned cuts and violates a fresh one.')


if __name__ == '__main__':
    main()
