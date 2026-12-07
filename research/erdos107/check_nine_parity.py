"""Audit a physical nine-point parity gadget and two stationary search tables."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re

from check_controls import determinant
from check_wedge_insertion import points
from check_wedge_two_insertions import insertion_atoms

LABELS = tuple(range(19)) + tuple(range(20, 33))
FIXED = 1_000_000


def layout(folder):
    text = (folder / 'NineBracketCut.lean').read_text()
    table = text.split('def rows : Fin 9 → Row := ![', 1)[1].split(']', 1)[0]
    terms = [(tuple(map(int, a.split(','))), tuple(map(int, b.split(','))), s == 'true')
             for a, b, s in re.findall(r'⟨\((\d+,\d+,\d+)\),\((\d+,\d+,\d+)\),(true|false)⟩', table)]
    assert len(terms) == 27
    return [(first[:2] + second[:2], first[2] ^ second[2])
            for first, second in [(terms[3*k], terms[3*k + 1]) for k in range(9)]]


def read_word(encoded):
    raw = bytes.fromhex(encoded)
    assert len(raw) == 620
    out = [[[0]*33 for _ in range(33)] for _ in range(33)]
    for index, (a,b,c) in enumerate(combinations(LABELS, 3)):
        s = 1 if raw[index // 8] & (1 << (index % 8)) else -1
        out[a][b][c] = out[b][c][a] = out[c][a][b] = s
        out[a][c][b] = out[c][b][a] = out[b][a][c] = -s
    return out


def stationary_audit(turn, seed):
    assert all(turn[a][b][c]*determinant(seed[a],seed[b],seed[c]) > 0
               for a,b,c in combinations(range(19),3))
    assert all(turn[0][1][z] < 0 for z in range(20,33))
    assert all(turn[0][i][j] > 0 for i,j in combinations(range(20,33),2))
    assert all(turn[0][r][z] <= turn[1][r][z] for r in range(2,19) for z in range(20,33))
    bad = defaultdict(int)
    for i,j,k,l in combinations(LABELS,4):
        a,b,c,d = turn[i][j][k],turn[i][j][l],turn[i][k][l],turn[j][k][l]
        assert not a == -b == c == -d
        if a*b*c*d < 0:
            bad[i,j,k] |= 1 << l
    for pivot in LABELS:
        v = turn[pivot]
        for i,j,k,l in combinations([x for x in LABELS if x != pivot],4):
            assert not v[i][j]*v[k][l] == -v[i][k]*v[j][l] == v[i][l]*v[j][k]

    sizes = Counter()
    def visit(chosen, candidates):
        sizes[len(chosen)] += 1
        assert len(chosen) < 7
        while candidates:
            low = candidates & -candidates
            p = low.bit_length()-1
            candidates ^= low
            remaining = candidates
            for i,j in combinations(chosen,2):
                remaining &= ~bad[i,j,p]
            visit((*chosen,p),remaining)

    visit((),sum(1 << i for i in LABELS))
    return sizes


def check_header(folder, rules):
    header = (folder / 'nine_bracket_search.hpp').read_text()
    tbl = header.split('constexpr int factors[9][13] = {', 1)[1].split('};', 1)[0]
    rows = [tuple(map(int, row.split(','))) for row in re.findall(r'\{([0-9,]+)\}', tbl)]
    expected = [tuple(v for t in triples for v in t) + (int(parity),) for triples, parity in rules]
    assert rows == expected


def hits(turn):
    return {(r,z) for r in range(2,19) for z in range(20,33) if turn[0][r][z] < 0 < turn[1][r][z]}


def parity_flags(turn, nine, rules):
    assert len(set(nine)) == len(nine) == 9 and all(i in LABELS for i in nine)
    masks = [sum((int(turn[nine[i]][nine[j]][nine[k]] > 0) << t)
                 for t,(i,j,k) in enumerate(triples)) for triples,_ in rules]
    return masks, [m.bit_count()%2 != p for m,(_,p) in zip(masks,rules,strict=True)]


def simplify(literals):
    if FIXED in literals:
        return None
    row = list(dict.fromkeys(x for x in literals if x != -FIXED))
    return None if any(-x in row for x in row) else row


def check(folder):
    data = json.loads((folder/'nine_parity_example.json').read_bytes())
    assert tuple(data['seedLabels']) == LABELS
    before = read_word(data['activeTwoWord'])
    after = read_word(data['refinedWord'])
    assert sha256(bytes.fromhex(data['activeTwoWord'])).hexdigest() == '5a5024d3b72a45fc3dd8a732105c0fd07c5e786b9cec597d244598a8dc08ac89'
    assert sha256(bytes.fromhex(data['refinedWord'])).hexdigest() == '89e2cba065069802bab1f9b5b4b018d08faedffc996ddecfe92293bc86e22bd9'
    seed, _ = points(folder)
    sizes = stationary_audit(before,seed),stationary_audit(after,seed)
    assert sizes[1][6] == 16985
    assert hits(before) == {tuple(t) for t in data['crossings']} == {(r,32) for r in range(4,19)}
    assert hits(after) == {tuple(t) for t in data['refinedCrossings']} == {(4,23)} | {(r,31) for r in range(4,19)}
    rules = layout(folder)
    check_header(folder,rules)
    nine = data['minor']
    masks, flags = parity_flags(before,nine,rules)
    assert not any(flags)
    mask = sum(v << (4*i) for i,v in enumerate(masks))
    assert mask == data['mask']
    ids = insertion_atoms(20,33)

    def signed_atom(triple):
        t = tuple(sorted(triple))
        if t[-1] < 20:
            assert all(i < 19 for i in t)
            v = FIXED if determinant(*(seed[i] for i in t)) > 0 else -FIXED
        elif t[:2] == (0,1):
            v = -FIXED
        elif t[0] == 0 and t[1] >= 20:
            v = FIXED
        else:
            v = ids[t]
        return -v if sum(i > j for i,j in combinations(triple,2)) % 2 else v

    ordinary = []
    blocks = [list(range(4330,4339))]
    for r,(triples,forbidden) in enumerate(rules):
        entries = [signed_atom(tuple(nine[a] for a in t)) for t in triples]
        assert entries == data['views'][r]
        ordinary.extend(-x if masks[r] & (1 << s) else x for s,x in enumerate(entries))
        for choice in range(16):
            if choice.bit_count() % 2 == forbidden:
                row = simplify([-4330-r] + [-x if choice & (1 << j) else x for j,x in enumerate(entries)])
                if row is not None:
                    blocks.append(row)
    assert simplify(ordinary) == data['ordinaryClause'] and len(data['ordinaryClause']) == 34
    assert blocks == data['parityGadget'] and len(blocks) == 69

    # All assignments to the nine new bits fail for this physical word.
    word = {k:before[t[0]][t[1]][t[2]] > 0 for t,k in ids.items() if 19 not in t}
    for marker_bits in range(1 << 9):
        word.update({4330+i:bool((marker_bits >> i) & 1) for i in range(9)})
        assert not all(any(word[abs(l)] == (l>0) for l in clause) for clause in blocks)
    minors = data['retainedMinors']
    assert len(minors) == len(set(map(tuple,minors))) == 384
    failures = Counter(sum(parity_flags(after,nine,rules)[1]) for nine in minors)
    assert failures == {1:12,2:17,3:54,4:71,5:110,6:65,7:43,8:11,9:1}
    print(f"The initial and refined stationary words have {sizes[0][6]:,} and {sizes[1][6]:,} convex six-sets and zero sevens.")
    print("The kernel-checked minor blocks the first word through its 34-literal clause or its 69-row parity gadget.")
    print("The second word satisfies all 384 retained parity gadgets.")


if __name__ == '__main__':
    check(Path(__file__).resolve().parent)
