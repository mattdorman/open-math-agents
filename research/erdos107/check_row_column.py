"""Replay the 29-crossing real wall and the nonreal stationary row-and-column table."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

from check_controls import determinant
from check_hull_bracket_refinement import confirm_lean_rule
from check_total_crossings import audit_flip, window_failure_count
from check_wedge_insertion import points as reference_points
from check_zero_crossing_segments import meets


def actual_wall(folder):
    data = json.loads((folder/'row_column_example.json').read_bytes())
    p = [tuple(v) for v in data['points']]
    after = tuple(data['new_middle'])
    seed, _ = reference_points(folder)
    assert len(p) == 33 and all(determinant(*t) for t in combinations(p, 3))
    for i, j, k in combinations(range(19), 3):
        assert determinant(p[i], p[j], p[k]) * determinant(seed[i], seed[j], seed[k]) > 0
    stationary = p[:19] + p[20:]
    mixed = {(r, z) for r in range(2, 19) for z in range(20, 33) if meets(p[0], p[1], p[r], p[z])}
    assert mixed == {(4, z) for z in range(20, 33)} | {(r, 32) for r in range(2, 19)}
    stats = audit_flip(stationary, p[19], after, range(2, 19), range(19, 32))
    assert (stats['crossings'],stats['stationary'],stats['lost'],stats['gained']) == (29,92014,60,0)
    assert (stats['new_sevens'],stats['old_sevens'],stats['one_old']) == (0,0,0)
    cycle = data['stationary_cycle']
    assert cycle == [2,3,4,0,23,21,20]
    assert all(determinant(p[i],p[j],p[k]) > 0 for i,j,k in combinations(cycle,3))
    assert window_failure_count(stationary, range(2, 19), stats['slot']) == (78,78)
    print('One flank row and one old column realize all 29 crossings. The wall loses 60 heptagons. 92,014 stationary heptagons survive.')


def stationary_table(folder):
    data = json.loads((folder/'stationary_row_column_word.json').read_bytes())
    labels = list(range(19)) + list(range(20, 33))
    assert data['labels'] == labels
    raw = bytes.fromhex(data['littleEndianSigns'])
    assert len(raw) == 620 and sha256(raw).hexdigest() == '3fe1dbd54e1cfb4f5620359a299c339b5d01c2b600ba3308b63026c3c54a0a0c'
    turn = [[[0]*32 for _ in range(32)] for _ in range(32)]
    for idx, (a, b, c) in enumerate(combinations(range(32), 3)):
        v = 2*((raw[idx//8] >> (idx%8)) & 1)-1
        turn[a][b][c] = turn[b][c][a] = turn[c][a][b] = v
        turn[c][b][a] = turn[b][a][c] = turn[a][c][b] = -v
    seed, _ = reference_points(folder)
    assert all(turn[i][j][k]*determinant(seed[i],seed[j],seed[k]) > 0 for i,j,k in combinations(range(19),3))
    assert all(turn[0][1][j] < 0 for j in range(19,32))
    assert all(turn[0][i][j] > 0 for i,j in combinations(range(19,32),2))
    mixed = {(r, labels[z]) for r in range(2,19) for z in range(19,32) if turn[0][r][z] < 0 < turn[1][r][z]}
    assert all(turn[0][r][z] <= turn[1][r][z] for r in range(2,19) for z in range(19,32))
    assert mixed == {tuple(q) for q in data['crossings']} == {(4,z) for z in (21,22,23,24,32)} | {(r,32) for r in range(5,19)}

    # The alternating areas of a quartet sum to zero. For each pivot and
    # four further labels, the three Grassmann–Plücker products do also.
    bad = defaultdict(int)
    for i, j, k, l in combinations(range(32),4):
        a,b,c,d = turn[i][j][k],turn[i][j][l],turn[i][k][l],turn[j][k][l]
        assert (a,-b,c,-d) not in ((1,1,1,1),(-1,-1,-1,-1))
        if a*b*c*d < 0:
            bad[i,j,k] |= 1<<l
    radial = 0
    for o in range(32):
        ray = turn[o]
        for a,b,c,d in combinations([i for i in range(32) if i!=o],4):
            assert not ray[a][b]*ray[c][d] == -ray[a][c]*ray[b][d] == ray[a][d]*ray[b][c]
            radial += 1
    assert radial == 1006880
    counts = Counter()
    def visit(prefix, possible):
        counts[len(prefix)] += 1
        assert len(prefix)<7
        while possible:
            bit = possible & -possible
            possible ^= bit
            v = bit.bit_length()-1
            rest = possible
            for i,j in combinations(prefix,2):
                rest &= ~bad[i,j,v]
            visit((*prefix,v),rest)
    visit((),(1<<32)-1)
    assert counts[6] == 15814 and not counts[7]

    minor = data['minor']
    assert len(set(minor)) == len(minor) == 9
    rows = json.loads((folder/'hull_endpoint_orders.json').read_bytes())['circuit']['relations']
    confirm_lean_rule(folder, rows)
    balance = Counter()
    for o,a,b,c,d,big,small in rows:
        o,a,b,c,d = (minor[i] for i in (o,a,b,c,d))
        products = (((o,a,b),(o,c,d)),((o,a,c),(o,b,d)),((o,a,d),(o,b,c)))
        signs = [turn[i][j][k]*turn[l][m][n]*(-1 if t==1 else 1)
                 for t,((i,j,k),(l,m,n)) in enumerate(products)]
        assert signs.count(signs[big])==1 and signs[small]!=signs[big]
        for t,power in ((big,1),(small,-1)):
            for tri in products[t]:
                balance[tuple(sorted(tri))]+=power
    assert len(rows)==9 and not any(balance.values())
    print(f'The 19-crossing sign table passes every four-label affine and {radial:,} radial tests.')
    print(f'It has {counts[6]:,} convex six-sets and zero sevens. The nine-label determinant product rules it out in the real plane.')


if __name__=='__main__':
    directory=Path(__file__).resolve().parent
    actual_wall(directory)
    stationary_table(directory)
