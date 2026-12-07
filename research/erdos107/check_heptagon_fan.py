"""Replay shortest positive orientation tests for seven labeled affine points."""

from collections import deque
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import json
import re

from check_controls import determinant


TRIPLES = tuple(combinations(range(7), 3))
INDEX = {triple: i for i, triple in enumerate(TRIPLES)}
FAN = (*((0, 1, j) for j in range(2, 7)), *((0, j, j+1) for j in range(2, 6)),
       *((j, j+1, j+2) for j in range(1, 5)))


def bit(triple):
    return 1 << INDEX[tuple(sorted(triple))]


def _labeled_exchanges():
    """Four sides of a rooted quadrilateral permit a positive diagonal swap."""
    for root in range(7):
        around = tuple((root+i) % 7 for i in range(1, 7))
        for a, b, c, d in combinations(around, 4):
            sides = sum(bit((root, i, j)) for i, j in ((a, b), (b, c), (c, d), (a, d)))
            yield (root, a, b, c, d), sides, bit((root, a, c)), bit((root, b, d))


def exchanges():
    for _, sides, ac, bd in _labeled_exchanges():
        yield sides, ac | bd


@cache
def _paths():
    initial = sum(bit(t) for t in FAN)
    edges = tuple(_labeled_exchanges())
    known, todo = {initial: ()}, deque([initial])
    while todo:
        old = todo.popleft()
        for labels, sides, ac, bd in edges:
            if old & sides == sides and (old & (ac | bd)).bit_count() == 1:
                new = old ^ (ac | bd)
                if new not in known:
                    known[new] = (*known[old], (bool(old & ac), labels))
                    todo.append(new)
    return known


@cache
def support_masks():
    """All 13-element tests in the positive exchange component of the fan."""
    return tuple(sorted(_paths()))


def support_path(mask):
    """Shortest path for HeptagonFanExchange.replay, starting at fanBasis."""
    return _paths()[mask]


@cache
def catalogue_ids():
    """Map support masks to BasisId in HeptagonFanCatalogue.lean."""
    order = sorted(support_masks(), key=lambda m: (len(support_path(m)), m))
    return {mask: index for index, mask in enumerate(order)}


def check_catalogue():
    source = Path(__file__).with_name('HeptagonFanCatalogue.lean').read_text()
    table = source.split('private def entries', 1)[1].split('private def row', 1)[0]
    entries = [(int(m), int(p)) for m, p in re.findall(r'\((\d+),(\d+)\)', table)]
    ids = catalogue_ids()
    assert len(entries) == len(ids) and entries[0][1] == 0
    for i, (mask, packed) in enumerate(entries):
        assert ids[mask] == i
        if i:
            parent, spec = divmod(packed, 2 * 7**5)
            assert parent < i
            code, direction = divmod(spec, 2)
            labels = tuple((code // 7**j) % 7 for j in reversed(range(5)))
            assert support_path(mask) == (*support_path(entries[parent][0]), (bool(direction), labels))


@cache
def supports():
    return tuple(tuple(t for i, t in enumerate(TRIPLES) if mask >> i & 1) for mask in support_masks())


def orbit(points):
    """Cyclic relabelings and reversed relabelings with a reflection of the plane."""
    for shift in range(7):
        for sign in (1, -1):
            new = [None] * 7
            for i, (x, y) in enumerate(points):
                new[(shift + sign*i) % 7] = (x, sign*y)
            yield new


def nonconvex_defects(points):
    turns = {t: determinant(*(points[i] for i in t)) for t in TRIPLES}
    assert all(turns.values())
    assert any(turns[a,b,c] * turns[a,b,d] * turns[a,c,d] * turns[b,c,d] < 0
               for a, b, c, d in combinations(range(7), 4))
    return sum(1 << i for i, t in enumerate(TRIPLES) if turns[t] < 0)


def feasible(mandatory, defects, extra):
    others = [i for i in range(35) if not mandatory >> i & 1]
    for indices in combinations(others, extra):
        mask = mandatory | sum(1 << i for i in indices)
        if all(mask & reject for reject in defects):
            yield mask


def main():
    path = Path(__file__).with_name('heptagon_fan_controls.json')
    controls = json.loads(path.read_text())
    boundary = {nonconvex_defects(p) for p in orbit(controls['boundary'])}
    assert len(boundary) == 7 and all(mask.bit_count() == 1 for mask in boundary)
    mandatory = sum(boundary)
    expected = sum(bit((j, (j+1) % 7, (j+2) % 7)) for j in range(7))
    assert mandatory == expected

    families = [{nonconvex_defects(p) for p in orbit(one)} for one in controls['drawings']]
    # Seven mandatory tests leave at most five more in a purported test of size twelve.
    # Any smaller sound test could be padded to twelve.
    blocking = set.union(*families[:3])
    assert not any(feasible(mandatory, blocking, 5))
    minimal = set(feasible(mandatory, set.union(*families), 6))
    assert minimal == set(support_masks()) and len(minimal) == 259
    check_catalogue()
    print(f'Four integer drawings and their relabelings exclude all {comb(28, 5):,} candidate 12-tests.')
    print(f'Eight drawings leave {len(minimal)} of {comb(28, 6):,} candidate 13-tests.')
    print('All 259 are positive-exchange equivalents of the certified cyclic fan.')


if __name__ == '__main__':
    main()
