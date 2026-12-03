"""Audit two nested-triangle heptagon witnesses on the public Erdős 107 controls.

A seed is one distinct (repair hexagon, boundary edge oriented with its four
other vertices on the left). A repair is
exclusive at a marked edge when it contains exactly one endpoint. A seed
eligible at both marked edges is counted once in the combined totals.

Deletion labels in the report use controls.json source labels. A repair-only
deletion may still supply a point for the inner witness. A full-witness
deletion removes the label from the repair AND from every point of the
reported witness. Only labels other than the two marked endpoints qualify.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

from check_controls import (check_target_hypotheses, convex_subsets, determinant,
                            integer_points, labels, subset_mask)


class Geometry:
    def __init__(self, points):
        self.points = points
        self.n = len(points)
        self.full = (1 << self.n) - 1
        self.vertices = range(self.n)
        self.bits = [1 << i for i in self.vertices]
        self.left = [[0] * self.n for _ in points]
        for a, b, c in combinations(self.vertices, 3):
            d = determinant(points[a], points[b], points[c])
            assert d != 0
            if d < 0:
                b, c = c, b
            for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
                self.left[i][j] |= self.bits[k]

        self.fourth = [[[0] * self.n for _ in points] for _ in points]
        self.in_triangle = [[[0] * self.n for _ in points] for _ in points]
        for a in self.vertices:
            for c in self.vertices:
                if a == c:
                    continue
                for u in self.vertices:
                    if u in (a, c):
                        continue
                    # Positive four-area product iff an even number of the
                    # four area signs are positive. Clear the repeated labels.
                    parity = self.left[a][c] ^ self.left[a][u] ^ self.left[c][u]
                    if self.left[a][c] & self.bits[u]:
                        self.in_triangle[a][c][u] = (
                            self.left[a][c] & self.left[c][u] & self.left[u][a])
                    else:
                        parity ^= self.full
                    self.fourth[a][c][u] = parity & ~(self.bits[a] | self.bits[c] | self.bits[u])
        self.inner_witnesses = lru_cache(maxsize=32768)(self._inner_witnesses)

    def boundary(self, repair):
        vertices = tuple(labels(repair))
        for a, c in combinations(vertices, 2):
            ends = self.bits[a] | self.bits[c]
            outer = repair ^ ends
            if not outer & ~self.left[a][c]:
                yield a, c, outer
            elif not outer & ~self.left[c][a]:
                yield c, a, outer

    def inner_pool(self, a, c, outer, active):
        inside = self.in_triangle[a][c]
        pool = active
        for y in labels(outer):
            pool &= inside[y]
        return pool

    def _inner_witnesses(self, a, c, pool):
        """Enumerate all two exits by independent determinant constraints."""
        bad_triples = []
        good_fives = []
        pair = self.fourth[a][c]
        anchored = self.fourth[a]
        while pool.bit_count() >= 3:
            ubit = pool & -pool
            pool ^= ubit
            u = ubit.bit_length() - 1
            vs = pool & pair[u]
            while vs.bit_count() >= 2:
                vbit = vs & -vs
                vs ^= vbit
                v = vbit.bit_length() - 1
                ws = vs & pair[v]
                uv = ubit | vbit
                for w in labels(ws & ~anchored[u][v]):
                    bad_triples.append(uv | self.bits[w])
                ws &= anchored[u][v]
                while ws.bit_count() >= 3:
                    wbit = ws & -ws
                    ws ^= wbit
                    w = wbit.bit_length() - 1
                    xs = ws & pair[w] & anchored[u][w] & anchored[v][w]
                    uvw = uv | wbit
                    while xs.bit_count() >= 2:
                        xbit = xs & -xs
                        xs ^= xbit
                        x = xbit.bit_length() - 1
                        ts = xs & pair[x] & anchored[u][x] & anchored[v][x] & anchored[w][x]
                        uvwx = uvw | xbit
                        for t in labels(ts):
                            good_fives.append(uvwx | self.bits[t])
        return tuple(bad_triples), tuple(good_fives)

    def direct(self, a, c, repair, pool, active, inner):
        """Check selected seeds by unindexed determinant products and combinations."""
        p = self.points

        def area(i, j, k):
            return determinant(p[i], p[j], p[k])

        def four(i, j, k, z):
            return area(i, j, k) * area(i, j, z) * area(i, k, z) * area(j, k, z)

        outer = tuple(labels(repair ^ self.bits[a] ^ self.bits[c]))
        keep = tuple(x for x in labels(active & ~repair)
                     if all(min(area(a, c, x), area(c, y, x), area(y, a, x)) > 0 for y in outer))
        assert subset_mask(keep) == pool
        bad = {subset_mask(q) for q in combinations(keep, 3)
               if all(four(a, c, i, j) > 0 for i, j in combinations(q, 2)) and four(a, *q) < 0}
        good = {subset_mask(q) for q in combinations(keep, 5)
                if all(four(a, c, i, j) > 0 for i, j in combinations(q, 2))
                and all(four(a, *t) > 0 for t in combinations(q, 3))}
        assert (bad, good) == tuple(map(set, inner))


class OracleCheck:
    """Reverse verification from every oracle heptagon, after independent recognition."""

    def __init__(self, geometry, heptagons):
        self.by_four = defaultdict(list)
        self.by_pair = defaultdict(list)
        for h in heptagons:
            vertices = tuple(labels(h))
            for size, table in ((4, self.by_four), (2, self.by_pair)):
                for fixed in combinations(vertices, size):
                    mask = subset_mask(fixed)
                    table[mask].append(h ^ mask)
        self.points = geometry.points
        self.admissible = lru_cache(maxsize=32768)(self._admissible)

    def _admissible(self, a, c, inner):
        p = self.points

        def four(i, j, k, w):
            return (determinant(p[i], p[j], p[k]) * determinant(p[i], p[j], p[w])
                    * determinant(p[i], p[k], p[w]) * determinant(p[j], p[k], p[w]))

        q = tuple(labels(inner))
        if any(four(a, c, i, j) <= 0 for i, j in combinations(q, 2)):
            return False
        if len(q) == 3:
            return four(a, *q) < 0
        assert len(q) == 5
        return all(four(a, *triple) > 0 for triple in combinations(q, 3))

    def verify(self, a, c, outer, pool, inner):
        pair = (1 << a) | (1 << c)
        for found, options in zip(inner, (self.by_four.get(outer, ()), self.by_pair.get(pair, ()))):
            expected = {q for q in options if not q & ~pool and self.admissible(a, c, q)}
            assert expected == set(found)


class Tally:
    def __init__(self):
        self.count = Counter()
        self.triple = set()
        self.five = set()
        self.repair_deletions = 0
        self.full_deletions = 0

    def record_seed(self, triple, five):
        self.count["seeds"] += 1
        if triple or five:
            self.count["winning_seeds"] += 1
            self.count["triple_seeds"] += bool(triple)
            self.count["five_seeds"] += bool(five)
            self.count["triple_witnesses"] += len(triple)
            self.count["five_witnesses"] += len(five)
            self.triple.update(triple)
            self.five.update(five)

    def record_repair(self, repair, won, deletions, active):
        self.count["repairs"] += 1
        if won:
            self.count["winning_repairs"] += 1
            self.repair_deletions |= active & ~repair
            self.full_deletions |= deletions

    def report(self, oracle):
        assert self.triple | self.five <= oracle
        return {
            **{key: self.count[key] for key in
               ("repairs", "seeds", "winning_repairs", "winning_seeds", "triple_seeds", "five_seeds",
                "triple_witnesses", "five_witnesses")},
            "distinct_triple": len(self.triple), "distinct_five": len(self.five),
            "distinct_both": len(self.triple & self.five),
            "covered_heptagons": len(self.triple | self.five), "actual_heptagons": len(oracle),
        }


def audit(geometry, source_ids, marked_edges, hexagons, active, oracle, direct=False):
    combined = Tally()
    edges = [Tally() for edge in marked_edges]
    masks = [subset_mask(edge) for edge in marked_edges]
    checked = set()
    reverse = OracleCheck(geometry, oracle) if direct else None
    for repair in hexagons:
        if repair & ~active:
            continue
        valid = [i for i, mask in enumerate(masks) if (mask & repair).bit_count() == 1]
        if not valid:
            continue
        tallies = [combined, *(edges[i] for i in valid)]
        count = 0
        won = False
        deletions = 0
        for a, c, outer in geometry.boundary(repair):
            count += 1
            pool = geometry.inner_pool(a, c, outer, active)
            assert not pool & repair
            inner = geometry.inner_witnesses(a, c, pool) if pool.bit_count() >= 3 else ((), ())
            triple = tuple(outer | v for v in inner[0])
            five = tuple(geometry.bits[a] | geometry.bits[c] | v for v in inner[1])
            if reverse is not None:
                reverse.verify(a, c, outer, pool, inner)
                # Include empty, nontrivial unsuccessful, and each kind of successful pool.
                kind = ("triple" if triple else "", "five" if five else "", min(pool.bit_count(), 5))
                if kind not in checked:
                    geometry.direct(a, c, repair, pool, active, inner)
                    checked.add(kind)
            if triple or five:
                won = True
                for witness in (*inner[0], *inner[1]):
                    deletions |= active & ~(repair | witness)
            for t in tallies:
                t.record_seed(triple, five)
        assert count == 6
        for t in tallies:
            t.record_repair(repair, won, deletions, active)
    report = combined.report(oracle)
    report["marked_edges"] = []
    for (u, v), emask, e in zip(marked_edges, masks, edges):
        eligible = active & ~emask
        row = {"edge": [source_ids[u], source_ids[v]], **e.report(oracle)}
        for field, yes in (("repair_only", e.repair_deletions), ("entire_witness", e.full_deletions)):
            row[field] = [source_ids[z] for z in labels(eligible & yes)]
            row[field + "_missing"] = [source_ids[z] for z in labels(eligible & ~yes)]
        report["marked_edges"].append(row)
    return report


def exchange_report(geometry, source_ids, marked_edges, hexagons, oracle, direct):
    """Scan every convex hexagon, then find shortest paths in the one-exchange graph."""
    full = geometry.full
    t = Tally()
    sample = {}
    buckets = defaultdict(list)
    reverse = OracleCheck(geometry, oracle) if direct else None
    bits = geometry.bits
    for hexagon in hexagons:
        for i in labels(hexagon):
            buckets[hexagon ^ bits[i]].append(hexagon)
        count = 0
        for a, c, outer in geometry.boundary(hexagon):
            count += 1
            pool = geometry.inner_pool(a, c, outer, full)
            inner = geometry.inner_witnesses(a, c, pool) if pool.bit_count() >= 3 else ((), ())
            if reverse is not None:
                reverse.verify(a, c, outer, pool, inner)
            ends = bits[a] | bits[c]
            triple = tuple(outer | q for q in inner[0])
            five = tuple(ends | q for q in inner[1])
            t.record_seed(triple, five)
            if hexagon not in sample:
                if triple:
                    sample[hexagon] = ("triple", (a, c), inner[0][0], triple[0])
                elif five:
                    sample[hexagon] = ("five", (a, c), inner[1][0], five[0])
        assert count == 6
    assert t.triple | t.five <= oracle
    # Search backwards simultaneously from every winner. A shared pentagon's
    # entire bucket is at distance at most one from the first popped incident hexagon.
    parent = {h: None for h in sample}
    distance = dict.fromkeys(sample, 0)
    frontier = deque(sample)
    while frontier:
        h = frontier.popleft()
        for i in labels(h):
            common = h ^ bits[i]
            for other in buckets.pop(common, ()):
                if other not in parent:
                    parent[other] = h
                    distance[other] = distance[h] + 1
                    frontier.append(other)

    def original(mask):
        return [source_ids[x] for x in labels(mask)]

    edges = []
    for u, v in marked_edges:
        emask = bits[u] | bits[v]
        repairs = [h for h in hexagons if (h & emask).bit_count() == 1]
        histogram = Counter(distance.get(h) for h in repairs)
        starts = [h for h in repairs if h in parent]
        outcome = {"edge": [source_ids[u], source_ids[v]], "repair_count": len(repairs),
                   "distance_histogram": dict(sorted((k, count) for k, count in histogram.items()
                                                     if k is not None)),
                   "unreachable_repairs": histogram[None], "minimum": None}
        if starts:
            start = min(starts, key=lambda h: (distance[h], h))
            path = [start]
            while parent[path[-1]] is not None:
                path.append(parent[path[-1]])
            assert len(path) - 1 == distance[start]
            moves = []
            for x, y in zip(path, path[1:]):
                assert (x & y).bit_count() == 5
                moves.append({"delete": original(x & ~y)[0], "add": original(y & ~x)[0],
                              "union_is_heptagon": (x | y) in oracle})
            h = path[-1]
            kind, edge, inner, hept = sample[h]
            outcome.update(minimum=distance[start], path=[original(x) for x in path],
                           exchanges=moves, exit=kind, boundary=[source_ids[i] for i in edge],
                           inner=original(inner), heptagon=original(hept))
        edges.append(outcome)
    all_edges = [e["minimum"] for e in edges if e["minimum"] is not None]
    counts = t.report(oracle)
    for key in ("winning_repairs", "repairs"):
        del counts[key]
    return {"all_hexagons": len(hexagons), "winning_hexagons": len(sample),
            **counts, "minimum_from_either_marked_edge": min(all_edges, default=None),
            "marked_edges": edges}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, choices=(1, 2, 3), action="append",
                        help="One-based public configuration index. May be repeated.")
    parser.add_argument("--deletions", action="store_true",
                        help="Repeat the entire seed search on each heptagon-free 32-point deletion of case 1.")
    parser.add_argument("--direct", action="store_true", help="Check every seed against all oracle heptagons; spot check pool and clique bitsets by raw determinants.")
    parser.add_argument("--all-hexagons", action="store_true",
                        help="Check all boundary seeds and exact one-vertex exchange distances from marked repairs.")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("controls.json").read_text())
    for idx in args.case or [1, 3, 2]:
        case = data["configurations"][idx-1]
        source = integer_points(data["sources"][case["source"]]["points"])
        ids = case["labels"]
        points = [source[i] for i in ids]
        corners = [ids.index(i) for i in case["corners"]]
        marked_edges = tuple(zip(corners, corners[1:]))
        family = convex_subsets(points)
        hexagons = sorted(mask for mask in family if mask.bit_count() == 6)
        heptagons = {mask for mask in family if mask.bit_count() == 7}
        assert len(heptagons) == case["expected_heptagons"]
        check_target_hypotheses(points, corners, hexagons)
        g = Geometry(points)
        report = audit(g, ids, marked_edges, hexagons, g.full, heptagons, args.direct)
        expected = {1: (1_050, 0, 1), 2: (0, 0, 0), 3: (120, 36, 0)}
        assert (report["winning_seeds"], report["distinct_triple"], report["distinct_five"]) == expected[idx]
        print(json.dumps({"case": case["name"], **report}), flush=True)
        if args.all_hexagons:
            full = exchange_report(g, ids, marked_edges, hexagons, heptagons, args.direct)
            print(json.dumps({"case": case["name"], "exchange": full}), flush=True)
        if idx == 1 and args.deletions:
            assert len(heptagons) == 1
            for z in labels(next(iter(heptagons))):
                active = g.full ^ g.bits[z]
                survivors = {h for h in heptagons if not h & g.bits[z]}
                assert not survivors
                small = audit(g, ids, marked_edges, hexagons, active, survivors, args.direct)
                assert small["winning_seeds"] == 0
                print(json.dumps({"deleted": ids[z], "case": case["name"], **small}), flush=True)


if __name__ == "__main__":
    main()
