"""Cover each unmarked convex heptagon by two marked repairs sharing its oriented base.

All labels displayed are the source labels from controls.json. A base is oriented
with the other vertices on its left. The two order words record increasing
counterclockwise angle at a and at c; occurrences of L, R and B are respectively
exclusive to the first repair, exclusive to the second, and in both. The words
are canonical under simultaneous exchange of L and R. Pair and incidence counts
retain the oriented base. The reported incidences refer to actual heptagons. The alternative drawings
preserve the pair, its overlap and both angular orders. They impose no conditions
on the rest of the ambient set.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

from check_controls import check_target_hypotheses, convex_subsets, determinant, integer_points, labels, subset_mask
from check_nested_edge import Geometry


def angular_order(g, origin, vertices):
    ordered = sorted(labels(vertices), key=lambda i: -(g.left[origin][i] & vertices).bit_count())
    assert all(g.left[origin][i] & g.bits[j] for i, j in combinations(ordered, 2))
    return ordered


def true_heptagon(points, vertices):
    """Independent positive-four-product test on all thirty-five quadruples."""
    for a, b, c, d in combinations((points[i] for i in labels(vertices)), 4):
        if determinant(a, b, c) * determinant(a, b, d) * determinant(a, c, d) * determinant(b, c, d) <= 0:
            return False
    return vertices.bit_count() == 7


class EdgeGroup:
    def __init__(self, g, a, c):
        self.g = g
        self.a = a
        self.c = c
        self.ends = g.bits[a] | g.bits[c]
        self.repairs = []
        self.at_a = angular_order(g, a, g.left[a][c])
        self.at_c = angular_order(g, c, g.left[a][c])
        self.rank_c = {v: i for i, v in enumerate(self.at_c)}

    def covers(self, heptagon):
        five = heptagon ^ self.ends
        grouped = defaultdict(list)
        for inside in self.repairs:
            shared = inside & five
            if shared.bit_count() >= 2:
                # Each repair has at least one marked corner not in this heptagon.
                assert shared.bit_count() <= 3
                grouped[shared].append(inside)
        for x, y in combinations(grouped, 2):
            if x | y != five:
                continue
            for p in grouped[x]:
                for q in grouped[y]:
                    assert p != q
                    yield (p, q) if p < q else (q, p)

    def positions(self, inside):
        return tuple(i for i in self.at_a if self.g.bits[i] & inside)

    def layout(self, p, q):
        union = p | q
        at_a = self.positions(union)
        at_c = tuple(i for i in self.at_c if self.g.bits[i] & union)
        tag = {i: "B" if p & q & self.g.bits[i] else "L" if p & self.g.bits[i] else "R" for i in at_a}
        wa = "".join(tag[i] for i in at_a)
        wc = "".join(tag[i] for i in at_c)
        swap = str.maketrans("LR", "RL")
        words = min((wa, wc), (wa.translate(swap), wc.translate(swap)))
        inversions = sum(self.rank_c[i] > self.rank_c[j] for i, j in combinations(at_a, 2))
        assert (words[0] == words[1]) == (inversions == 0)
        return words, inversions

    def inherited(self, p, q, seq):
        """All three turns must be positive by membership in one original repair."""
        if any(self.rank_c[i] >= self.rank_c[j] for i, j in zip(seq, seq[1:])):
            return False
        for i, j, k in zip(seq, seq[1:], seq[2:]):
            triple = self.g.bits[i] | self.g.bits[j] | self.g.bits[k]
            if triple & ~p and triple & ~q:
                return False
        return True


def forward_inherited(groups, points, oracle, ids):
    """Exhaust all candidate fives without looking at known heptagons.

    The assignments of three consecutive turns to two four-chains cannot
    alternate: the first and third triples already use five labels. Thus
    two adjacent turns lie in one chain, using all four of its inner labels.
    The other chain supplies a new first or last vertex in the proper order.
    """
    found = set()
    total = 0
    for group in groups.values():
        before, after = defaultdict(int), defaultdict(int)
        seqs = [group.positions(p) for p in group.repairs]
        for seq in seqs:
            for i, j, k in combinations(seq, 3):
                after[i, j] |= group.g.bits[k]
                before[j, k] |= group.g.bits[i]
        for p, (i, j, k, l) in zip(group.repairs, seqs):
            add = (before[i, j] | after[k, l]) & ~p
            for v in labels(add):
                h = p | group.ends | group.g.bits[v]
                assert true_heptagon(points, h)
                found.add(h)
                total += 1
    assert found <= set(oracle)
    return {"distinct": len(found), "marked_chain_extensions": total,
            "heptagons": [[ids[i] for i in labels(h)] for h in sorted(found)]}


# Each pair of integer arrays gives all interior points in increasing order
# at a. With a=(0,0), c=(1,0), the actual point is (-x/(y-x), 1/(y-x)).
# The arrays were found by fixing x and solving strict linear inequalities for
# the two convex chains and negative quadruples. Only their direct determinant
# checks are needed here.
FREE_DRAWINGS = {
    ('BLRLRRL', 'BRLLLRR'): ((0, 1, 2, 3, 4, 5, 6), (1, 66, 37, 234, 545, 830, 533)),
    ('BLRLRRL', 'BRLLRLR'): ((0, 1, 2, 3, 4, 5, 6), (1, 34, 21, 122, 245, 365, 285)),
    ('LLRRBLR', 'LLRRBLR'): ((0, 1, 2, 3, 4, 5, 6), (1, 306, 909, 1034, 1281, 1710, 1821)),
    ('LLRRBRL', 'LLRRBRL'): ((0, 1, 2, 3, 4, 5, 6), (1, 38, 197, 234, 305, 477, 525)),
    ('LLRRLRLR', 'LLRRLRLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 428, 1487, 1656, 1739, 2132, 2671, 2732)),
    ('LLRRRLLR', 'LLRRRLLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 3662, 8645, 11530, 14531, 18500, 22357, 24085)),
    ('LRBRLLR', 'LRBRLLR'): ((0, 1, 2, 3, 4, 5, 6), (1, 308, 389, 550, 817, 1058, 1093)),
    ('LRBRRLL', 'LRBRRLL'): ((0, 1, 2, 3, 4, 5, 6), (1, 177, 205, 260, 764, 826, 1077)),
    ('LRLRLRRL', 'RLRLLLRR'): ((0, 1, 2, 3, 4, 5, 6, 7), (65, 2, 109, 94, 201, 490, 736, 474)),
    ('LRLRLRRL', 'RRLLLRLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (249, 2, 285, 226, 361, 514, 665, 554)),
    ('LRLRRLLR', 'LRLRRLLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 2101, 2179, 3384, 4166, 5500, 6661, 7594)),
    ('LRLRRRLL', 'LRLRRRLL'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 1442, 3493, 3914, 6977, 10298, 10565, 12498)),
    ('LRRBLLR', 'LRRBLLR'): ((0, 1, 2, 3, 4, 5, 6), (1, 98, 149, 346, 469, 882, 997)),
    ('LRRLBLR', 'LRRLBLR'): ((0, 1, 2, 3, 4, 5, 6), (1, 14, 23, 142, 197, 373, 427)),
    ('LRRLLBR', 'LRRLLBR'): ((0, 1, 2, 3, 4, 5, 6), (1, 20, 35, 148, 203, 428, 567)),
    ('LRRLLLRR', 'LRRLLLRR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 794, 1125, 1210, 1649, 2106, 2501, 2890)),
    ('LRRLLRLR', 'LRRLLRLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 182, 233, 241, 329, 410, 528, 558)),
    ('LRRLRBL', 'LRRRLBL'): ((0, 1, 2, 3, 4, 5, 6), (1, 962, 1285, 3074, 2257, 5146, 6189)),
    ('LRRLRLB', 'LRRRLLB'): ((0, 1, 2, 3, 4, 5, 6), (1, 902, 1205, 2851, 2117, 4771, 5737)),
    ('LRRLRLLR', 'LRRLRLLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 650, 847, 970, 1361, 1830, 2282, 2354)),
    ('LRRLRLLR', 'LRRRLLLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 74, 125, 466, 245, 802, 981, 1070)),
    ('LRRLRLLR', 'RLLRRRLL'): ((0, 1, 2, 3, 4, 5, 6, 7), (17, 2, 69, 42, 241, 690, 1079, 682)),
    ('LRRLRLRL', 'LRRRLLRL'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 642, 917, 2282, 1657, 3866, 4669, 5466)),
    ('LRRLRRLL', 'LRRLRRLL'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 98, 165, 746, 977, 1466, 1541, 1842)),
    ('LRRLRRLL', 'LRRRLRLL'): ((0, 21, 45, 62, 67, 72, 98, 122), (1, 227953783, 432614206, 6239468725, 5871512055, 7120320625, 9996098785, 12556914625)),
    ('LRRRBLL', 'LRRRBLL'): ((0, 23, 52, 76, 78, 79, 96), (1, 2248366, 4665168, 16149630, 17176654, 17401213, 21307936)),
    ('LRRRLBL', 'LRRRLBL'): ((0, 23, 52, 76, 78, 79, 96), (1, 3553785431, 7844910791, 45034877233, 49076228395, 49707340124, 60659083711)),
    ('LRRRLLB', 'LRRRLLB'): ((0, 1, 2, 3, 4, 5, 6), (1, 207, 229, 400, 561, 718, 1153)),
    ('LRRRLLLR', 'LRRRLLLR'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 202, 229, 302, 625, 790, 965, 1090)),
    ('LRRRLLRL', 'LRRRLLRL'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 90, 131, 184, 194, 251, 403, 448)),
    ('LRRRLRLL', 'LRRRLRLL'): ((0, 28, 37, 54, 66, 69, 87, 116), (1, 23531281649, 31004851151, 141882385621, 220339589989, 239794966876, 291751251394, 396750464821)),
    ('LRRRRLLL', 'LRRRLRLL'): ((0, 1, 2, 3, 4, 5, 6, 7), (1, 962, 1445, 2050, 6169, 5610, 6757, 7914)),
    ('LRRRRLLL', 'LRRRRLLL'): ((0, 28, 37, 54, 66, 69, 87, 116), (1, 101411871, 133620639, 1180922027, 1920742043, 2021855936, 2549613272, 3412000743)),
}


def counterdrawing(words, arrays):
    wa, wc = words
    xs, ys = arrays
    n = len(wa)
    assert len(xs) == len(ys) == n and all(x < y for x, y in zip(xs, ys))
    points = [(Fraction(-x, y-x), Fraction(1, y-x)) for x, y in zip(xs, ys)]
    points.extend([(0, 0), (1, 0)])
    assert all(determinant(*q) != 0 for q in combinations(points, 3))

    # Within any one letter, the original chain fixes the order at both anchors.
    occurrences = {letter: iter([i for i, x in enumerate(wa) if x == letter]) for letter in "LRB"}
    vertical = [next(occurrences[letter]) for letter in wc]
    for order, anchor in ((range(n), n), (vertical, n+1)):
        assert all(determinant(points[anchor], points[i], points[j]) > 0 for i, j in combinations(order, 2))
    for excluded in "LR":
        hexagon = (n, n+1, *(i for i in range(n) if wa[i] != excluded))
        assert len(hexagon) == 6
        assert all(determinant(*(points[i] for i in t)) > 0 for t in combinations(hexagon, 3))
    assert all(not true_heptagon(points, subset_mask(h)) for h in combinations(range(n+2), 7))
    return points


def classify_patterns(patterns):
    unions = {}
    proved = set()
    records = []
    for (wa, wc, five), heptagons in sorted(patterns.items()):
        words = (wa, wc)
        if words not in unions:
            witness = FREE_DRAWINGS.get(words)
            unions[words] = counterdrawing(words, witness) if witness is not None else None
        points = unions[words]
        if points is not None:
            n = len(wa)
            assert not true_heptagon(points, subset_mask((*five, n, n+1)))
            proved.update(heptagons)
        records.append({"at_a": wa, "at_c": wc, "five": five,
                        "verdict": "counterdrawing" if points is not None else "unresolved",
                        "covered_heptagons": len(heptagons)})
    drawings = [{"at_a": a, "at_c": c, "x": FREE_DRAWINGS[a,c][0], "y": FREE_DRAWINGS[a,c][1]}
                for a,c in sorted(unions) if unions[a,c] is not None]
    unknown = sum(x["verdict"] == "unresolved" for x in records)
    return {"counterdrawn_five_patterns": len(records)-unknown, "unresolved_five_patterns": unknown,
            "heptagons_with_counterdrawing_layout": len(proved),
            "unions_with_heptagon_free_drawing": len(drawings), "unresolved_union_layouts": len(unions)-len(drawings),
            "records": records, "drawings": drawings}


def audit(points, ids, corners, family, classify=False):
    g = Geometry(points)
    heptagons = sorted(h for h in family if h.bit_count() == 7)
    hexagons = [h for h in family if h.bit_count() == 6]
    check_target_hypotheses(points, corners, hexagons)
    assert all(not h & subset_mask(corners) for h in heptagons)
    marked = [subset_mask(e) for e in zip(corners, corners[1:])]
    groups = {}
    for r in hexagons:
        if not any((r & m).bit_count() == 1 for m in marked):
            continue
        for a, c, inside in g.boundary(r):
            if (a, c) not in groups:
                groups[a, c] = EdgeGroup(g, a, c)
            group = groups[a, c]
            group.repairs.append(inside)

    def original(mask):
        return [ids[v] for v in labels(mask)]

    forward = forward_inherited(groups, points, heptagons, ids)
    patterns = defaultdict(set)
    covered = set()
    inherited = set()
    common_covered = set()
    crossed_covered = set()
    keys = {}
    layouts = defaultdict(Counter)
    by_heptagon = {}
    example = {}
    for h in heptagons:
        assert true_heptagon(points, h)
        incidences = 0
        for a, c, five in g.boundary(h):
            group = groups.get((a, c))
            if group is None:
                continue
            wanted = group.positions(five)
            assert all(group.rank_c[i] < group.rank_c[j] for i, j in zip(wanted, wanted[1:]))
            for p, q in group.covers(h):
                covered.add(h)
                incidences += 1
                key = (a, c, p, q)
                if key not in keys:
                    words, inv = group.layout(p, q)
                    keys[key] = (words, inv)
                    layouts[words]["pairs"] += 1
                    layouts[words]["inversions"] = inv
                words, inv = keys[key]
                if classify:
                    pos = {v: i for i, v in enumerate(group.positions(p | q))}
                    patterns[(*words, tuple(pos[x] for x in wanted))].add(h)
                layouts[words]["incidences"] += 1
                (crossed_covered if inv else common_covered).add(h)
                if group.inherited(p, q, wanted):
                    inherited.add(h)
                    layouts[words]["inherited"] += 1
                    assert true_heptagon(points, h)
                case = "crossed" if inv else "common"
                if case not in example:
                    example[case] = {"base": [ids[a], ids[c]], "heptagon": original(h),
                                     "repairs": [original(p | group.ends), original(q | group.ends)],
                                     "words": words, "cross_inversions": inv,
                                     "five_in_angular_order": [ids[x] for x in wanted]}
        by_heptagon[h] = incidences

    # A successful inherited five requires two intervening B occurrences
    # between the nearest opposite exclusives. An unmarked five has at most one B.
    assert not inherited and not forward["distinct"]
    return {
        "layout_forcing": classify_patterns(patterns) if classify else None,
        "forward_inherited": forward,
        "actual_heptagons": len(heptagons), "covered": len(covered),
        "common_covered": len(common_covered), "crossed_covered": len(crossed_covered),
        "both_covered": len(common_covered & crossed_covered), "inherited_covered": len(inherited),
        "pairs": len(keys), "incidences": sum(by_heptagon.values()),
        "common_pairs": sum(inv == 0 for words, inv in keys.values()),
        "crossed_pairs": sum(inv != 0 for words, inv in keys.values()),
        "single_anchor_layouts": len({wa for wa, wc in layouts}),
        "two_anchor_layouts": len(layouts), "incidences_per_heptagon": dict(sorted(Counter(by_heptagon.values()).items())),
        "layouts": [{"at_a": a, "at_c": c, **layouts[a, c]} for a, c in sorted(layouts)],
        "examples": example,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--case", action="append", type=int, choices=(1, 2, 3))
    parser.add_argument("--layouts", action="store_true", help="Print the full layout and multiplicity table.")
    parser.add_argument("--classify", action="store_true", help="Test whether the order layout forces each covered heptagon; --layouts includes each counterdrawing.")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("controls.json").read_text())
    for idx in args.case or [1, 3, 2]:
        case = data["configurations"][idx-1]
        src = integer_points(data["sources"][case["source"]]["points"])
        ids = case["labels"]
        points = [src[i] for i in ids]
        corners = [ids.index(i) for i in case["corners"]]
        result = audit(points, ids, corners, convex_subsets(points), args.classify)
        assert result["actual_heptagons"] == case["expected_heptagons"]
        if not args.classify:
            del result["layout_forcing"]
        elif not args.layouts:
            del result["layout_forcing"]["records"]
            del result["layout_forcing"]["drawings"]
        if not args.layouts:
            del result["layouts"]
        print(json.dumps({"case": case["name"], **result}), flush=True)


if __name__ == "__main__":
    main()
