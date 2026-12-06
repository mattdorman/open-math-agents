"""Replay the twelve anchored triples and realize an exact 7/6 split."""

from fractions import Fraction
from itertools import combinations

from check_angular_exceptions import integer_scale, sixteen_points, split_point
from check_controls import convex_subsets, determinant
from check_mandatory_cap_edges import implied, line, negate, witness
from check_shared_cap_wedges import side_avoids


CORE = (2, 14, 17)
FRAMES = ((1, *CORE), (*CORE, 0))
UNIT = (0, 0, 1)


def sees(seed, z, chain):
    return all(determinant(z, seed[i], seed[j]) > 0 for i, j in combinations(chain, 2))


def replay(seed, slot):
    base = [negate(line(*seed[:2])), line(seed[15], seed[16])]
    twins = line(seed[slot+2], seed[slot+3])
    assert all(implied([*base, UNIT], line(seed[i], seed[j])) for i, j in combinations(CORE, 2))
    centers = []
    for index, chain in enumerate(FRAMES):
        side = negate(twins) if index else twins
        assert not set(chain).intersection({16, 18, slot+2, slot+3})
        assert all(determinant(*(seed[i] for i in triple)) > 0 for triple in combinations(chain, 3))
        assert all(implied([*base, side, UNIT], line(seed[i], seed[j])) for i, j in combinations(chain, 2))

        # Impose the two additional mandatory edges and negate a comparison
        # on the other anchor. A rational witness shows both choices are needed.
        other_pair = (1, 2) if index else (2, 0)
        z = witness([*base, line(seed[16], seed[17]), line(seed[17], seed[18]), side,
                     negate(line(*(seed[i] for i in other_pair)))])
        assert sees(seed, z, chain) and not sees(seed, z, FRAMES[1-index])
        assert max(mask.bit_count() for mask in convex_subsets(integer_scale([*seed, z]))) == 6
        centers.append(z)
    return centers


def split_population(seed, centers):
    # Stay inside the full seed-line cell of each rational witness. Choosing
    # from a translated parabola makes each previous secant exclude at most two
    # candidate points. The resulting 32 labeled points are in general position.
    old = []
    secants = list(combinations(seed, 2))
    for z, count in zip(centers, (7, 6)):
        signs = [determinant(a, b, z) > 0 for a, b in secants]
        seen = 0
        for exponent in range(1, 1025):
            t = Fraction(1, 2**exponent)
            q = z[0]+t, z[1]+t*t
            if any((determinant(a, b, q) > 0) != sign for (a, b), sign in zip(secants, signs)):
                continue
            if any(determinant(a, b, q) == 0 for a, b in combinations([*seed, *old], 2)):
                continue
            old.append(q)
            seen += 1
            if seen == count:
                break
        assert seen == count
    assert all(determinant(*triple) for triple in combinations([*seed, *old], 3))
    assert all(max(m.bit_count() for m in convex_subsets(integer_scale([*seed, q]))) == 6 for q in old)
    assert all(sees(seed, q, CORE) for q in old)
    assert [sum(sees(seed, q, frame) for q in old) for frame in FRAMES] == [7, 6]


def main():
    seeds = 0
    for flag in (False, True):
        for slot in range(2, 14):
            seed = split_point(sixteen_points(flag, False), slot)
            if not side_avoids(seed):
                continue
            centers = replay(seed, slot)
            if seeds == 0:
                split_population(seed, centers)
            seeds += 1
    assert seeds == 12
    print('12 seeds; 36 unconditional and 144 signed pair implications; '
          '24 opposite witnesses each avoid seven with the entire seed.')
    print('A general-position 19+13 realization gives the two anchored frames exactly 7 and 6 observers.')


if __name__ == '__main__':
    main()
