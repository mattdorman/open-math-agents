"""Check the sharp four-observer threshold and a 27-point losing one-crossing wall."""

from itertools import combinations
from pathlib import Path

import check_controls
from check_controls import convex_subsets, determinant, labels, subset_mask
from check_short_swap_obstruction import chain_audit
from check_wedge_insertion import points


def heptagons(drawing):
    return {m for m in convex_subsets(drawing) if m.bit_count() == 7}


def main():
    base, before = points(Path(check_controls.__file__).resolve().parent)
    fixed, after = base[:-1], base[-1]
    # Beyond the second anchor, strictly between the last two flank rays.
    outer = [3*a-p-q for a, p, q in zip(fixed[1], fixed[17], fixed[18])]
    assert [r for r in range(2, 19) if determinant(fixed[0],fixed[r],outer)<0<
            determinant(fixed[1],fixed[r],outer)] == [18]
    fixed = [*fixed, outer]
    pre, post = [fixed+[m] for m in (before, after)]
    changed = []
    for t in combinations(range(31),3):
        earlier, later = (determinant(*(q[i] for i in t)) for q in (pre,post))
        assert earlier and later
        if (earlier > 0) != (later > 0):
            changed.append(t)
    assert changed == [(0,1,30)]
    old, current = heptagons(pre), heptagons(post)
    assert len(old) == 238 and len(current) == 123 and current <= old
    # The 41 old anchored hexagons produce the entire family: attach the outer
    # point and any two of the first anchor, the second anchor and the mover.
    anchor_pair = subset_mask((0,1))
    guarded = {m ^ anchor_pair for m in convex_subsets(fixed[:-1])
               if m.bit_count()==6 and m & anchor_pair==anchor_pair and
               all(i>=19 for i in labels(m ^ anchor_pair))}
    assert len(guarded)==41
    expected = {s | subset_mask((u,v,29)) for s in guarded for u,v in combinations((0,1,30),2)}
    assert current == expected
    # In the original drawing's labelling, these six old indices are 26 through 31.
    kept = [*range(19),*range(23,30)]
    limited = [fixed[i] for i in kept]
    assert chain_audit(limited+[before])==(10,7) and chain_audit(limited+[after])==(0,6)
    print('Exactly one crossing. All 123 post-move heptagons require the inserted point and four other old points.')
    print('The 27-point restriction with seven old points loses ten heptagons and finishes with none.')


if __name__=='__main__':
    main()
