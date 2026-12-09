# Generic Complex Rank on Three Consecutive Slices

Matt Dorman · December 3, 2026

Fix the first dimension at ten and put `T(b) = floor(43(b+8)/5)`. For
each of the three consecutive third dimensions `c = T(b), T(b)+1, T(b)+2`
in Friedland’s critical range, the generic complex CP rank is

    ceil(10bc / (b+c+8)).

| Third dimension | First critical middle width |
|---|---:|
| T(b) | 193 |
| T(b)+1 | 195 |
| T(b)+2 | 198 |

The theorem covers every residue modulo 120 on both raised levels.
Below its critical cutoff, each raised level has rank `min(c,10b)` by
the previously established unbalanced theorem. For example, at middle
width 4,825, the rank is 43,224 with 41,564 slices and 43,225 with
41,565 slices. Friedland’s conjecture for arbitrary tensor formats remains
open. [First raised level](FriedlandThreeSliceBand.lean#L28) · [Second raised level](FriedlandThreeSliceBand.lean#L33) · [Three-slice theorem](FriedlandThreeSliceBand.lean#L39) · [All raised widths](FriedlandThreeSliceBand.lean#L52)

The December 6 continuation extends this theorem through `T(b)+3` at every critical width. [Four-slice result and replay](fourth-slice/README.md)

## The Final Step

The earlier donor constructions settle 114 first-level classes. The six
remaining classes use three possible intercepts in the formula
`b = 24h + K` for the normal-space height `h`. On the second raised
level, the first-level theorem supplies donors in 118 classes. The two
remaining classes, 28 and 29, require two more intercepts. Full marked
packets at these five intercepts, together with the fractional packet
proved for both levels, settle the band.
[Reduction to the five intercepts](FriedlandBandClosure.lean) · [Common fractional packet](modules/RaisedBandFraction.lean)

The finite construction initially produced 44 mixed tangent configurations.
Rectangle splits and addition of smaller configurations reduced these to
two binary checks. Their coupled matrices have dimensions 2,256 × 2,256
and 1,131 × 1,131. Both have full rank over the field of two elements.
Lean checked the local systems, both packed left inverses, the lift to
the complex numbers, and the resulting rank theorem.
[Two-witness reduction](modules/RaisedTwoWitnesses.lean) · [First finite cap](modules/FriedlandFiniteJ7A1Cap.lean) · [Second finite cap](modules/FriedlandFiniteD2J7A1Cap.lean)

## Replay

Use Lean 4.33.1 and a prepared formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Supply the unmodified
file proving `isGenericRank_of_gt_critical` from the canonical upstream
repository. That proof, credited to ivillar, has SHA-256
`4ef438f2447edd612d8bd1bf0d78dfa616c72088e84f05a50eee6debcac62ca8`.
[Accepted source](https://github.com/lefttosolve2/open-math-agents/blob/7348487b2003144d31b916568e865e5c0d6fa0d8/proofs/Arxiv.0805.3777.isGenericRank_of_gt_critical.lean)

From `research/friedland-handoff`, run

```sh
python3 -B cyclic-ranges/continuation/above-two-fifths/line/replay.py \
  /path/to/formal-conjectures . /path/to/build \
  --lean /path/to/lean --known-unbalanced /path/to/FriedlandKnownUnbalanced.lean
```

The manifest pins all 208 Lean source files. Human-readable modules in
this release sit beside the previous handoff sources. The archive contains
the generated finite-matrix proof sources. The replay checks every digest,
then compiles in dependency order on one worker. Use `--sources-only` to
check the source graph directly. Passing `--cache` with a flat directory
of previously checked objects enables digest-verified reuse. The recorded
public-layout replay rebuilt nine modules, reused 199 verified objects,
and matched all 208 object digests. All five final axiom audits returned only `propext`,
`Classical.choice` and `Quot.sound`.
[Manifest](manifest.json) · [Finite proof sources](finite-rank-sources.tar.gz) · [Kernel verdict](verification.json) · [Public-layout replay](replay-verification.json)

The physical binary matrices can also be reconstructed using Python’s
standard library and the compact seed records. From `certificates/`,
the following command checks both critical fixtures together with their
height-seven comparison cases.

```sh
for d in 1 2; do
  python3 -B verify_caps.py --compact finite-stars.compact.json --delta "$d" --family 7 \
    --data "/tmp/friedland-data-$d" --tables "/tmp/friedland-tables-$d"
done
```

[Compact input](certificates/finite-stars.compact.json) · [Independent verifier](certificates/verify_caps.py) · [First rank receipt](certificates/delta-one-rank.json) · [Second rank receipt](certificates/delta-two-rank.json)
