# Exact rank on 116 residue classes

Fix the tensor format 10 × b × c with c = ⌊43(b+8)/5⌋. The critical range starts at b=193. At every critical width whose residue modulo 120 is outside **23, 70, 71 and 95**, the generic complex rank equals the parameter count ⌈10bc/(b+c+8)⌉. There are no exceptional small widths in these 116 classes. [All-width theorem](FriedlandAllHighClasses.lean)

## From periodic to all critical widths

The multiway construction proves the result for b≥1200. A new, finite gluing argument works below 1200. It divides the middle dimension into two or three components. Each component first reaches the target third dimension using strips with at most eight extra fibres. Only then are the middle components joined. This allows the components to have different widths and different floor remainders.

Lean checks the strip capacities, the sum of the middle widths, and the total point count in each split. A finite table covers widths 192 through 1199 with one exception, b=1032. Width 912 uses transposed packets. The split leading to b=817, for example, uses middle widths 192, 193 and 432. The normalized point budget used in this induction equals the predicted rank on the 116 specified classes. [Finite gluing proof](FriedlandSeedCover.lean)

At the exception the format is 10 × 1032 × 8944. Its generic complex rank is **9,245**. The cyclic certificate uses 43 identical packets, each with seven relation rows and five shared vectors. Its 175 × 175 shared determinant is 59,528 modulo 73,961. The parameter count is exact, with zero spare dimensions. There is also an independent binary construction whose 7,525 × 7,525 determinant is one. [Lean endpoint](../endpoints/Friedland1032.lean) · [Cyclic argument](../certificates/seed-1032/PROOF.md)

## What remains on this line

It suffices to establish the following four rank formulas for every integer m≥6. Conversely, exactness everywhere on this line implies all four formulas. The finite instances below that threshold have already been discharged, including the cyclic cases at b=670, 671 and 695. This equivalence concerns the fixed a=10, two-fifths line. [Four-family reduction](FriedlandExactSectors.lean)

| Middle width | Third width | Predicted complex rank |
|---:|---:|---:|
| 120m + 23 | 1032m + 266 | 1075m + 206 |
| 120m + 70 | 1032m + 670 | 1075m + 627 |
| 120m + 71 | 1032m + 679 | 1075m + 636 |
| 120m + 95 | 1032m + 885 | 1075m + 851 |

The cyclic proof at b=743 also discharges m=6 in the first row. The exact remaining bounds are m≥7 for residue 23 and m≥6 for residues 70, 71 and 95. [Final equivalence](FriedlandExactSectors.lean)

## Replay

With Lean 4.33.1 and a built formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run the following from `research/friedland-handoff`. The build directory may be reused. The replay verifies every input source hash before invoking Lean and records the permitted axiom readbacks.

```sh
python3 cyclic-ranges/continuation/finite-seeds/replay.py /path/to/formal-conjectures . /tmp/friedland-four-families --lean /path/to/lean
```

The obstruction proved separately explains a limit of this gluing argument. For the residue 71, every proper additive split with individually dimension-feasible source blocks fails the necessary cross-dimension test, even when the source third dimensions are allowed off the line. This restricts the construction. Individual cyclic proofs can still attain the predicted rank, as they do at b=431 and b=671. [Obstruction proofs](../obstruction/)
