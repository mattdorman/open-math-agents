# Above the Two-Fifths Tensor Line

The completed proof establishes the predicted generic complex rank at
every critical width on both raised levels, beginning at 195 for the
first and 198 for the second. Together with the original line this gives
a three-slice band. [Complete theorem and replay](line/README.md)

## First Milestone

Fix the first dimension at ten and write `T(b) = floor(43(b+8)/5)`.
At third dimension `T(b)+1`, the first critical middle width is 195.
For every `b ≥ 6,293`, the donor theorem proves the predicted generic
complex rank in **114 of 120 residue classes**. The six classes outside
this theorem are 25, 26, 27, 50, 98 and 99 modulo 120. The theorem also
provides exact ranks in an unbounded seven-width family at every positive
integer displacement. [Donor construction and replay](donors/README.md) · [Cofinite theorem](donors/FriedlandAboveDonors.lean#L1839)

## Finite Bands

For lift d let `n = T(b)+d`. In the critical range the prediction is
`ceil(10bn/(b+n+8))`. In the unbalanced range the rank is `min(10b,n)`
by ivillar’s known unbalanced theorem. The finite band theorem gives that
rank at every middle width from zero up to the bound in each row.

| Lift d | Last middle width in the verified interval |
|---:|---:|
| 1 | All middle widths |
| 2 | All middle widths |
| 3 | 582 |
| 4 | 632 |
| 5 | 634 |
| 6 | 637 |
| 7 | 759 |
| 8 | 714 |

Thus all eight lifted third dimensions attain their ranks for every
middle width through 582. The width-578 certificate gives rank **5,178**
at **10 × 578 × 5,040**. Its cyclic construction uses the field of order
5,179. The two shared-block minors are 5,085 and 5,019.
[Band theorem](finite/FriedlandRaisedBands.lean) · [Endpoint proof](endpoints/Friedland578.lean) · [Finite-field verifier](certificates/width-578/verify_endpoints.cpp)

## Arithmetic

The first two critical regimes begin at b=195 for T+1 and b=198 for T+2.
At each level the arithmetic modules compute the ceiling and describe
the residue-dependent ranks. The tables also give the largest third
dimension with the same dimension count as the baseline.
[Residue formulas](arithmetic/README.md) · [Two-slice coordinates](arithmetic/TWO-SLICE.md) · [Kernel records](arithmetic/verification.json)

## Replay

Use Lean 4.33.1, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the built public
prerequisites. For arithmetic and finite checks, supply their build
directories with repeated `--library` arguments. These include the
two-fifths period and final-line modules, `FriedlandCyclicBase`, the
five endpoints at 464, 475, 507, 510 and 511, the five at 520–524, and
`FriedlandKnownUnbalanced` from the earlier optional all-widths replay.
The receipts record the exact dependencies. Run from this directory
with a separate build directory.

```sh
python3 replay.py /path/to/formal-conjectures /path/to/new-build --lean /path/to/lean --library /path/to/prior-build
c++ -O2 -std=c++17 certificates/width-578/verify_endpoints.cpp -o /tmp/friedland-578
/tmp/friedland-578 < certificates/width-578/certificates-578.txt
```

Use `--sources-only` to verify the arithmetic and finite source digests.
The donor proof has a dedicated replay over the frozen earlier libraries.
[Donor replay and axiom reports](donors/verification.json) · [Finite source and dependency manifest](finite/finite-manifest.json) · [B578 standalone endpoint receipt](endpoints/Friedland578.verification.json)
