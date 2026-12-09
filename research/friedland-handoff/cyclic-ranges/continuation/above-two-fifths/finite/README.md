# Raised two-fifths widths

For a middle width b and a lift d, take the third dimension to be `n = floor(43*(b+8)/5) + d`. In the critical regime the proved rank is `ceil(10*b*n/(b+n+8))`. In the unbalanced regime the formula is `min(10*b,n)`, using ivillar’s previously accepted unbalanced theorem.

| Lift d | All middle widths b from zero through |
|---:|---:|
| 1 | 697 |
| 2 | 747 |
| 3 | 582 |
| 4 | 632 |
| 5 | 634 |
| 6 | 637 |
| 7 | 759 |
| 8 | 714 |

`FriedlandRaisedFinite.band` proves these eight intervals. `FriedlandRaisedFinite.eight_lifts` gives their common interval through 582. `FriedlandRaisedFinite.selected_through_1199` includes every first-lift width through 1199 except 17 listed in `FriedlandRaisedFinite.remaining`. The exceptions describe the coverage of this particular finite ledger.

The first lift initially passes above the old *critical cap* at widths 193 and 194, where the new third dimension is unbalanced. Within the new critical range, the first increase of the dimension-count rank is at 215. The immediately preceding 20 widths have the same count. At 215 the increase is from 1,926 to 1,927 at third dimension 1,918. `FriedlandRaisedFinite.first_new_price` checks this statement.

The old individual cyclic endpoints handle ten exceptional positive lifts. A new checked certificate gives rank 5,178 to 10 × 578 × 5,040. Sixteen two-block decompositions provide further witnesses. For example, 10 × 650 × 5,659 has rank 5,823 from middle widths 265 and 385. The proof verifies the off-diagonal rectangles as well as the diagonal tangent witnesses.

## Replay

Use the public pinned formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1, and the already published Lean modules listed in `finite-manifest.json`. Compile each named source in the manifest's `checkOrder` to its same-name `.olean` with a single worker and warnings as errors. Every import is listed with its object digest. In a source checkout, use directories containing the matching published modules on `LEAN_PATH`, retaining the pinned formal-conjectures and Mathlib library directories. For the newly added endpoint include both its common cyclic foundation and its `Friedland578.olean`. The lightweight initial result `one_all_to_577` can be imported independently of the new cyclic witness.

All finite bounds here have been kernel-checked. The Python census and split search select inputs only. The Lean files validate their arithmetic, geometric hypotheses, and case coverage directly.
