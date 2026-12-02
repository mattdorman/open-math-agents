# Why the four residual classes need another construction

This argument concerns proper additive splits on the middle axis. Each child has smaller middle dimension, its third dimension can be extended to the parent’s, and the child point counts total at most the parent’s count. For each child the pure cross terms must span the coordinates added in that extension. The argument allows children from other third dimensions, including dimensions off the two-fifths line.

For a source with middle width b, third width c and point count r, set μ = 24r − 215b and Φ = 24r − 25c + 1720. At the predicted rank on the line, μ is negative only in four residue classes.

| b modulo 120 | μ | Φ |
|---:|---:|---:|
| 23 | −1 | 14 |
| 70 | −2 | 18 |
| 71 | −1 | 9 |
| 95 | −1 | 19 |

The necessary dimension count for any child implies that a negative μ costs at least nine units of Φ. The cross-dimension inequality forces Φ to increase strictly between a negative child and a larger sharp target. A class-71 target already has the minimum value nine. At least one child must have negative μ, so every proper split of that target fails even when its children can lie off the ray. [Necessary volume test](SharpGluingObstruction.lean) · [Off-ray theorem](OffRayGluing.lean)

More generally, every feasible negative ancestor of one of the four targets, whenever both potential and cross restrictions hold, is forced back onto the same rounded line at its exact dimension count. The possible potential increases give a quantitative bound. If the largest seed middle width is M, every negative target reached by this type of gluing satisfies **64b ≤ 169M**. Hence each of the four classes has arbitrarily large widths beyond the reach of any fixed finite collection of such seeds. Cyclic witnesses can still attain the predicted ranks at individual widths in these classes. [Finite-seed bound](OffRaySeedBound.lean)

## Replay

From the published `research/friedland-handoff` directory, use Lean 4.33.1 and a built formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 cyclic-ranges/continuation/obstruction/replay.py /path/to/formal-conjectures cyclic-ranges/propagation/FriedlandTwoFifthsPropagation.lean /tmp/friedland-obstruction --lean /path/to/lean
```
