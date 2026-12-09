# Exact Generic Rank in Residue 70

For every critical middle dimension `b ≥ 193` with `b ≡ 70 (mod 120)`,
the rounded format `10 × b × floor(43(b+8)/5)` has the predicted generic
complex rank. Put `b = 120n+190`, `C = 1032n+1702` and `r = 1075n+1702`.
The rank equals `r` for every third dimension from `C−9` through `C`.
The class includes the independently checked endpoint
**10 × 790 × 6,862 of rank 7,077**.
[Class theorem](FriedlandSeventySolved.lean#L13) · [Plateau theorem](FriedlandSeventySolved.lean#L16) · [Width 790 certificate](../certificates/width-790/PROOF.md)

Together with the earlier finite-seed results, this settles the rounded
line at every critical middle width in **117 of the 120 residue classes**.
Exactness on the entire fixed line is equivalent to the following three
families, with no additional finite cases.

| Middle dimension | Third dimension | Predicted rank | Range |
|---|---:|---:|---:|
| 120m+23 | 1032m+266 | 1075m+206 | m ≥ 7 |
| 120m+71 | 1032m+679 | 1075m+636 | m ≥ 6 |
| 120m+95 | 1032m+885 | 1075m+851 | m ≥ 6 |

[All 117 classes](FriedlandSeventySolved.lean#L19) · [Three-family equivalence](FriedlandSeventySolved.lean#L26)

## The Two-Period Induction

Increasing n by two adds 240 middle coordinates to the fractional packet.
Two ordinary points cover the mixed interaction, and 148 supply the
opposite cap. The remaining finite assertion is the augmented tangent
of format 10 × 240 × 190 with 148 ordinary points, 45 middle-axis fibres
and 2,002 last-axis fibres. The parameter surplus there is four.

Over the binary field, the common normal space has dimension 250. The
weighted matrix has 750 rows and 746 independent columns. The Lean check
verifies 193 local inverse certificates and the inverse for the full
rectangular system. Lifting to the complex numbers gives the required
tangent. [Finite cap theorem](FriedlandCapTwo.lean#L16) · [Binary argument and inputs](certificate/CAP-PROOF.md) · [Inverse verification](packed-rank-verification.json)

The only positive middle width in this residue below 190 is 70.
Its third dimension is 670, above the critical bound of 621, and
the existing unbalanced theorem gives rank 670. [Specialization](small/FriedlandSmallSeventy.lean) · [Upstream proof by ivillar](https://github.com/lefttosolve2/open-math-agents/blob/7348487b2003144d31b916568e865e5c0d6fa0d8/proofs/Arxiv.0805.3777.isGenericRank_of_gt_critical.lean)

## Replay

Use Lean 4.33.1 and a prepared formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From this directory run

```sh
python3 -B replay.py /path/to/formal-conjectures /path/to/research/friedland-handoff /path/to/build --lean /path/to/lean
```

The runner first verifies the earlier finite-sector sources, then the
37 dependency-pinned modules required for `FriedlandSeventySolved`.
The standalone binary check can be rerun beside its certificate with
`python3 -B verify_cap2.py`. It regenerates `MixedCapData.lean` in that
directory. The root-level `generate_packed_ranks.py` regenerates the
16 packed inverse sources from the checked data. [Module manifest](class-70-manifest.json) · [Final axiom readback](FriedlandSeventySolved.json) · [Earlier conditional transfer](related/README.md)
