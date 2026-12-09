# Generic Tensor Rank on the Two-Fifths Line

For each middle width `b ≥ 193`, let `c = floor(43(b+8)/5)`.
The generic complex rank of the **10 × b × c** format is

    r = ceil(10bc/(b+c+8)).

This is every critical width on the line, with all 120 residue classes
covered. A formula that uses only b is

    r = 9b − floor(b/24) − ε,

where ε is one when `b mod 120` is 23, 70, 71 or 95, and zero otherwise.
Increasing b by 120 increases c by 1,032 and the generic rank by 1,075.
[Critical-range theorem](FriedlandCompleteLine.lean#L15) · [Closed formula](FriedlandCompleteLine.lean#L20) · [Period law](FriedlandCompleteLine.lean#L27)

| Middle width | Third dimension | Generic complex rank |
|---:|---:|---:|
| 791 | 6,871 | 7,086 |
| 815 | 7,077 | 7,301 |
| 863 | 7,490 | 7,731 |

The original Friedland conjecture concerns other tensor formats as well.
This proof establishes the specified line. It also reaches smaller ordered
third dimensions on the same dimension-count plateau. Additional theorems
give the explicit plateaus for the last three residue classes.
[Projection](FriedlandCompleteLine.lean#L35) · [Final plateaus](FriedlandFinalPlateaus.lean)

## One Shared Mixed Cap

The preceding proof settled 117 residue classes. The proofs for residues
23, 71 and 95 use the same finite tangent configuration,
`Aug 10 240 191 149 0 45 2001`. Starting from the earlier class-70
certificate, promote one of its existing product samples to an ordinary
tangent point. This preserves the 250-dimensional common normal space.
Two new independent columns raise the weighted binary rank from 746 to
748 in 750 rows. An explicit two-by-two identity check isolates the new
directions. The kernel checks the finite data, its algebraic implications
and the transfer to complex tensors.
[Finite cap](FriedlandCap71.lean#L9) · [Independently reproducible binary check](certificate/README.md) · [Cap kernel receipt](cap71-kernel.json)

## All Middle Widths

The lower-width cases follow from ivillar’s existing unbalanced-rank theorem.
On the same line, the generic rank is `10b` for `b ≤ 49` and `c` for
`50 ≤ b ≤ 192`. The dimension-count formula above applies from 193 onward.
[All-width statement](FriedlandAllMiddleWidths.lean) · [Small-width specialization](FriedlandBelowRange.lean) · [Upstream unbalanced theorem](https://github.com/lefttosolve2/open-math-agents/blob/7348487b2003144d31b916568e865e5c0d6fa0d8/proofs/Arxiv.0805.3777.isGenericRank_of_gt_critical.lean)

## Replay

Use Lean 4.33.1 and a built formal-conjectures checkout pinned at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From
`research/friedland-handoff`, run

```sh
python3 -B cyclic-ranges/continuation/final-sectors/replay.py /path/to/formal-conjectures . /path/to/build --lean /path/to/lean
```

The replay verifies 52 prior sources and the 24 sources in this package.
It builds their dependency graph with one worker, treats warnings as errors,
and checks the declared axiom reports. To include the theorem for smaller
widths, supply the exact upstream unbalanced proof as
`--known-unbalanced /path/to/FriedlandKnownUnbalanced.lean`. The expected
SHA-256 is `4ef438f2447edd612d8bd1bf0d78dfa616c72088e84f05a50eee6debcac62ca8`.
[Source manifest and dependency pins](line-manifest.json) · [Clean complete replay](clean-replay.json)

For the independent binary check, copy the certificate and two verification
scripts to a temporary directory and run `verify_cap71.py` and
`verify_delta.py` there. The first regenerates the Lean data table. The
second checks the two-column promotion. [Binary certificate and instructions](certificate/README.md)
