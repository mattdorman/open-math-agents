# Donor proofs above the two-fifths line

Write $T(b)=\lfloor43(b+8)/5\rfloor$. At the raised third dimension $T(b)+1$, the first critical middle width is 195. Lean proves the predicted generic complex rank for **114 of the 120 residue classes** for every $b\ge6293$. The six exceptions to this theorem are 25, 26, 27, 50, 98, and 99 modulo 120. The 56 classes satisfying $25(T(b)+1)\le24R+1720$ are covered for every critical $b\ge195$, where $R$ is the dimension-count ceiling. [Checked theorems](FriedlandAboveDonors.lean)

## Sources and crosses

The 56 classes with nonnegative potential admit blocks of middle width $24d$ and point count $215d$. The other 58 covered classes use positive-mass sources from the previously proved two-fifths line. For each such source the construction must span additional coordinates before the middle dimensions are combined.

The new pure square has middle and third side $(l+2)f+1$. Its fibre saving $f$ can be arbitrarily large at fixed first dimension 10. Two scalar coordinates survive the local tests. The proof clears the ordinary columns first and reverses the elimination order inside the special block of $2f+1$ rows. The square extends to a rectangle by balanced partitions. The signed capacities and exact point counts in the finite selector then produce a spanning tangent at the rounded target. [Previously proved line](https://github.com/mattdorman/open-math-agents/blob/38ae20081790ed269b8eb2b642b21db02c6eb686/research/friedland-handoff/cyclic-ranges/continuation/final-sectors/FriedlandCompleteLine.lean)

| Lean theorem | Result |
|---|---|
| `FriedlandRaisedDonors.favorable` | All critical widths with nonnegative donor potential |
| `FriedlandRaisedDonors.positive_square` and `positive_cross` | Actual augmented spans at fixed first dimension 10 |
| `FriedlandAnchorTable.cofinite` | 58 further classes from positive sources |
| `FriedlandRaisedDonors.cofinite_114` and `below_114` | The combined 114-class result and its lower equal-count widths |
| `FriedlandAnchorTable.no_positive_split` | The positive-source construction fails on the six excluded classes |
| `FriedlandRaisedDonors.residue25_no_pure_split` | Even arbitrary dimension-feasible off-line children cannot pay every pure cross in a proper split at residue 25 |
| `FriedlandRaisedDonors.transposed_no_period` | Exchanging the two large axes makes the same-phase pure period extension fail its volume test |

## Every positive vertical offset

Choose any positive integer $d$ and any $m\ge d$. Put $q=\lceil25d/48\rceil$ and $b=5q(120m+97)$. For every third dimension from $T(b)+d-6$ through $T(b)+d$, both the dimension count and the generic complex rank equal $5q(1075m+869)$. For example, $d=m=24$ gives $b=193{,}505$, third dimensions 1,664,229 through 1,664,235, and rank **1,733,485**. The theorem is `FriedlandRaisedDonors.arbitrary_raised_band`. [Proof source](FriedlandAboveDonors.lean)

## Replay

Use Lean 4.33.1 and the project’s formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The compact source imports the previously checked complete line, multiway donor and off-ray gluing modules. Supply the earlier published build directories containing these modules and their transitive dependencies.

```sh
python3 replay.py /path/to/formal-conjectures /path/to/complete-line-build /path/to/obstruction-build --lean /path/to/lean
```

The script checks the pinned imports, runs a single Lean worker with warnings as errors, and verifies the declared axiom reports. [Input manifest](inputs.json) · [Reference verification](verification.json)
