# Further Endpoints on the Two-Fifths Line

Matt Dorman · December 2026

The first dimension is 10. At middle width (b), the rounded rational
third width is `floor(43(b+8)/5)`. Each entry below gives the highest third
dimension with the indicated predicted rank in the critical range.
A finite-field tangent witness proves the generic upper bound over the
complex numbers, and the dimension count supplies the lower bound.

Every critical middle width **b ≥ 193** on this rounded line now has
the predicted generic rank. The previously checked range of 598
successive widths through 790 remains a set of explicit finite
comparisons. For widths 193–536 the full-plateau theorem also reaches
the maximum eligible third dimension. [Full critical line](final-sectors/FriedlandCompleteLine.lean#L15) · [Final construction and replay](final-sectors/README.md) · [Full plateaus through 536](FriedlandPlateaus536.lean)

The exact rank at each of the ten cyclic endpoints in this continuation
has its own Lean proof over the shared tensor-rank foundation. The
ten-case direct matrix check independently reconstructs the physical
witnesses, including the perfect endpoint at 1,032. [Width 670 Lean proof](endpoints/Friedland670.lean#L4704) · [Width 1,032 Lean proof](endpoints/Friedland1032.lean#L6149) · [Source manifest](release-manifest.json) · [Direct verification](certificates/direct/ten-direct-verification.json)

| Middle width | Top third dimension | Generic complex rank |
|---:|---:|---:|
| 520 | 4,547 | 4,659 |
| 521 | 4,556 | 4,668 |
| 522 | 4,565 | 4,677 |
| 523 | 4,574 | 4,686 |
| 524 | 4,583 | 4,695 |
| 670 | 5,830 | 6,002 |
| 671 | 5,839 | 6,011 |
| 695 | 6,045 | 6,226 |
| 743 | 6,458 | 6,656 |

At widths 670, 671, 695 and 743 the top third side equals the rounded third
side. The respective parameter surpluses are 16, eight, 298 and 164.
Each input is self-contained, and the same C++17 program verifies them. An
alternative pair of small inputs for 520 and 521 checks a common
exception pattern on the second axis. Enlarging that cycle by one
ordinary gap preserves the construction after changing the prime and
the packet sizes. [Five top endpoints](certificates/top-520-524/README.md) · [Three rounded endpoints](certificates/rounded-endpoints/PROOF.md)

At width 743 the two shared-block minors are 10,360 and 4,520 in the
field of order 13,313. A 241-byte certificate reconstructs the witness.
[Width 743 proof and replay](certificates/width-743/PROOF.md)

At width 670, changing two second-axis exponents recovers a deficient
shared matrix. The exponent with index 275 decreases from 2,464 to
2,463, and the one with index 276 decreases from 2,473 to 2,472.
The ordinary matrix has rank 680 in both runs. The 180-column shared
matrix increases in rank from 133 to 180, while the 20-column shared
matrix retains rank 20. The full coupled rank increases from 119,241 to
120,040. [Two-exponent replay](certificates/rounded-endpoints/repair/verify_repair.py) · [Exact comparison](certificates/rounded-endpoints/repair/receipt.json)

The perfect format **10 × 1,032 × 8,944** has generic complex rank
**9,245**. A cyclic witness gives a 175 × 175 determinant of 59,528 in
the field of order 73,961. A separate construction over the binary field
gives a 7,525 × 7,525 determinant of one. The dimension count is exact,
with no spare parameter. [Cyclic proof](certificates/seed-1032/PROOF.md) · [Binary proof](certificates/seed-1032/binary/README.md)

## The Next Endpoint

At **10 × 790 × 6,862**, Lean verifies generic rank **7,077**. This
adds the middle width immediately beyond the interval through 789.
The cyclic verifier over the field of order 28,309 reconstructs the
point configuration from 274 bytes. Its two shared minors are 3,383
and 1,740. The independent binary verifier obtains full column ranks
9,875 and 9,050 for the two packet shapes.
[Lean theorem](endpoints/Friedland790.lean#L6575) · [Cyclic proof and replay](certificates/width-790/PROOF.md) · [Binary proof and replay](certificates/width-790/binary/README.md)

## Exact Residue Classes at Every Critical Width

Write `v(b) = 9b − floor(b/24)`. For every `b ≥ 1200` outside the
residues 23, 70, 71 and 95 modulo 120, the generic complex rank on the
rounded line is exactly `v(b)`, its dimension count. This covers 116
of 120 residue classes. The proof uses gluing with donor blocks of
middle dimensions 192, 312 and 432. The separate all-width theorem
continues to bound the rank within one of the dimension count on every
critical width. [Multiway theorem](multiway/release/FriedlandMultiwayCofinite.lean) · [Gluing construction and replay](multiway/RESULTS.txt) · [All-width bound](../propagation/FriedlandTwoFifthsGlobalWindow.lean)

The finite seed proof and the 1,032 endpoint remove the large-width
threshold. For **every critical b ≥ 193** in the same 116 residue
classes, the rank on the rounded line equals the dimension count.
The two-period mixed construction also settles residue 70 throughout
the critical range. The final three residues, 23, 71 and 95, share one
further finite cap. Promoting a single sample of the class-70 certificate
supplies two independent new directions. The resulting proof covers
all 120 residues and gives explicit third-side plateaus for the final three.
[Earlier class-70 theorem](class-70/FriedlandSeventySolved.lean#L13) · [All critical widths](final-sectors/FriedlandCompleteLine.lean#L15) · [Last three plateaus](final-sectors/FriedlandFinalPlateaus.lean) · [Binary construction](final-sectors/certificate/README.md)

## Other Rational Offsets

For `a = pd`, `d ≥ 5` and `p ≥ h ≥ 3`, put `L = hd−1` and
`c = floor((h(a−1)−p)(a+b−2)/h)`. At every
`b ≥ L(a+1) + hL(a−2)(a−3)`, the generic rank of `a × b × c` is
`(a−1)b − floor(b/L)`. At 4/3 the theorem includes
24 × 23,988 × 520,216 with generic rank 550,313.
[Cofinite theorem](rational-family/FriedlandRationalLines.lean#L675) · [Rational-family replay](rational-family/RESULTS.txt)

For arbitrary positive offsets a residue test determines which sufficiently
large widths have dimension count `(a−1)b − floor(b/L)`. The test is
periodic with period `hL`. On each passing residue the construction
achieves that count once the stated size conditions hold. At offset 2/5
and first side 10, the arithmetic test identifies four lower-charge
classes. The two mixed caps establish the predicted generic rank
on all four.
[Periodic rank criterion](rational-family/stable-release/FriedlandRationalPhases.lean#L33) · [Arithmetic and replay](rational-family/stable-release/RESULTS.txt)

## Replay

To check the eight endpoint certificates, compile once from this directory
and run both inputs.

```sh
c++ -O2 -std=c++17 certificates/rounded-endpoints/verify_endpoints.cpp -o /tmp/friedland-endpoints
/tmp/friedland-endpoints < certificates/rounded-endpoints/certificates.txt
/tmp/friedland-endpoints < certificates/top-520-524/certificates.txt
/tmp/friedland-endpoints < certificates/top-520-524/shared-pattern-520-521.txt
/tmp/friedland-endpoints < certificates/width-743/certificates-743.txt
/tmp/friedland-endpoints < certificates/seed-1032/certificates-1032.txt
python3 -B certificates/rounded-endpoints/repair/verify_repair.py certificates/rounded-endpoints/verify_endpoints.cpp
/tmp/friedland-endpoints < certificates/width-790/certificates-790.txt
```

The individual width-790 endpoint and its shared foundation can be
replayed from this directory with a built checkout of the pinned
formal-conjectures project and Lean 4.33.1 on the path.

```sh
python3 -B endpoints/replay_endpoint.py /path/to/formal-conjectures 790
```

To check the multiway theorem, use a built formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. From this
directory run the following command with those paths.

```sh
python3 multiway/replay.py --project /path/to/formal-conjectures --lean /path/to/lean --base ../propagation/FriedlandTwoFifthsPropagation.lean
```

The four-family replay compiles the finite seeds and the endpoint
proofs in their published layout. [Instructions](finite-seeds/README.md) · [Four-family receipt](finite-seeds/verification.json)

The obstruction replay checks the necessary conditions for additive
gluing and the bound for a finite set of seeds. [Instructions](obstruction/README.md) · [Obstruction receipt](obstruction/verification.json)
