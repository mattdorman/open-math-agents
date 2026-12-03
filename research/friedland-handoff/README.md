# Friedland tensor rank handoff

Matt Dorman · 3 December 2026

The proof now covers a three-slice band. For
`T(b) = floor(43(b+8)/5)`, each of `T(b)`, `T(b)+1` and `T(b)+2`
has the dimension-count generic rank throughout its critical range.
[Three-slice theorem and replay](cyclic-ranges/continuation/above-two-fifths/line/README.md)

Lean proves the generic complex rank for every format on the fixed line
**10 × b × floor(43(b+8)/5)**. At every critical middle width **b ≥ 193**
the rank equals the dimension-count ceiling. The smaller unbalanced
widths use the previously known unbalanced theorem. Friedland’s broader
conjecture for other tensor formats remains open.
[Full-line theorem](cyclic-ranges/continuation/final-sectors/FriedlandCompleteLine.lean#L15) · [All middle widths](cyclic-ranges/continuation/final-sectors/FriedlandAllMiddleWidths.lean) · [Proof and replay](cyclic-ranges/continuation/final-sectors/README.md)

## Two-Fifths Line

Fix `a = 10` and `c = floor(43(b+8)/5)`. For every critical `b ≥ 193`,
the rank is `ceil(10bc/(b+c+8))`. Equivalently, start at
`9b − floor(b/24)` and subtract one when the residue of b modulo 120
is 23, 70, 71 or 95. Adding 120 to b increases the third dimension by
1,032 and the rank by 1,075. At lower third widths with the same count,
the rank follows by projection. For **193 through 536**, the earlier full
plateau theorem also covers each maximum eligible third side.
[Closed formula](cyclic-ranges/continuation/final-sectors/FriedlandCompleteLine.lean#L20) · [Period law](cyclic-ranges/continuation/final-sectors/FriedlandCompleteLine.lean#L27) · [Full-plateau theorem](cyclic-ranges/continuation/FriedlandPlateaus536.lean)

| Middle width | Third dimension | Generic complex rank |
|---:|---:|---:|
| 311 | 2,743 | 2,786 |
| 312 | 2,752 | 2,795 |
| 313 | 2,760 | 2,804 |
| 430 | 3,765 | 3,852 |
| 430 | 3,766 | 3,852 |
| 431 | 3,775 | 3,861 |
| 790 | 6,862 | 7,077 |
| 791 | 6,871 | 7,086 |
| 815 | 7,077 | 7,301 |
| 863 | 7,490 | 7,731 |

The neighboring-width Lean proof narrowed 10 × 430 × 3,766 to 3,852 or 3,853.
Adding the last slice costs 448 dimensions in the parameter count and leaves
eight spare. The original marked-packet construction with the short axis
first needs 86, and the reverse orientation also exceeds its capacity.
Both orientations fail on infinitely many perfect endpoints of this line.

The cyclic construction resolves the last row by exhibiting a full tangent
Jacobian over the prime field of order 3,853. A nonzero minor lifts to the
complex numbers. The parameter count excludes rank 3,851. A compact C++17
verifier reconstructs the 40 × 40 residual determinant, which is 1,194 in
the prime field. A second verifier evaluates all 3,852 points and directly
eliminates a 2,240 × 2,240 matrix with determinant 2,367. Both yield a
coupled system of rank 38,520 with eight spare equations. Lean verifies the
cyclic witness and the resulting complex generic rank in `Friedland430.rank`.
[Mathematical argument and compact replay](rank-3852/PROOF.md) · [Independent direct verifier](rank-3852/verify_direct.cpp) · [Direct replay record](rank-3852/direct-verification.json)

A separate construction over the field of two elements yields determinant
one for a 2,240 × 2,240 normal system. Running `python3 -B verify_star.py`
in its directory regenerates the local normal-chart data from the included
seed and verifies the determinant. [Characteristic-two argument](rank-3852/characteristic-two/STAR-PROOF.md) · [Python verifier](rank-3852/characteristic-two/verify_star.py)

At width 431 the parameter count leaves four spare dimensions. A cyclic
witness over the field of order 7,723 yields a coupled system of rank
38,610 in 38,614 rows. Eight blocks use a 90 × 90 determinant of 1,218.
The final block uses a 50 × 50 minor of 3,069. These nonzero residues
certify the upper bound over the complex numbers. The lower bound follows
from the parameter count. [Mathematical argument](rank-3861/PROOF.md) · [C++17 verifier](rank-3861/verify_gap431.cpp)

For 10 × 790 × 6,862, the cyclic construction over the field of order
28,309 gives a coupled normal system of rank 176,925. Its two shared
minors are 3,383 and 1,740. An independent characteristic-two witness
has projected packet ranks 9,875 and 9,050. The exact generic rank is
7,077. [Width 790 mathematical argument](cyclic-ranges/continuation/certificates/width-790/PROOF.md) · [Binary certificate](cyclic-ranges/continuation/certificates/width-790/binary/README.md)

## Above the Two-Fifths Line

The next band has third dimension `floor(43(b+8)/5)+d`. For d=1, Lean
proves the predicted critical rank from b=195 through 697, and for all
b≥6,293 in 114 residue classes modulo 120. It also proves the rank on
all eight lifts d=1 through 8 at every b≤582. A cyclic witness settles
10 × 578 × 5,040 at rank 5,178. [Raised-line results](cyclic-ranges/continuation/above-two-fifths/README.md)

## Integer and Rational Offsets

For every integer `k ≥ 1`, first side `a ≥ 3k+6` and middle side `b ≥ a`,
set `c = (a−1−k)(a+b−2)`. Whenever `c ≤ (a−1)(b−1)`, the generic complex
rank is `(a−1)b − floor(kb/(a−k))`. Every odd `k ≥ 51` also gives a registered
R3.H3 endpoint at the new cutoff. The first is 159 × 756 × 97,691 of rank
119,091.

For every rational offset represented by `p/h` with `p ≥ 1` and `h ≥ 3`,
choose any integer `d ≥ 5`. Put

    a = pd           t = a+h−2          M = dt
    q = h(a−1)−p     B = (hd−1)t        C = q(M−1)

The generic rank of `a × B × C` is `qM`. Here `C` is the top third dimension
at that rank, and the format meets the residual hypotheses of the proposed
mixed-block reduction. At `p=2, h=5, d=5` this gives the 10 × 312 example
above.

At other widths use `c = floor(q(a+b−2)/h)`. The dimension-count theorem
applies to every positive `b`. The right-neighbor theorem gives the exact
initial interval where increasing `b` by one increases the generic rank
by `a−1`. The immediate left neighbor attains its predicted generic rank,
including its top third dimension at that rank, whenever `h+2 ≤ a`.
For `p<h`, this first-side threshold exactly characterizes feasibility
of either orientation of the marked-packet construction at the left endpoint.

When `p ≥ h`, the rank formula extends to **every sufficiently large
middle width**. Set `L = hd−1`. At any
`b ≥ L(a+1) + hL(a−2)(a−3)`, the generic complex rank at the rounded
third side is `(a−1)b − floor(b/L)`. For instance, every middle width
from 23,987 onward at offset 4/3 and first side 24 is covered.
[Rational-family theorem](cyclic-ranges/continuation/rational-family/FriedlandRationalLines.lean#L675) · [Hypotheses, construction and replay](cyclic-ranges/continuation/rational-family/RESULTS.txt)

## Propagation and Additional Endpoints

The period-120 propagation theorem applies to all widths of the form
`b = 120m+s` with `m ≥ 2` and `0 ≤ s < 120` on the two-fifths line.
In 66 residue classes it proves the predicted rank at the rounded third
side. In another 50 it proves the same rank one third coordinate lower.
The four remaining classes, 23, 70, 71 and 95, have a one-rank window.
[Propagation proof](cyclic-ranges/propagation/FriedlandTwoFifthsPropagation.lean) · [Residue classification](cyclic-ranges/propagation/RESULTS.txt)

For every critical middle width `b ≥ 193` on the rounded two-fifths line,
the generic rank is either the parameter count or one greater. This bound
covers arbitrarily large widths in all 120 residues.
[All-width theorem](cyclic-ranges/propagation/FriedlandTwoFifthsGlobalWindow.lean) · [Replay receipt](cyclic-ranges/propagation/global-window-verification.json)

Multiway gluing, finite seeds, and the first two-period mixed construction
settled 117 of the 120 residues at every critical middle width.
The final proof promotes one existing product sample to an ordinary
tangent point. The same common normal spaces then supply a cap for
residues 23, 71 and 95. Two independent directions raise the binary
weighted rank from 746 to 748 in 750 equations. Earlier finite witnesses
include the endpoint of rank 9,245 at 10 × 1,032 × 8,944 and rank
6,002 at 10 × 670 × 5,830.
[Final three sectors](cyclic-ranges/continuation/final-sectors/README.md) · [Earlier 117 sectors](cyclic-ranges/continuation/class-70/FriedlandSeventySolved.lean#L19) · [Binary cap](cyclic-ranges/continuation/final-sectors/FriedlandCap71.lean#L9)

Five independently kernel-checked endpoint proofs settle the top third
sides at middle widths 464, 475, 507, 510 and 511. A compact C++17
verifier reconstructs all five from 913 bytes of parameters. A separate direct elimination checks all
seven hard endpoints, including 430 and 431. [Endpoint table and reproduction](cyclic-ranges/certificates/README.md) · [Direct seven-case verifier](cyclic-ranges/certificates/direct/verify_direct_batch.cpp)

The general tight and loose packet theorems calculate schedules at variable
widths. Their geometric deductions require witnesses for the packet shapes
selected by the schedule. [Packet scheduling theorems](cyclic-ranges/FriedlandPacketRules.lean)

The weighted-normal child reduction has passed the project checker against
its exact prerequisite. At the time of the check, the parent R2 was pending
in canonical PR #185044. Its child is staged in this handoff for submission
after that prerequisite reaches upstream main.
[Checked child reduction](pending-reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3.R2.H2.R1.lean) · [Checker receipt](pending-reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3.R2.H2.R1.verification.json) · [Parent PR](https://github.com/lefttosolve2/open-math-agents/pull/185044)

## Where to Start in Lean

| Declaration | Result |
|---|---|
| `Friedland430.rank` | Generic rank 3,852 for 10 × 430 × 3,766 in the standalone exact-rank file |
| `Friedland431.rank` | Generic rank 3,861 for 10 × 431 × 3,775 in the width 431 file |
| `FriedlandTwoFifths.plateaus` | All 237 middle widths and their full plateaus |
| `FriedlandTwoFifths.one_slice_before_gap` | Rank 3,852 at 3,765 slices |
| `FriedlandNeighborWindow.ten_by_430` | The one-rank window at 3,766 slices |
| `FriedlandTwoFifths.first_packet_gap` | Obstructions in both orientations at that endpoint |
| `FriedlandTwoFifths.periodic_obstruction` | Infinite family of perfect endpoints outside both orientations |
| `FriedlandThirdCut.critical` | All eligible middle widths at the 3k+6 integer cutoff |
| `FriedlandOuterRational.rational_endpoints` | An explicit infinite family at every positive rational offset |
| `FriedlandNeighborWidths.count` | Exact dimension count at arbitrary positive middle width |
| `FriedlandNeighborRight.right_cutoff` | Sharp linear progression to the right |
| `FriedlandNeighborEndpoints.left_rank` | Left-neighbor ranks and plateau endpoints |
| `FriedlandNeighborPackets.packet_iff` | Exact slack needed by the short-axis packet |

## Replay

Use Lean 4.33.1 and a built formal-conjectures checkout at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From this directory, check the
exact rank with

    python3 replay.py /path/to/formal-conjectures --source Friedland430.lean

The width 431 proof can be replayed with

    python3 replay.py /path/to/formal-conjectures --source Friedland431.lean

The neighboring-width proof can also be replayed on its own with

    python3 replay.py /path/to/formal-conjectures --source FriedlandNeighborWidths.lean

Omit `--source` to replay every published entry point. The script verifies
the source digests, compiles with one worker and warnings as errors, and
compares every printed axiom list with the receipt. The exact-rank source contains 486,017 bytes. Its audit took
141 seconds with one worker and reported only `propext`, `Classical.choice`
and `Quot.sound`. The neighboring-width run
reported 26 axiom lists and used about 13.4 GiB of peak memory.

## November Archive

The earlier handoff contains the integer-line theorem under `a ≥ 4k+6`, an
independent unrestricted pure-rectangle theorem, and an indexed archive
of 8,481 mathematical source files and intermediate attempts.
[Earlier integer proof](FriedlandFullIntegerCritical.lean) · [Pure-rectangle proof](UnrestrictedPureRectangleAudit.lean) · [Former screen misses](former-screen-misses.tsv) · [Source index](source-archive.json)

[Project target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) · [Earlier three-slice proof PR](https://github.com/lefttosolve2/open-math-agents/pull/110046) · [Friedland’s paper](https://arxiv.org/abs/0805.3777)
