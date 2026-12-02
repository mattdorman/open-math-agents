# Cyclic certificates on Friedland’s two-fifths line

The generic complex rank of **10 × 431 × 3,775 is 3,861**. The cyclic construction has eight blocks of 449 points and one block of 269 points. Their third dimensions are 439 and 263, respectively. Two finite-field minors with residues 1,218 and 3,069 modulo 7,723 certify the tangent upper bound. The parameter count excludes 3,860 points. The same rank holds at every third dimension from 3,766 through 3,775. [Endpoint proof](../Friedland431.lean) · [Certificate and mathematical argument](../rank-3861/PROOF.md)

## Consecutive middle widths

Fix the first dimension at 10 and write the third dimension as c = ⌊43(b+8)/5⌋. Let r be its dimension-count ceiling. The top third dimension N is the largest width in the critical range with this same count, so N can exceed c.

| Scope | Checked conclusion |
|---|---|
| Rounded line, every 193 ≤ b ≤ 669 | The generic complex rank at c equals r, for 477 consecutive middle widths. |
| Top endpoints, every 193 ≤ b ≤ 519 | The rank at N and at every ordered third dimension on this plateau equals r, for 327 consecutive middle widths. |

The first row combines the published results through 429, the cyclic certificates at 430 and 431, and 238 further widths covered by the earlier marked-packet criterion in one of its two orientations. The second row also uses the five cyclic certificates below. The next failures of the earlier packet test occur at b=670 on the rounded line and at b=520 when testing the top endpoints. [Rounded-line theorem](FriedlandCyclicRanges.lean) · [Full-plateau theorem](FriedlandFiveTops.lean)

| Middle width b | Rounded c | Top N | Generic rank at N |
|---:|---:|---:|---:|
| 464 | 4,059 | 4,062 | 4,157 |
| 475 | 4,153 | 4,161 | 4,256 |
| 507 | 4,429 | 4,430 | 4,542 |
| 510 | 4,454 | 4,457 | 4,569 |
| 511 | 4,463 | 4,466 | 4,578 |

## Reusing the construction

At a target a × b × c with candidate rank r, the r product points leave a common normal space of dimension D = ab−r. The normal dimension at each marked point is H = D−(a+b−2). A group of m = ⌊D/H⌋ ordinary points leaves s = D mod H equations available. A packet with g groups can use v shared points only if Hv ≤ gs.

In the tight budget, the reduced fraction s/H gives the size of a perfect packet. Division of the required number of relation rows r−c by that packet size gives a repeated packet and one possible remainder. With more slack, the greedy construction uses complete packets, at most one partial packet and ordinary groups. Each occurring shape still needs a full-rank geometric witness. Translation of the cyclic point labels lets one successful minor serve every copy of its shape. [Lean scheduling theorems](FriedlandPacketRules.lean)

At b=431 the values D=449 and H=10 leave nine equations per group after charging 44 private points. Ten groups can share nine more points. The 86 relation rows split into eight such ten-group packets and one six-group packet with five shared points. This gives 8 × 449 + 269 = 3,861 points for 8 × 439 + 263 = 3,775 slices. The planning command below identifies the packet gaps through 519 and a small schedule for each.

```sh
python3 plan_packets.py 430 519 --top --gaps-only
```

## Arbitrarily large middle dimensions

Write b = 120m+s, where m ≥ 2 and 0 ≤ s < 120. A gluing construction increases the middle dimension by 120, the third by 1,032 and the point count by 1,075. On **66** residue classes it proves the predicted generic rank on the rounded line at every scale. On another **50** it attains that same rank one third dimension below the line. The remaining four residues are 23, 70, 71 and 95. The original 430 and 431 examples belong to the last group. [Period theorem and classification](propagation/FriedlandTwoFifthsPropagation.lean)

On the rounded line itself, the generic rank is **within one of the dimension count for every critical b ≥ 193**. More precisely, for each b there is a dense open set on which the rank lies between r and r+1. In the 50 one-slice-short classes, adding a single point to the initial residue block supplies the missing interaction. All later repetitions use their original point count, so the one-point cost is paid only once. [Global window theorem](propagation/FriedlandTwoFifthsGlobalWindow.lean) · [Independent replay](propagation/global-window-verification.json)

## Replay

Run these commands from `research/friedland-handoff` with a built formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. The Python replay checks the source hashes, gives the 430 and 431 proofs separate namespaces, verifies the five other endpoints and checks the range and scheduling theorems. Each Lean invocation uses one worker.

```sh
python3 cyclic-ranges/replay.py /path/to/formal-conjectures . /tmp/friedland-range-check --lean /path/to/lean
c++ -O2 -std=c++17 cyclic-ranges/certificates/direct/verify_direct_batch.cpp -o /tmp/friedland-direct
/tmp/friedland-direct cyclic-ranges/certificates/direct/certificates.txt
```

The C++ verifier reconstructs all seven sets of physical tangent equations, solves for its own normal bases, and checks each complete packet matrix directly. Its pivot products may differ from the smaller Schur-complement minors because the bases and row orders differ. The two tests certify the same full column ranks.
