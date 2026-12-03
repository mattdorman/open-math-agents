# Coordinates for the first two raised levels

For d equal to one or two, write S=b+8, C=floor(43S/5)+d and R=ceil(10bC/(S+C)). The critical range begins at b=195 for d=1 and at b=198 for d=2.

The critical dimension count equals 9b−floor(b/24)+e, where e is either zero or one and depends only on s=b mod 120. It equals one in the following classes.

| Raised level | Residues with e=1 |
| --- | --- |
| 1 | 0–2, 24, 48–49, 72–74, 96–97 |
| 2 | 0–4, 24–27, 48–52, 72–77, 96–99 |

The eventual level-two formula has eleven exceptions on the entire natural domain: widths 0–4, 75–77 and 195–197, where the count is lower by one. All precede the new critical range. The actual subcritical rank is min(C,10b). It equals 10b through middle width 49 on the first level and through 50 on the second.

## Common geometric input

The abbreviations in `FriedlandRaisedTwo` use the actual widths. H=9(b−1)+1−R is the normal height, K=b−24H the initial middle width, D=10b−R the common normal dimension, and M=R−8D and J=C−8S the residual point and slice counts. On the entire respective critical domains the following statements are kernel-checked.

- b=24H+K, where K=192+(s mod 24)+24e and 192≤K≤221. The attained ranges are 193–218 on the first level and 196–221 on the second.
- R=215H+9K−8, D=S+H, J=floor(3S/5)+d and M=15H+K−72.
- M>J and H·M≤(M−J)D.
- 25J≤24M+120. The largest value of 25J−24M is 118 at residue 27 on level one and 120 at residue 29 on level two.

The last bound comes from the identity
`25J−24M = 1848+25d−9K−5((43S) mod 5)`.
It is a 120-residue test at each height-independent level.

Increasing b by 240 increases C by 2064, R by 2150 and H by ten. K stays fixed, D rises by 250, M by 150 and J by 144, so M−J gains six. There are precisely 240 initial critical widths with H<10 on each level: 195–434 and 198–437. Every subsequent critical input has a critical predecessor at b−240.

`RaisedTwoSliceCoordinates.lean` supplies `coordinates`, `shift_two`, `initial_height` and `predecessor` in namespace `FriedlandRaisedTwo`. The all-width arithmetic is independent of a geometric cap or spanning witness. `RaisedTwoSliceUnbalanced.lean` proves the actual generic ranks outside the critical range and supplies the all-widths assembly from a critical-range theorem.

`two-slice-residues.tsv` gives the base row of every residue for each level. Add half of the displayed 240-width increments for each 120-step to recover the full affine family. The receipt binds the two proof sources, their compiled objects, standard-only axiom reports and the table. An independent exact-arithmetic sweep checked both levels through b=120119.
