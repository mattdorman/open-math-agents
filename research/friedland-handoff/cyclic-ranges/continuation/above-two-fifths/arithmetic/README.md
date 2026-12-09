# One slice above Friedland's complete two-fifths line

Write `S=b+8`, `T=floor(43S/5)` and `p_d=ceil(10b(T+d)/(S+T+d))`. The first raised line has third dimension T+1.

## Exact rank arithmetic

The critical middle widths start at **195**. For every such b, set s=b mod 120 and v=9b−floor(b/24). Then p₁ is v+1 on the eleven residues

```text
0, 1, 2, 24, 48, 49, 72, 73, 74, 96, 97
```

and v on the other 109. Relative to the original line's count p₀, the increase is one on those eleven residues and also on 23, 70, 71 and 95. The other 105 retain p₀. Each increase is exactly one.

The eventual p₁ formula is valid throughout the critical range. If middle widths below that range are also included, the exceptions are b=0,1,2,73,74,193,194, each one below the eventual formula. In the direct p₁-versus-p₀ comparison, b=70 and 71 are two further exceptions. The actual generic rank on the unbalanced part of the new line is 10b when b≤49 and T+1 when 50≤b≤194, by the previously checked flattening and unbalanced theorems. For the critical region the formulas in this package give the dimension count and the packet budget.

`residue-formulas.tsv` contains every residue explicitly. The first critical representative is 240+s for s<75 and 120+s otherwise. For each step to the next representative, add 120 to the middle width, 1032 to the third width, and 1075 to the expected rank.

## Normal packets

Let e be the indicator of the eleven residues and H=floor(b/24)−8−e. The seed width K=192+(s mod 24)+24e takes every value from 193 through 218. Throughout the critical range, b=24H+K and p₁=215H+9K−8.

Eight full packets of width S and cost D=S+H leave J=floor(3S/5)+1 third coordinates and M=15H+K−72 marked points. The residual number of groups u=M−J is positive and the inequality HM≤uD always holds. The stronger u≤H holds uniformly from b=723 and fails at b=722. Under a 120-width step H increases by five, J by 72, M by 75, and u by three. These identities isolate the uniform geometry still required for arbitrary critical widths.

## Any upward displacement

For r=p₀ define C=10b−r and Δ=r(S+T)−10bT. The count at T+d remains r exactly when dC≤Δ. At every b and d≥0 it is

```text
p_d = r + ceil(max(0,dC−Δ)/(S+T+d)).
```

An alternative test involves only coefficients fixed by the residue and displacement. For d≥1 and k≥0 put g=5d−(43S mod 5) and x=(b mod 24)+24k. Then

```text
p_d ≤ v+k   iff   max(0,25g−48x) b ≤ (384+g)x.
```

The exact largest displacement retaining p₀ never exceeds nine at a critical raised width. On the four old low-count classes 23,70,71,95 it is zero. On other residues put x=s mod 24, E=(43(s+8)) mod 5, and

```text
L = floor((48x+25E)/125)
g = 5(L+1)−E
B = floor((384+g)x/(25g−48x)).
```

The maximum displacement is L+1 for b≤B and L thereafter. The residue thresholds in the TSV implement this rule. Across all b≥195, exactly 114 middle widths have the one-slice extension. At b=5317 the maximum is five and the stable value is four. From b=5318 the 120-value stable profile is exact everywhere. This describes a plateau of the dimension count; extending an actual tangent witness to a larger third dimension is a geometric step.

## Verification

The six Lean modules use the pinned formal-conjectures TensorRank development and the public two-fifths-line proof. `RaisedRayArithmetic` contains the complete first-raised count, `RaisedBandArithmetic` the arbitrary-displacement tests, `RaisedSeedCoordinates` the finite-reduction arithmetic, `RaisedBandProfile` and `RaisedBandTally` the exact height of the old-count band, and `RaisedUnbalanced` the actual subcritical generic ranks. The manifest records the source and compiled hashes and all axiom checks. `tables.py` regenerates the residue table and independently checks the formulas through b=120119.
