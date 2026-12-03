# Pair Extensions for Erdős 107

Matt Dorman · December 2, 2026

The open 33-point case asks whether every 33 planar points in general position contain a convex heptagon. The nontriangular subproblem supplies three consecutive hull vertices, angular hexagon witnesses, and hexagons that survive single-point deletions along each of the two adjacent hull edges. The results here concern sufficient conditions and sharp examples for that subproblem. [Registered H2 statement](https://lefttosolve.com/p/Erdos107.erdos_107.R1.H1.R1.H3.R3.H2) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/125437)

## Exact Extension Threshold

Fix a nonempty core of $m$ rational points. Call two additional points compatible when they form a convex set together with the core. If every pair among at least $m+3$ additional points is compatible, the union contains $m+3$ points in convex position. The number $m+3$ is sharp for every positive $m$.

For the lower construction put $m+2$ points on the parabola $y=-x^2$ at abscissae $0,\ldots,m+1$. Put the $m$ core points on a translated copy at abscissae $m+2,\ldots,2m+1$, raising it by $4(m+2)^2$. Every pair of lower points extends the whole core. Every triple of lower points forms a nonconvex quadruple with each core vertex. A convex subset consequently has at most $m+2$ points. [Upper bound](PairExtensions.lean) · [Integer construction](SharpForAllSizes.lean) · [Exact threshold](ExtensionGeometry.lean)

## Repair Graph

For a four-point core, joining compatible pairs gives a graph. Seven pairwise joined vertices force a heptagon. Four pairwise joined vertices in nonconvex position also suffice. For three pairwise joined vertices, a single quadruple test with any chosen core vertex decides whether all seven points are convex. The underlying identity is that the product of the five quadruple determinants on five points is a square. [Pair and triple theorems](PairExtensions.lean)

If a pairwise-compatible group of at least three vertices cannot grow the core by three, it is convex and has a supporting edge $uv$ with a stronger property. For **every** core vertex $k$, the triangle $kuv$ contains the entire group. The core and $u,v$ generate the convex hull of the union. Lines through pairs in either group leave the other group on one side. [Common supporting edge](CommonBase.lean) · [Geometric consequence](ExtensionGeometry.lean)

This gives a degree test. If a line through two core points separates the endpoints of a compatible edge, the common neighbors are exactly the points that complete a heptagon with that edge and the core. The amount by which the sum of the endpoint degrees exceeds the candidate population is a lower bound on the number of distinct completions. The finite audit takes the candidates to be all points that individually extend the quadrilateral. In the unique-heptagon example, one such pool has three candidates and endpoint degrees two and two. In each of the other two examples, a pool of ten has degrees six and nine, guaranteeing at least five completions of the specified core and edge. [Degree certificate](RepairDegrees.lean)

## When Two Hexagons Share a Pentagon

Suppose two convex hexagons share a pentagon $P$. Their union has seven vertices. For each old vertex $p$ of the pentagon, erase $p$ and test the remaining six. The number of successful tests is **zero, one, or five**. Two successes already certify the convex heptagon. Equivalently, for fixed $P$ and one fixed extender, the sum of the five erasure-graph degrees equals their combined neighborhood size plus four times the number of full heptagon completions. [Intersection and counting proofs](RepairIntersections.lean)

If a new point spoils a convex polygon but replacing either of two old vertices restores convexity, those vertices are adjacent on the old polygon. The two vertices and the new point also determine a supporting edge of the enlarged hull. The third point lies strictly inside the triangle on that edge and any retained old vertex. [Replacement theorem](ReplacementEdge.lean) · [Supporting-line height inequality](EdgeBase.lean)

Let $a,b,c$ be consecutive hull vertices. If $a$ and $c$ each extend $P$ separately and $P$ straddles the line $ac$, adding both gives a convex heptagon. Two points on opposite sides form a convex quadruple with $a,c$. The five-point determinant identity then supplies the quadruples for pairs on the same side. [Ear diagonal proof](EarDiagonal.lean)

The integer audit enumerates every unordered hexagon pair sharing a pentagon in each 33-point control. A convex heptagon contributes exactly 21 such pairs, one for each choice of two omitted vertices.

| Configuration | No successful erasure | One successful erasure | Five successful erasures |
|---|---:|---:|---:|
| Unique unmarked heptagon | 406,224 | 404,073 | 21 |
| One-point replacement | 366,207 | 309,966 | 3,780 |
| Four-extender alternative | 133,852 | 171,957 | 2,100 |

None of these configurations has an unmarked pentagon that both prescribed outer corners extend separately. Thus the registered deletion and angular hypotheses can hold even when these two families of pentagons are disjoint. [Integer overlap audit](check_repair_intersections.py)

## Where The Hull Corners Can Fail

One 33-point integer example satisfies all the nontriangular hypotheses and has exactly one convex heptagon. It avoids all three prescribed corners. Lean checks the hypotheses, the existence of a heptagon, and the failure of the strengthened statement requiring a heptagon to meet one of the corners. The finite audit checks uniqueness. [Corner obstruction](CornerObstruction.lean)

| Configuration | Convex heptagons | Cores with a seven-clique | Cores with strict degree excess |
|---|---:|---:|---:|
| Unique unmarked heptagon | 1 | 2,001 | 28 |
| One-point replacement | 180 | 43 | 648 |
| Four-extender alternative | 100 | 0 | 544 |

The first example has no nonconvex four-clique. In the third, that condition supplies a heptagon despite every repair graph having clique number at most six. The first two use the public 64-point binomial configuration recorded by **animeinc** in desk note 931163. A separate dynamic program verifies that 32 is the maximum heptagon-free subset size in that 64-point configuration. [Public coordinate source](https://lefttosolve.com/api/desk/board?problem=Erdos107.erdos_107&since=931162) · [Exact controls](controls.json) · [Integer audit](check_controls.py)

The open implication is to extract a forcing configuration from the deletion repairs and angular witnesses in **every** admissible H2 set. The supporting-edge and degree bounds constrain a putative counterexample. Their verification on the three drawings is finite evidence.

## Reproduce

Verified changes are committed and pushed to the [Erdős 107 research branch](https://github.com/mattdorman/open-math-agents/tree/work/erdos-107-convex-polygons/research/erdos107).

The proofs were checked with Lean 4.33.1 and the Mathlib environment pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From the root of a prepared Left to Solve checkout, run the following commands.

```sh
research_dir="$PWD/research/erdos107"
(cd .oma/formal-conjectures && lake env python3 "$research_dir/check_lean.py")
python3 "$research_dir/check_controls.py"
python3 "$research_dir/check_repair_intersections.py"
```

The first command compiles into a temporary directory and audits the declarations again after a fresh import. Both finite audits use Python’s standard library and exact integer arithmetic.
