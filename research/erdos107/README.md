# Pair Extensions for Erdős 107

Matt Dorman · December 2, 2026

The open 33-point case asks whether every 33 planar points in general position contain a convex heptagon. The nontriangular subproblem supplies three consecutive hull vertices, angular hexagon witnesses, and hexagons that survive single-point deletions along each of the two adjacent hull edges. The bounds below describe how convex pentagons can extend to the hull and which configurations already force a heptagon. [Registered H2 statement](https://lefttosolve.com/p/Erdos107.erdos_107.R1.H1.R1.H3.R3.H2) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/125437)

## The Universal Upper Bound

Write $N=2^{n-2}$. The sharp upper bound is equivalent to the following insertion statement: for **every** general-position $N$-point set that avoids a convex $n$-gon, every point off the old secants forms one with $n-1$ old vertices. The equivalence in Lean uses the registered real-plane definition of the forcing number. The classical lower bound then gives equality. [Universal criterion](UniversalCriteria.lean) · [Registered lower-bound contribution](https://github.com/lefttosolve2/open-math-agents/pull/3954)

For $n=7$, one 32-point order type is now excluded for all realizations and **every real insertion**. Moving one point of the public binomial base across one old line changes the orientation of just the triple with source labels $1,2,21$. Exact enumeration finds 23,199 convex four-sets in the modified base and 23,220 in the original, so the two types are distinct under relabeling. The modified base has 39,441 convex hexagons and no convex heptagon. Its insertion certificate uses 4,061 of the 4,960 old triple signs. Every real placement matching those signs and every insertion off its secants gives a convex heptagon through the inserted point. The kernel checks the geometric implication and the Boolean refutation. The base counts are an independent integer enumeration. [Geometric theorem](MutationGeometry.lean) · [Transfer to the registered plane](RegisteredInsertion.lean) · [Certificate](mutation_saturation.json) · [Integer replay](check_mutation_saturation.py)

Saturation of the original Erdős–Szekeres lower construction has been proved previously. Saturated examples smaller than $N$ are also known, which makes testing every possible old order type essential to this approach. [Damásdi, Dong, Scheucher and Zeng](https://arxiv.org/abs/2312.01223)

An equivalent one-root target is to show that every ordered $N$-point tail contains an $(n-1)$-cup or a convex $n$-gon. A hull vertex supplies the observer in a projective chart. In the other direction an extra apex to the left and above the old secants turns each such cup into an $n$-gon. The existing split-polygon theorem already gives the exact exponential count for opposite chains sharing their right endpoint. A genuine polygon also requires a common left endpoint. [Baek and Balko](https://doi.org/10.4230/LIPIcs.SoCG.2025.13)

For an ordered edge $uv$, let $L(u,v)$ be the maximum number of vertices of a cup ending in that edge and $R(u,v)$ the corresponding starting rank. Take a path $P$ of $n-1$ vertices in angular order at a supporting observer. Suppose an intervening point forms an opposite three-cup with the endpoints of $P$. If every consecutive triple $u,v,w$ of $P$ satisfies $L(u,v)+R(v,w)\ge n$, a convex $n$-gon is forced. A nonnegative turn would finish an $(n-1)$-cup at the observer. Four consecutive negative turns, in the seven-point case, finish a six-cap that joins the opposite three-cup. The proof works at every size. The missing population theorem is what forces such an obstruction, or another polygon, on an unrestricted input. [All-size construction](ChainForcing.lean) · [Exact rank threshold](ChainRanks.lean)

In the replacement control the argument needs only twelve convex hexagons and one radial order on fourteen labels. They force four candidate rooted heptagons or the unrooted heptagon on $18,16,12,11,10,5,2$. The drawing realizes the latter. [Four threatened turns](FourteenChainForcing.lean)

## A heptagon across a change of orientation

Fix two points $a,c$ and raise a point $b$ whose abscissa lies strictly between theirs. Suppose only the orientation of $abc$ changes, from positive to negative. If every old heptagon contains $a,b,c$, all of them disappear. A new heptagon exists exactly when the old drawing contains a convex hexagon omitting $b$ with directed edge $c\to a$. Inserting $b$ gives the new heptagon. Erasing $a,c$ from the hexagon gives the four-point competing core. The same equivalence holds for a target of any size at least four. Lean checks the correspondence at these cardinalities over the rationals and the fixed-core criterion for arbitrary real drawings by simultaneously realizing both orientation patterns over the rationals. [Supporting edge](OppositeWallEdge.lean) · [Real-coordinate theorem](RealWallEdge.lean) · [Simultaneous realization](RationalWall.lean)

An exact integer audit reconstructs both families of changed heptagons from their hexagons. On the 32-point modified binomial example, a single flip destroys 177 heptagons and creates zero, even with 16 other points on the replacement side of the edge. On the 33-point unique-heptagon example, a single flip destroys the only heptagon and creates 2,001. The unresolved assertion is that every legal move threatening all heptagons on 33 points must have at least one such opposite-side hexagon. [Replay both examples](check_opposite_wall_edge.py)

Seventeen points on the replacement side suffice when they have the same angular order from both endpoints. Orient the edge toward $a$ and list the points in that common order. The projective chart preserves every triple sign and makes its first coordinate strictly increasing. Baek's four-cap theorem, reflected vertically, gives a four-cup or a convex heptagon on these 17 points. The cup together with the two endpoints is a supporting hexagon and gives a replacement heptagon. The other alternative is already a heptagon omitting the changing triple. In the 32-point example all 16 points on the replacement side have the common order, so the one-sided threshold is sharp. The unrestricted 33-point case still includes configurations with fewer than 17 in common order. [Baek's theorem](https://arxiv.org/abs/2206.04260) · [Projective transfer](WallEdgeChart.lean)

The seventeen-label counting premise is also proved in the pinned Lean kernel. Source clauses encode the signed turns of ordered chains, and the kernel checks every source-clause interpretation and every unit-propagation deduction. This gives the ordinary four-cup-or-heptagon theorem at 17 and the replacement theorem for a real observer without an external premise. The solver regenerates the certificate byte for byte; the Lean build reads it offline. A separate finite audit checks the 16-point witness. [Author's Lean formalization](https://github.com/jcpaik/erdos-tuza-valtr) · [Finite replay](check_aligned_wall.py) · [Lean counting proof](AngularSeventeen.lean) · [Real replacement theorem](SeventeenWallBridge.lean)

### When the endpoint orders disagree

Orient the replacement edge from $u$ to $v$. List seventeen of the points on its positive side by their angular order from a point $d$ on the closed segment $uv$. Suppose the first fifteen occur in this order from $v$, and the last fifteen occur in this order from $u$. Then these points supply either a heptagon omitting the moving triple or a hexagon on the replacement edge. Only the middle thirteen must agree at both endpoints. For a four-cup viewed from $d$, two determinant identities propagate the first comparison at $v$ forward and the last comparison at $u$ backward. Lean checks this propagation over ordered rings and its seventeen-point application to Baek's published bound. [Endpoint comparisons](ObliqueWall.lean) · [Baek's theorem](https://arxiv.org/abs/2206.04260)

For seventeen points whose endpoint orders differ by a single adjacent swap, the one-sided test has an exact boundary. A swap starting at position 1, 2, 15 or 16, counted from one, satisfies the preceding criterion by choosing an endpoint as the observer. For each of positions 3 through 14 there is a nineteen-point integer drawing, including the two endpoints, with no heptagon and no hexagon supported on that edge. Thus the remaining points of the plane can matter even for one swap. On two actual critical 33-point drawings with a common order of length 16, a single flip destroys all 180 heptagons and creates 146 (an end swap) or 190 (an interior swap). [Exact constructions and replay](check_angular_exceptions.py)

The middle thirteen are all that need agree. In a nineteen-point example the midpoint satisfies both partial-order tests, the longest common order has length exactly 13, and there is no heptagon anywhere. The two endpoints support 112 convex hexagons. The proof transfers an interior observer from a real critical wall to a rational model by preserving its strict angular comparisons in an open neighborhood. [Midpoint example](check_angular_exceptions.py) · [Real wall and observer](ObliqueReplacement.lean)

### Two blocks in opposite orders

On the replacement side, take two groups, each internally in the same angular order at the two endpoints. Suppose one endpoint sees the entire first group before the second, and the other sees them the other way around. Sizes **7 and 7**, **11 and 2**, or **16 and 1** suffice, with the group sizes taken in the direction specified in the theorem. Unless the first group already provides the supporting hexagon, it contains a cap. A cup in the second group joins that cap to form a stationary heptagon, or the second group already contains a heptagon. At a critical wall every old heptagon includes the moving point, so a supported hexagon must exist. The real-coordinate theorem returns seven labels containing the changed triple, convex after the move and nonconvex before it. [Real critical-wall theorem](CriticalWallBlocks.lean) · [Seven and seven](SkewWallBlocks.lean) · [Eleven and two, sixteen and one](SkewWallFan.lean)

An exact critical drawing on 33 points has two reversed blocks of ten and longest common order ten. Its unique old heptagon disappears and 41 replacements appear. The 7-and-7 threshold for the two-block test is sharp in each block: explicit 6-and-7 and 7-and-6 drawings have neither a supported hexagon nor a heptagon. [Critical flips](check_angular_exceptions.py) · [Sharp local examples](check_skew_wall_blocks.py)

For two nonempty internally aligned blocks of sizes $s,t\le16$ in these opposite orders, the local test forces its hexagon or heptagon **exactly when** $(s,t)$ dominates $(7,7)$, $(11,2)$ or $(16,1)$ coordinatewise. The three maximal failing pairs are $(6,16)$, $(10,6)$ and $(15,1)$. Integral configurations at those pairs have neither a supported hexagon nor any heptagon. Taking subsets realizes every smaller pair. Thus **23** points suffice for every such two-block split, and 22 can fail. In a mixed convex polygon the northwest vertices form a cap and the southeast vertices form a cup. The pinned Lean kernel checks the equivalence, all three size obstructions, and the passage to an actual new polygon across a real critical wall. [Exact classification](SkewWallThreshold.lean) · [Integral obstructions](SkewWallObstructions.lean) · [Real replacements](CriticalWallBlocks.lean)

### Using points on both sides

Fix two of the other four vertices of a disappearing heptagon. Consider replacement-side points whose segments to **both** fixed vertices cross the open edge. Seven such points in common angular order already force a stationary heptagon. If three old vertices are fixed, two aligned crossing points suffice. The test comes from gluing two convex polygons along the common edge, and compatibility of whole ordered chains can be checked at their ends. Six aligned points can also suffice when an additional point interleaves at one endpoint and precedes the six at the other. An integer example with only the six has no heptagon. Adding the interleaving point creates exactly one. [Two-sided theorem](CrossWallChains.lean) · [Checked sharpness example](CrossWallExample.lean)

The replacement side alone can fail at its maximum possible population. There is a 32-point integer configuration with two endpoints and 30 other points on one side in exactly opposite angular orders. Its largest convex subset has size six, and every convex subset containing both endpoints has at most three points. Taking any 26 of the 30 gives a local obstruction at the largest side size compatible with a disappearing heptagon on 33 points, since four of the other 30 labels belong to that heptagon on the old side. Whether points on the other side permit a critical completion is a further condition. [Kernel-checked construction](SkewWallObstructions.lean) · [Exhaustive replay](check_angular_exceptions.py)

### Ruling out critical completions of a reversed side

For a sequence seen in opposite orders from the endpoints, the first point's interval in the projective chart contains all the others. If the first point extends the old hexagon, those seven vertices already form a stationary heptagon. If it fails, one of the four inner vertices of the old hexagon lies on a flank of the whole sequence. On one flank that vertex and an endpoint complete a five-cup to a heptagon. On the other flank the opposite endpoint completes a five-cap. Thus a reversed sequence containing both five-chains is incompatible with criticality. With an old-side vertex on each flank, 21 reversed vertices suffice by the classical five-cup/five-cap bound. These implications are kernel-checked. [Old hexagon](OldWallHexagon.lean) · [Outermost interval](MissedWallFlank.lean) · [Two flanks](FlankedWallChain.lean) · [Single-flank argument](NestedWallCompletion.lean)

Every one of the **27,405** ways to retain 26 labels from the thirty-point example preserves both five-chains. Five positive rows and 21 negative rows certify the four-deletion property. A separate integer enumeration checks all the deletions. For every real realization of each retained triple-sign pattern with the reversed endpoint orders, an old heptagon through the moving triple forces a heptagon omitting the moving point in both drawings. This conclusion uses only the signs of the retained labels and holds for every admissible placement of the old-side vertices. [Real survivor theorem](ReversedRealWall.lean) · [All four-label deletions](ReversedDeletion.lean) · [Integer replay](check_angular_exceptions.py)

For an arbitrary reversed 26-point side there is also a connection to the mixed Erdős–Tuza–Valtr bound. Theorem 5.2 of Michael Schroeder's September 2026 preprint states that 26 points with distinct abscissae in general position force a five-cap, a six-cup or a convex heptagon. Applying it in the two endpoint orders supplies both five-chains unless a stationary heptagon is already present. The implication is checked in Lean with this mixed bound as an explicit input. The preprint's finite checks use native evaluation. A replay of the general mixed-bound certificate in this repository’s pinned kernel remains open. [Mixed-bound transfer](NestedWallCompletion.lean) · [Preprint, Theorem 5.2](https://michaelschroeder.ai/research/ErdosSzekeres/erdos_szekeres_upper_bounds_v1.pdf#page=8) · [Author's verification notes](https://michaelschroeder.ai/research/ErdosSzekeres/companion)

### Thirteen points across a single angular swap

At a single interior swap, deleting either swapped label leaves 16 aligned points. Unless the replacement hexagon already exists, each deletion contains a six-cap. For each cap, its five consecutive secants put every old-side point in at least one of five closed half-planes, or that old point completes the cap to a stationary heptagon. Some secant must cover at least three of the thirteen. Ten four-point tests give the exact test for any one old point on the cap. [Six-cap restrictions](SixCapOldSide.lean)

The endpoint four-cups that fail to make the supporting hexagon point in opposite directions through the same swapped pair. With the inner and outer members denoted by $u,v$, write the two cups as $(u,v,r,s)$ and $(l,k,v,u)$. The six selected labels have two relevant ray orders from old-side observers. Within either class, the lines through observer pairs must also put its designated two middle labels on opposite sides in the prescribed order. Seven observers satisfying one such cut give a stationary heptagon. If the two cuts account for thirteen old labels between them, a seven-set omitting the moving point is convex both before and after the real flip. A checked six-observer example has no heptagon, even with the anchors and both four-cups supplied. [Sector conditions](PentagonCut.lean) · [Real survivor](RealCupCut.lean) · [Sharp six-observer example](OpposingCupExample.lean)

A single obstructed pentagon also gives two smaller tests. For eleven old labels the middle-edge cut suffices, and six suffice for an end-edge cut. A thirteen-point old side need not satisfy one of these ray-order hypotheses. [Ten-observer example](PentagonCutExample.lean)

### Two interior obstructions with no 13-point completion

Take the two anchors and the seventeen points of the unreflected integer construction in the single-swap replay. For swaps starting at positions **5 and 6**, counted from one, any thirteen general-position points strictly across the anchor line force a convex heptagon among these 32 stationary points. The thirteen may be anywhere in that open half-plane. Consequently a move of the remaining point cannot destroy all old heptagons in either configuration. The same conclusion holds for affine copies, including reflections. Reversing the angular orders puts the swaps at positions 12 and 11 respectively.

The geometry uses the seed's triple orientations in the order of projection normal to its anchor line, with a tangential tie-break. The opposite-side points come first in that order. For any drawing avoiding a heptagon, its sorted four-point packets obey the sign-change law. Reachable cup and cap lengths give a satisfying assignment unless a seven-chain or a cup and a cap sharing their two endpoints produce a heptagon. Lean checks this implication into the registered real-plane seven-gon statement, including arbitrary unsorted placements of the thirteen points. The two numerical exclusions are supplied by independent unit-propagation replays. The pinned Lean theorems retain the Boolean refutation as an explicit premise. [Geometry and projection order](FixedSwapStationary.lean) · [Registered heptagon](FixedSwapRegistered.lean) · [Regenerate and replay both refutations](check_fixed_swap_completion.py)

The first refutation uses 117,391 deductions and the second 116,414 with the pinned solver. Neither refutation uses a partition into secant cells or a specified order among the thirteen input points before projecting them. The verifier also offers a coordinate-specific cell audit. These results concern two signed seed patterns with their separating projection orders. The other interior-swap realizations remain a further question.

### Recursively separated stationary sets

Suppose the 32 stationary points, in increasing order of a separating coordinate, can be divided recursively into two consecutive nonempty groups down to singletons. At each cut, all increasing triples using two left vertices and one right vertex have one sign, and all triples using one left vertex and two right vertices have one sign. Both signs may vary independently from cut to cut. For **every** such drawing, seventeen points on one side in a single interior swap and thirteen on the other force a stationary heptagon. Only the 32 stationary points need admit the decomposition. There is no condition on the angular order of the thirteen old-side points. [Geometric theorem](SplitInteriorSurvivor.lean) · [Registered real-plane heptagon](SplitRegistered.lean) · [Cut capacities](SignedSplitCapacity.lean)

The certificate records the two endpoints, the two swapped labels, the earlier and later replacement-side labels, and the opposite-side labels as seven colors. Only these presences and certain orders between colors are needed. A heptagon-free split tree on 32 leaves must achieve equality in each of its two child capacity bounds at every cut forced by the root. The resulting marked counts cannot split consistently because an admissible cut of an excluded parent always leaves an excluded child, while an actual colored leaf cannot be excluded. The pinned kernel checks all 29,016 mask and sign cases and all 904 admissible child outcomes. A standalone program reproduces the numerical tables. [Capacity table](SignedSplitBudget.lean) · [Angular pattern](InteriorPattern.lean) · [Certified exclusion](MarkedSplitAudit.lean) · [Table replay](check_marked_split_tables.py)

The unrestricted question still includes stationary sets that have no such recursive decomposition and do not match the two computed seed families.

### What the thirteen old points can miss

A 30-point integer example retains all thirteen old-side points and both opposed four-cups on the replacement side. Its fourteen replacement-side vertices have a single interior swap starting at position 11. The legal move destroys every one of the 147 old heptagons and leaves none. The kernel checks legality, the two cup witnesses, the old heptagon and the absence of every post-move heptagon. Two independent counting methods check the exact number lost. A proof at 33 must use more than the six labels in the two forced cups together with the thirteen old labels. [Checked example](ShortSwapObstruction.lean) · [Exact coordinates](short_swap_obstruction.json) · [Replay](check_short_swap_obstruction.py)

There is a separate limit to a purely combinatorial argument at a hull endpoint. At eleven interior swap positions, explicit abstract triple-sign tables satisfy the five-label oriented-matroid tests, the required old five-cup, and the cup, cap and polygon exclusions. A determinant-product identity rules out a real realization of each table. In the central example the candidate avoids every heptagon in the ordered quartet test. Five rounds of adding realizability conditions produce a table that passes 1,920 previously learned cuts and violates a further nine-label inequality. These examples identify geometric information missing from the relaxation. [Sign witness](HullEndpointSignWitness.lean) · [Geometric contradiction](HullBracketObstruction.lean) · [Nine-point rule](NineBracketCut.lean) · [Refinement replay](check_hull_bracket_refinement.py)

### Sparse orientation certificates

The two 17-plus-13 completion results extend to any general-position real drawing with the prescribed separating projection order and a short list of seed signs. The first list contains **31** of the 969 possible increasing triples. The second contains **33**. The first list places no orientation conditions on any seed triple containing the second anchor. That anchor still defines the separating line and projection order. Thus every admissible assignment of the unlisted signs is covered, including drawings that cannot be identified with a particular set of integer coordinates.

The pinned Lean theorem translates each short signed list to the registered convex-heptagon predicate. With exactly those signed units, the independent replayer verifies an empty clause in 243,626 deductions for the first list and 116,800 for the second using the pinned solver. No secant-cell or x-order assumption among the thirteen old labels is added. These numerical refutations remain explicit premises in the Lean statements. [Signed lists and theorem](SparseSwapCompletion.lean) · [Independent replay](check_fixed_swap_completion.py)

### Two heptagons from three local windows

In endpoint angular order, select two side points before the swapped pair and two after it. On this ordered list of six side points, take the three overlapping windows of four. Adjoin both endpoints to each window. If each of the three resulting six-point sets admits a recursive cut with homogeneous mixed-triple signs, then deleting either swapped point from the eight gives a convex heptagon. These two witnesses use only stationary points. Each window may use a different tree and leaf order. [Two heptagons](LocalSwapSurvivor.lean) · [Six-point test](SixPointSplit.lean)

The kernel checks the six-point obstruction by testing the first two levels of every possible cut in all 720 leaf orders. Applied to the three windows, it forces the three consecutive turns in each remaining five-point sequence. The endpoint angular order then forces all its triple signs. In the positive integer example exactly the two named heptagons occur. A second example passes the two outer window tests, fails the middle one and has zero heptagons. [Exact examples](check_local_swap_windows.py)

### Normalizing all the gaps of one drawing

A 32-point ordered drawing that avoids a convex heptagon and a six-cup has a representative with the same abscissae and integer ordinates satisfying a condition at all 31 gaps. At each gap either every crossing triple turns positively, or the largest cups to its left and right have total size at least six. The monotone lift tracks the first gain of a polygon as one triple changes orientation. For a separate local test, two initial turns and five fan turns on ten ordered points force a six-cup or a convex heptagon. [Deformation](PositiveBoundary.lean) · [Simultaneous cuts](IndexedHinge.lean) · [Seven prescribed turns](RankFanGeometry.lean)

The same gap alternative holds for abstract orientation assignments whose four-point packets change sign at most once. Completing a gap makes every crossing triple positive and preserves that packet condition. [Abstract cut theorem](AbstractHinge.lean)

### Where division into halves can fail

An integer configuration of 15 points avoids convex hexagons and five-cups. Of all 245,760 ways to omit one point and color the others red or blue, none gives two color classes that both avoid convex pentagons and four-cups in the inherited order. Omitting two points suffices in this example. The kernel checks the geometric and coloring certificates. [Counterexample](HalvingCounterexample.lean) · [Exact enumeration](check_halving.py)

### A four-part reduction at homogeneous cuts

For an ordered configuration that splits into a left and a right block, two signs describe its mixed triples, according to which block contributes the pair. The reduction uses this split to combine bounds on the two blocks. The three companion proofs establish the truncated-binomial inequality, the geometric join and the classical cup–cap range. The remaining hypothesis asks for a deletion bound when no homogeneous cut exists. [Original reduction](cut-capacity/CutReduction.lean) · [Binomial weights](cut-capacity/BinomialWeight.lean) · [Joining chains](cut-capacity/SeparatedJoin.lean) · [Classical range](cut-capacity/ClassicalRange.lean)

These four files preserve the original source bytes. The checker builds them in a temporary module directory and imports each child separately against its own parent. The project subsequently assigned that parent number to a different statement. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/90723)

### What thirteen opposite-side observers can force

Suppose the thirteen points across the anchor line see the seventeen in one common angular order. Sort the thirteen by their rays from the first of the seventeen and compare their order at the last. If seven retain the same relative order, a convex heptagon already exists among the thirty stationary points. It also suffices to start with any four vertices forming a four-cup in the common order. An oriented-area identity propagates agreement at the two ends to every intermediate vertex. The seventeen supply a four-cup or a heptagon. The seven selected observers then supply either a three-cup that joins the four or a heptagon of their own. [Opposite-side secants](OppositePairLines.lean) · [Real wall theorem](RealOppositePairLines.lean)

There are two short tests for the required subsequence. It exists if at most seven of the 78 lines through pairs of old points separate the first and last vertex. It also exists if no three old points appear in reverse order. The first bound follows from Turán's theorem and the second by partitioning the observers according to whether they have an earlier inversion. In both integer examples the swap starts at position eight and all 588 choices of flanking labels fail a window. Each side together with the two anchors avoids a heptagon, and there is no replacement hexagon on the anchor edge. One example has exactly seven separating lines and a reversed triple. The other has thirty separating lines and no reversed triple. In each case the replay identifies a convex seven using four points from one side and three from the other. [Exact examples](check_opposite_pair_lines.py)

### The exact obstruction to all flanking choices

Write the six side labels in angular order as $l,k,u,v,r,s$, with $u,v$ the swapped pair. For three points let $[x,y,z]$ denote their oriented area. All three window tests pass exactly when $[l,k,v]$, $[k,u,r]$ and $[v,r,s]$ are positive. Call a left point $k$ eligible if an earlier $l$ passes the first test, and a right point $r$ eligible if a later $s$ passes the third. Consequently every choice fails exactly when $[k,u,r]<0$ for every eligible pair. Equivalently a line through $u$ puts $v$ and all the eligible flanks strictly on one side. A continuing turn can already give a convex hexagon supported on the original edge, which is a separate way to obtain a replacement. [Window test](WindowCriterion.lean) · [Eligible pairs](FailedWindowRectangle.lean) · [Exposing line](ExposedWindowFlanks.lean) · [Supported hexagon](FailedWindowSupport.lean)

Two old points on opposite sides of the line through the twins form a triangle with $v$ containing $u$ in its interior. For an exposing line to put *all* old points on the other side, it suffices and is necessary to compare each eligible flank with old rays on the corresponding side of the twin line. [Old-point triangles](OldFlankTriangles.lean) · [Common separator](OldRaySeparator.lean)

Two integer 33-point controls each split the old points six to seven across the twin line. Every choice of flanks fails. In both drawings a legal move destroys 147 heptagons and creates zero, while mixed heptagons survive. In the second drawing, none of the thirteen old points individually extends any of the anchored seed's convex hexagons. Its 198,961 stationary heptagons each use at least two old points. An independent chain count reproduces the totals. [Exact controls](check_failed_windows.py)

### Four opposite vertices and three intervals

Fix four old-side vertices in common angular order at the anchors. A replacement-side vertex reaches an old vertex when the segment joining them crosses the open anchor segment. If fifteen of the seventeen replacement vertices each reach at least two of the four, a real legal wall has a surviving or replacement heptagon. Fourteen suffice when they all belong to one aligned deletion of the swapped pair. In that deletion the reachable old labels form intervals. Assign each doubly covered vertex to one of three consecutive old pairs. On fourteen ordered vertices the pinned kernel forces a four-cup, a heptagon, or three positive triples with disjoint open index spans. In the third case a positive triple stays with a single old pair and the two anchors complete the seven. A 13-vertex example avoids all three alternatives. [Fourteen-vertex packing](ThreePositiveIntervals.lean) · [Crossing argument](OppositeFourCoverage.lean) · [Real survival or replacement](RealIntervalCoverage.lean)

When the whole old side is aligned, five of the thirteen old points per replacement vertex suffice under the same population thresholds. The four old positions 4, 5, 9 and 10, counted from one, occur at least twice in every interval of length five. No four choices double-hit every length-four interval. In an exact 33-point example all 78 flanking choices fail, each replacement vertex reaches exactly five old vertices, and no fixed old pair is reached jointly by seven replacement vertices. The move destroys 126 heptagons, creates zero and has 17,770 heptagons on its stationary labels. None of the old points individually extends a convex six in the anchored seventeen-point side. [Thirteen-point theorem](ThirteenIntervalCoverage.lean) · [Exact replay](check_opposite_coverage.py)

### A six-cap common to both deletions

For any of the twelve interior swap positions, suppose the seventeen points contain no convex heptagon and the two anchors support no convex hexagon on that side. Then the fifteen points outside the swapped pair contain a six-cap. The same six vertices work for both sixteen-point deletions. The proof checks 9,173 input clauses and 20,477 unit-propagation deductions in the pinned kernel and pulls the witness back to the original real coordinates. [Finite proof](CommonSixCertificate.lean) · [Real-plane theorem](CommonSixObservers.lean) · [Certificate replay](check_common_six_cap.py)

Choose a lowest vertex of the cap as measured from the anchor line. At an old point below that line, call a clockwise cap edge visible when the old point is strictly outside across that edge. An observer seeing exactly one edge completes the cap to a stationary heptagon. Otherwise the old point sees a pair of consecutive edges belonging to one of three wedges near the lowest vertex. Hence a loss requires at least five of the thirteen old points in one wedge. An exact central-swap drawing fails all 588 window choices and has wedge populations 4, 4 and 0. Its five other old points each complete the common cap. The anchored side configurations separately avoid heptagons. [Wedge proof](CommonSixObservers.lean) · [Exact configurations](check_shared_cap_wedges.py)

### Counting crossings without ordering the thirteen old points

Consider a legal move on 33 points with an old heptagon, seventeen replacement-side vertices with one interior adjacent swap, and thirteen vertices strictly across the anchor line. Count the 221 segments joining opposite-side vertices that meet the open anchor segment. **At least 188 crossings force a surviving or replacement heptagon.** A second sufficient condition is that at least fifteen replacement vertices each reach eleven old points, or fourteen such vertices belong to one aligned deletion. These tests allow any angular orders on the thirteen. [Old polygon and its four vertices](ArbitraryOldCoverage.lean) · [Total crossing bound](TotalOldCrossings.lean)

If the move loses every heptagon, the disappearing polygon supplies four old vertices forming a convex hexagon with the anchors. In fact every such old four receives at most **34** crossings. For sixteen aligned replacement vertices each sees at most three of the four, at most thirteen see two or more, and at most two see three. This totals at most 31. The discarded vertex contributes at most three more, and the other nine old points contribute at most 153.

Two disjoint supported old fours lower the sufficient total to **154**, and three lower it to **120**. More generally give the supported fours nonnegative weights such that the weights on each old vertex sum to one. Then **111** crossings suffice. Each four must miss at least 34 of its 68 possible incidences at a losing wall. Summing over the weighted fours gives the bound. These are sufficient conditions; the minimum sufficient total for arbitrary old configurations is open. [Packing and fractional counting](CrossingPacking.lean)

Exact examples realize both 188 crossings with longest common old order ten and 154 crossings with longest common old order four. The 111-crossing example has two old-order inversions and only nine replacement vertices reaching at least five old points. Eight supported old fours, with integer multiplicities summing to thirteen, cover every old label four times. All 588 flanking choices fail. Its 18,287 stationary heptagons each use at least two old points, and the move creates zero new heptagons. [188-crossing replay](check_total_crossings.py) · [Weighted examples](check_weighted_crossings.py)

### Four observers in the split-vertex constructions

Start from the 32-point integer control in the insertion certificate. Replace one of sixteen side vertices by a close pair whose joining line crosses the anchor segment. For each of the twelve interior swap positions, any four of the thirteen reference opposite-side vertices force a stationary seven. The four vertices come from three specified groups of sizes six, three and four, so two share a group. The positive proof transfers the orientations of a small frame to an arbitrary real drawing. It only uses that pair once the frame is chosen. The other eleven opposite-side positions are unrestricted in this pair test. [Splitting a vertex](ChordTwin.lean) · [Real heptagon](FourOppositeWitnesses.lean) · [Concrete family and symmetry](TwinSourceRealization.lean)

At swap positions 7, 8, 9, 11, 12 and 14, the anchored seventeen alone have neither a convex seven nor a supported six and every flanking choice fails. All 715 choices of four reference observers succeed in each case. Each of the 72 triples consisting of one observer from each group can still leave the drawing without a heptagon. The pinned checker verifies the registered geometric absence for a matched three-observer control at each of the six positions and all its failed flank choices. These examples establish sharpness within this family. [Negative controls](TwinSharpGeometry.lean) · [Independent integer replay](check_opposite_twins.py)

For any legal real wall, the seven-label quartet predicate used by the crossing bounds is equivalent to ordinary real convex independence of the corresponding seven-point image. The equivalence applies to both drawings and preserves the labels in the survivor-or-replacement conclusion. [Quartet necessity](QuartetNecessity.lean) · [Geometric equivalence](RealWallGeometry.lean)

### A failed-window wall with zero crossings

No positive crossing count is necessary for the thirteen opposite-side points to force a surviving heptagon. In an exact 33-point drawing the swap starts at position three, all 78 flanking choices fail, and none of the 221 cross-side segments intersects the open anchor edge. Every seven of the thirteen old points, together with the stationary seed, force a convex heptagon. A particular six leave the enlarged seed with maximum convex size six. Every stationary heptagon in the full drawing uses **at least four old points**. In fact all 23,918 heptagons after the legal move use four or five old points. The move destroys 33 and creates zero. [Checked real example](ThinObserverExample.lean) · [Coordinate data](thin_observer_points.json) · [Integer replay](check_thin_observers.py)

Here all observers see the nineteen seed vertices in a common order. Lines through pairs of observers separate the same first five seed vertices from the last fourteen. Two selected observers in a convex set force its seed vertices into one of those blocks, and one observer forces the selected seed vertices to form a cup. Neither block has a four-cup and the full ordered seed has no six-cup. Conversely each block supplies a positive triple; the two triples see the observers in opposite orders. Four observers on a cup join one triple, while four on a cap join the other. Seven observers always supply one of those fours. The replay verifies all 8,192 subsets of the thirteen old labels: a subset supplies a stationary heptagon exactly when it retains a four-cup or a four-cap. [Necessary number of observers](ThinObserverCut.lean) · [Four-observer construction](OpposedTriples.lean)

### Exactly which old subsets suffice in the two-block case

Assume that every observer sees the seed in a common angular order. In that order the prefix sees the old labels in forward order, and the suffix sees them in reverse. Each block contains a positive triple and avoids a four-cup. The whole seed avoids a six-cup in this angular order and contains no heptagon. For every subset of the old labels, the union with the seed contains a convex seven **if and only if** the subset contains a four-cup or four-cap in the old order. The conclusion holds for any finite population satisfying these hypotheses. [Exact characterization](OldChainCriterion.lean)

On the zero-crossing coordinates, the pinned kernel checks the characterization for every subset of the thirteen, including the negative six-observer control. Exactly 6,904 of the 8,192 subsets work in the integer replay. Forty six-element subsets fail, while all 1,716 seven-element subsets work. [Concrete equivalence](ThinObserverExact.lean) · [Six-observer obstruction](ThinObserverSix.lean)

The zero-crossing count alone leaves both outcomes possible. In the earlier interior-swap control, all 540 flank choices also fail and the 32 stationary vertices contain no heptagon. Its move destroys all 180 old heptagons and creates 190 replacements. [Compare both zero-crossing flips](check_thin_observers.py)

### Five in one wedge can fail with all flanks present

Keep both anchors, all seventeen replacement-side vertices and the moving point. In an exact integer drawing five old vertices lie beyond the same pair of adjacent edges of the shared six-cap. The legal flip destroys its only convex heptagon and creates zero. With ten old vertices in the same wedge the flip destroys all 41 and again leaves none. Both controls retain the single interior swap, all 78 failed flanking choices, and zero crossings of the open anchor edge. [Losing five- and ten-observer walls](WedgeTenWall.lean) · [Cap, wedge and legal move](WedgeTenData.lean)

In the full 33-point drawing all thirteen old points belong to that wedge. They split into three specified groups of sizes four, three and six. An old subset supplies a stationary heptagon exactly when it contains at least two members of the first group and one from each of the other two. All 78 eleven-element subsets work and five ten-element subsets fail. The full move loses 75 heptagons, creates zero and preserves 21,168. Each survivor uses four old vertices and three flank vertices. [Quota theorem](WedgeTenWall.lean) · [Exact replay](check_wedge_ten.py)

### Eleven observers suffice for a common cut of the seed rays

Divide the 19 seed vertices into two classes. Within each class the old observers see the seed rays in one order. The first class sees the observers in forward order and the other class sees them in reverse. Eleven old observers force a stationary heptagon, for every allocation of the nineteen vertices between the classes. The losing ten-observer drawing above satisfies these angular hypotheses, so eleven is sharp across this class of drawings. When the two class sizes are at least 17 and 2, five observers suffice. When each class has at least seven vertices, seven observers suffice. [Counting proof](NineteenSeedCut.lean) · [Convex independence in the real plane](RealSeedCut.lean)

If both classes have at least two vertices, one has seven or more. It supplies either a positive triple or an entire heptagon. The other supplies a pair. On eleven observers a four-cup or five-cap joins the appropriate class. A class with at least seventeen supplies a four-cup or a heptagon by the checked seventeen-point alternative. In a 17-and-2 example all thirteen old vertices occupy one wedge and the flip has zero crossings. All 1,287 choices of five give a stationary seven, while 33 selections of four fail. [Exact replay](check_nineteen_seed_cut.py)

### The visible cap arc and a single remaining flank

If an opposite point sees exactly $v$ consecutive edges of the clockwise shared six-cap, the greatest number of cap vertices that can lie in convex position together with it is $7-v$. The far chain between the two tangencies attains this bound. In an exact two-edge wedge, deleting the hidden cap vertex leaves a convex pentagon. Two observers in that wedge give a heptagon with the pentagon precisely when their joining line leaves its two tangent vertices on the same side. Hence failure for five such observers requires all ten pair lines to separate the two tangencies. [Exact cap capacity](WedgeCapArc.lean) · [Two-observer equivalence](WedgeFiveObservers.lean)

A flank can supply the missing comparison. In the five-observer theorem the old points extend the same tangent pentagon. The extreme vertices of four far cap vertices see them in forward order, while a flank sees them in reverse and all five see that flank before the omitted tangent. Either two old vertices join the pentagon, three join the four far vertices, or all five join a tangent and the flank. In a separate three-edge control, the full cap, both anchors and a selected five have maximum convex size six. Adding a single unmarked flank outside the cap produces twelve heptagons. [One-flank theorem](WedgeFiveObservers.lean) · [Exact controls](check_crowded_cap.py)

A neighboring exact two-edge configuration shows why the remaining flank order matters. Two zero-crossing drawings share the same 19 seed points, the same observer order type, and the same angular order of all nineteen rays at every observer. All thirteen old points see exactly cap edges 3 and 4 in both drawings. Moving the common cut of their pair lines by one seed position changes the guaranteed old-subset size from five to six. [Replay both cuts](check_crowded_cap.py)

### An arbitrary eleventh old point in the losing family

In the sign pattern of the ten-observer losing example, place an extra general-position point anywhere in the opposite open half-plane. It belongs to a heptagon that is convex on **both** sides of the legal flip. Its angular order and its membership in the original crowded wedge are unrestricted. The theorem applies to every real realization with the indicated stationary signs and to every compatible crossing position of the moving point along the anchor segment. Three of the seventeen replacement-side labels can also be omitted. The proof uses 26 stationary labels, the moving label and the inserted point. [Stationary orientation hypotheses](WedgeWallPattern.lean) · [Real-wall survivor](WedgeWallLift.lean)

A finite certificate rules out every assignment of signs to the new point relative to the retained secants. Its 1,148 input clauses express the old-side condition, radial determinant identities and ways to join a convex six. The kernel checks the geometric interpretation and all 318 unit-propagation deductions. No input uses the sign of the moving point with both swapped vertices. Intersection with the original anchor line fixes the other required moving-point signs. [Numerical proof](WedgeInsertionCertificate.lean) · [Real insertion theorem](WedgeInsertionGeometry.lean) · [Independent regeneration](check_wedge_insertion.py)

The moving label can be essential even to survival. In an integer control the eleventh old point occupies the same wedge as the first ten, and only three of its segments with the replacement side cross the anchor chord. The thirty stationary points still contain no convex seven. All 82 surviving heptagons use **both** the inserted point and the moving point. The move loses 42 polygons and creates zero. [Exact control](check_wedge_insertion.py)

### Which flanks carry the surviving heptagons

In the 33-point drawing with the losing five- and ten-observer restrictions, every surviving heptagon consists of one of 196 positive triples on sixteen flank labels and one of 108 old quartets meeting the three group quotas. Every such triple joins every such quartet. This characterizes every restriction of the drawing, allowing either side to lose arbitrary labels. Retaining any seven of the sixteen flanks and any eleven of the thirteen old points forces a stationary heptagon. Among the 8,008 six-flank selections, only the shared cap can fail. Retaining that cap, every old point and all the other weak labels loses all 75 heptagons. The restricted moves satisfy the registered legal wall conditions. [Product theorem](WedgeFlankProduct.lean) · [Sharp thresholds](WedgeFlankThreshold.lean) · [Registered geometry](WedgeTenGeometry.lean) · [Exact replay](check_wedge_ten.py)

For any single common angular cut, longest positive chains in its two seed blocks and longest increasing and decreasing chains among the selected old points give an exact decision criterion. It also accounts for a seven confined to either side and a seed six completed by one old point. An independent integer replay compares the criterion with hull enumeration on 1,458,176 restricted drawings. [Capacity theorem](SeedCutCapacity.lean) · [Restriction replay](check_seed_cut_capacity.py)

### When five old points and flanks force a stationary seven

Take any five old points in the same cap wedge. Suppose all five see a positive four-point flank chain in the same order, and each of their ten pair lines separates the chain from both outer cap vertices of the wedge. A three-cup then joins the four flanks, or a five-cap joins the two cap vertices. The five may be supplied in any order. In an integer drawing all thirteen old vertices occupy the same wedge, all 588 window tests fail and the flip has zero crossings. All 1,287 five-subsets work, while 142 four-subsets fail. The 20,096 stationary heptagons realize the three-cup or five-cap criterion on every old subset. [Unordered criterion](UnorderedFiveWedge.lean) · [Exact example](WedgeFlankExample.lean) · [Hull replay](check_five_wedge_flanks.py)

A second sufficient test uses positive seed triples seeing the old points in opposite orders, together with positive four-flank chains for the first and last old quartets. The quartets can have different ray orders. A second zero-crossing example has 55 old-pair lines cutting one gap and 23 cutting another. All 1,287 fives work, 150 fours fail and 3,382 stationary heptagons survive. [Overlapping quartets](FiveObserverFrames.lean) · [Five-point result](FiveWedgeExample.lean) · [Four-point obstruction](FourWedgeAvoidance.lean) · [Exact replay](check_five_wedge_frames.py)

More generally, for two finite point sets across a separating line, a mixed convex heptagon consists exactly of two positive boundary chains of total size seven satisfying four angular comparisons at their endpoints. The criterion includes the separate case of a heptagon contained in one side and permits the anchor points to lie on the separating line. On two drawings the endpoint count recovers every mixed heptagon by its exact old labels, including 17,770 in a drawing with five different angular orders on the seed. [Endpoint theorem](VariableObserverCuts.lean) · [Integer replay](check_variable_observer_cuts.py)

### A smaller losing region for twelve failed-window seeds

For twelve explicit seventeen-point seeds, every general-position observer across the anchor line either extends one of two specified stationary hexagons or strictly sees all three consecutive shared-cap edges numbered 2, 3 and 4. Thus a loss on any of these seeds confines every old point to the intersection of those three exterior half-planes. An integer certificate also gives the same conclusion for any seed passing its signed-volume tests. An independent replay checks 540 half-plane implications and finds a rational witness in each of the 36 strict guard regions. With the reversed exterior order a seed plus one old point can avoid seven with only edges 3 and 4 visible. [Real observer theorem](MandatoryCapEdges.lean) · [Implication and reversal checks](check_mandatory_cap_edges.py)

### Nine fixed observers and two arbitrary opposite-side points

Remove one designated old point from the losing ten-observer drawing. Add two arbitrary general-position points across the anchor line. For every realization with the required stationary orientations and every compatible legal move, a single seven-label set is convex both before and after the move, and it contains at least one of the two new points. The relative order of the two and their angular orders on the seed are free. Restoring only the removed tenth observer still loses all 41 original heptagons. The remaining hypothesis is the orientation pattern on the nineteen-point seed and nine fixed old points. [Real wall theorem](JointWedgeWallLift.lean) · [Stationary requirements](JointWedgeWallPattern.lean) · [Registered Euclidean witness](JointWedgePost.lean)

The kernel derives the result from 2,695 clauses on 841 orientation signs and a 1,062-step resolution proof. Of the 247 convex-cycle clauses, 46 use both new points. The rule interpretation also handles radial identities centered at a new point and applies to any finite number of insertions. The independent replay reconstructs every input literal from integer determinants, verifies each deduction, and can regenerate the stored trace with the pinned solver. [Geometric rules](JointInsertionRules.lean) · [Checked certificate](JointWedgeCertificate.lean) · [Independent replay](check_wedge_two_insertions.py)

### A sharp six-point completion of five observers in one wedge

Retain the seventeen flank points, the anchors and five specified old points in the crowded wedge. In their forward angular order the first four old points form a cup. The fifth lies to the right of all six directed chords of that cup. Each old point sees the nineteen stationary seed labels in the order 1, 0, 4, 2, 3, 5 through 18. The two anchors and seed label 4 see the old points forward, and the other sixteen seed points see them backward. These tests and the seed order type identify the stationary pattern from ray orders and turns. [Ray-order test](WedgeObserverProfile.lean)

For any realization with the required stationary comparisons, **six further general-position points anywhere on the old side force a surviving heptagon**. The same seven labels are convex at both endpoints of every compatible single wall move, and at least one of the six new points belongs to that seven. Thus six of the eight remaining old vertices suffice whenever the 33-point wall contains this pattern. The fixed five alone can lose their only heptagon. Five more points can still lose all 41 with every flank retained and zero anchor crossings. The lower example has exactly the same five-point signature, making six sharp. [Survival and matching obstruction](SixWedgeSurvival.lean) · [Exact replay](check_wedge_six_insertions.py)

The proof excludes every orientation assignment for the six additional points. The 6,324 geometric clauses consist of radial determinant identities, positive cyclic orders and 21 half-plane conditions. Six conditions place the new vertices across the line, and fifteen sort their rays at the first anchor. Any six points on that side can be relabeled in this order. The kernel replays 19,861 deductions and transfers the resulting seven through the wall using stationary orientations. [Geometric certificate](SixWedgeCertificate.lean) · [Angular relabeling](ManyWedgeRayOrder.lean) · [Wall transfer](ManyWedgeWall.lean)

### Two anchor segments for thirteen arbitrary old points

In each of twelve fixed seventeen-point flank layouts, either a single old point completes one of two stationary hexagons, or all thirteen old points see the same positive triple, numbered 2, 14 and 17. The secant of the swapped pair divides them into two groups. On its positive side an observer sees the four vertices 1, 2, 14 and 17 in that order. On its negative side it sees 2, 14, 17 and 0. At least seven observers belong to one group and see its four-point chain. For the triple and the corresponding four, visibility of just cap edge (15,16) suffices. [Anchored triple and thirteen-point theorem](TwinObserverFrames.lean) · [Independent half-plane replay](check_twin_observer_frames.py)

If the two endpoints of that chain see the seven observers in the same order, a positive observer triple joins the four flanks, or the seven observers themselves form a cap. Consequently a configuration avoiding every stationary heptagon must contain two old points on the same side of the swapped secant whose line separates the endpoints of its designated segment. Those endpoints are labels 1 and 17 on the positive side and 2 and 0 on the negative side. Together the two segment tests give a sufficient condition with all thirteen old positions free. [Endpoint proof](SevenFrameSecant.lean) · [Two-segment criterion](TwinFrameSeparator.lean)

An exact zero-crossing wall realizes the 7–6 split with both segments clear. The seed and the thirteen old points each avoid a convex seven by themselves. All 26,629 stationary heptagons are mixed, and each contains at least two old points. [Exact wall replay](check_twin_frame_separator.py)

### What a crossing costs at the two anchors

Let a flank point and an old point lie on opposite sides of the oriented anchor line. Their open segment misses the open anchor chord precisely when the two anchors give their mixed pair the same orientation sign, in general position. This identifies one pair of Boolean signs for every missing crossing. The thirteen old points can be sorted by their rays at the first anchor in any direction of the chord. A heptagon certified after this sorting can be returned to its original labels and followed through a compatible single wall move. [Open-segment equivalence](ZeroCrossingSegments.lean) · [Angular relabeling in the ordinary plane](ZeroCrossingGeometry.lean) · [Wall transfer](ZeroCrossingWall.lean)

At the inverted pair, a crossing from the second twin to an old point forces a crossing from the first twin to that same point. If neither segment crosses, all four mixed signs at the two anchors agree. The result applies with arbitrary crossings elsewhere. An exact replay checks the open-segment intersections in all sixty nonempty sign regions of twelve seed drawings and exhibits both twins crossing, just the first crossing, and neither crossing. [Nested real crossings](ZeroCrossingTwins.lean) · [Rational witnesses](check_zero_crossing_segments.py)

### A 33-point zero-crossing wall with all thirteen old points free

Fix the order type of the two anchors and the seventeen flanks of the losing ten-observer example. Now place **all thirteen** old points anywhere across the anchor line in general position. Suppose every open segment joining an old point to a flank is disjoint from the open anchor chord. At every compatible legal wall move, there is **one set of seven labels in convex position both before and after the move**. At least one of its vertices is an old point. The old points need no prescribed wedge membership, angular order or internal order type. The flank coordinates may vary while their stationary order type is preserved. The theorem also gives a convex seven for the registered Euclidean post-wall configuration under the specified post-wall comparisons. [Real wall and registered statements](ZeroCrossingSurvival.lean) · [Stationary comparison audit](ZeroCrossingStationary.lean)

Each of the 221 missing crossings permits identification of a pair of mixed orientation signs. The old points can be numbered in angular order from the first anchor. The certificate uses 23,779 geometric clauses, comprising 21,010 radial determinant identities and 2,769 exclusions of positive cyclic orders, followed by 75,270 unit-propagation deductions. Candidate assignments were tested for violated geometric conditions and the resulting proof was reduced to these source clauses. The checker enforces the physical sign identifications, verifies the normalized literal rows and every fixed orientation they require, and rules out the simultaneous absence of all the indicated heptagons. Resolving demands at the moving vertex through its two stationary anchors uses 930 distinct unordered stationary triples. [Checked refutation](ZeroCrossingRefutation.lean) · [Geometric sources](ZeroCrossingSources.lean) · [Independent reconstruction and replay](check_zero_crossing_thirteen.py)

An exact 33-point wall satisfies every hypothesis and the corresponding 30-point restriction, with ten old points and every flank retained, loses all 41 heptagons. For this fixed flank pattern, the threshold with arbitrary zero-crossing old positions is therefore between eleven and thirteen inclusive. The following one-crossing and protected-flank results extend this conclusion for the same flank order type. [Realization and lower control](ZeroCrossingExample.lean)

### Counting one crossing in a real configuration

Number the thirteen old points by angular order at the first anchor. For each of their 221 segments to a flank, a Boolean indicator records whether that flank and old point have different orientation signs at the two anchors. In general position with the two sides separated, precisely these segments cross the open anchor chord. Four clauses determine each indicator, and a sequential counter bounds their sum by one. The 884 indicator clauses and 659 counter clauses admit a valuation for every placement with at most one crossing. The numerical proof must contain the geometric clauses and the complete counter in the checked order. [Counting proof](SingleCrossingCounter.lean) · [Geometric interpretation](SingleCrossingInsertion.lean) · [Certificate composition](SingleCrossingGlue.lean)

There is a further restriction on the signs of four affine points. The four triangle determinants, taken with alternating signs, sum to zero. They cannot all have the same strict sign after this alternation. These clauses can be checked alongside the radial determinant identities and convex-seven exclusions, with all fixed demands verified against the integer reference. [Affine identity](AffineCircuitRows.lean)

### Which flank can account for a single crossing

The second swapped flank, label 5, cannot account for the sole crossing. Each of the other sixteen flank labels can. One fixed rational realization of the nineteen stationary seed labels admits sixteen separate old-point placements with exactly the designated crossing. All twenty points avoid a convex seven in every case. The proof checks all triple signs of the seed. The independent replay rebuilds the common realization and checks all 18,496 candidate heptagons containing the new point. [Exact classification](SingleCrossingExamples.lean) · [Integer reconstruction](check_single_crossing_examples.py)

The twelve canonical coordinate layouts have an additional affine restriction. When the two outer flank directions satisfy the indicated determinant inequality, an interior crossing also forces a crossing with an endpoint. The theorem gives a quantitative depth bound for an isolated interior crossing. The common-order-type examples show where the affine condition matters. [Direction criterion](EndpointCrossingCriterion.lean)

The same thirty-one stationary vertices and the same moving vertex extend the sixteen placements to sixteen legal 33-point walls. Only the last old point varies. Both anchored sides avoid heptagons, every four-flank window fails, and no single old point suffices with the seed and mover. Each move destroys exactly sixty heptagons. [Exact wall replay](check_sixteen_one_crossing_walls.py)

### Two hexagons for one or two crossings at fixed coordinates

Keep the published nineteen-point seed and four specified old vertices at their reference coordinates. An additional general-position point across the anchor line completes one of two named stationary hexagons whenever exactly one or two of its segments to the seventeen flanks cross the chord. The two hexagons together use only the four indicated old labels. At three crossings, an explicit placement against the same seed and even ten old vertices leaves all thirty stationary points without a heptagon. [Two-hexagon theorem](TwoCrossingFourObservers.lean) · [Three-crossing limit](ThreeCrossingSharp.lean)

An exact one-crossing 33-point move loses 75 heptagons and preserves 26,160 stationary ones. Every survivor uses at least three old vertices. In another drawing a new observer is essential and all 123 post-move heptagons use it and four other old vertices. A 27-point one-crossing restriction retaining every flank loses its ten heptagons. [Wall counts](check_one_crossing_controls.py) · [Sharp observer control](check_one_crossing_sharp_observers.py)

### The sign profiles of a single crossing

A crossing set of cardinality at most one is either empty or has a unique flank and old endpoint. The old labels can be sorted at the first anchor, or the exceptional old point can be distinguished while the other twelve are sorted. Both operations preserve the original labels of any forced heptagon. If flank r crosses alone, its mixed sign is negative at anchor 0 and positive at anchor 1. All earlier flanks in anchor 0’s order have negative mixed signs there, and all later flanks in anchor 1’s order have positive mixed signs there. For the fixed single inversion this gives seventeen possible marked sign profiles. The first swapped flank admits two profiles and the second cannot cross alone. [Physical incidence and sorting](OneCrossingNormalization.lean) · [Profile theorem](OneCrossingProfiles.lean) · [Ordinary wall transfer](OneCrossingWall.lean)

The earlier zero-crossing certificate already grants one literal exception. It never queries the oriented triple consisting of anchor 1, flank 16 and the angularly last old point. Even if the segment from that old point to flank 16 crosses the chord, the other 220 disjoint segments suffice to force a common heptagon at both wall endpoints. The registered Euclidean statement allows arbitrary input indexing. [Source omission](UnqueriedMixedTriple.lean) · [Surviving heptagon](OneCrossingExtreme.lean)

When every crossing belongs to one old vertex, at most seventeen crossings occur. A checked legal 33-point example attains all seventeen on the same old vertex. A separate checked wall realizes exactly one crossing at flank 2 and has the same nineteen-label order type. [Full seventeen-crossing column](OneOldColumnExample.lean) · [One-crossing wall](OneCrossingExample.lean)

### A 33-point wall with one crossing anywhere

Fix the same order type of the two anchors and seventeen flanks as in the zero-crossing theorem. Place all thirteen old points across the anchor line in general position. If **at most one** of the 221 mixed segments intersects the open anchor chord, some seven labels are in convex position both before and after every compatible single wall move. At least one of these vertices is old. The identity of the crossing flank, the identity of its old endpoint, and the angular rank of that old point are unrestricted. The theorem includes an ordinary-real wall with exactly one crossing and a post-wall statement in the registered Euclidean plane. [Real wall and realized positive case](OneCrossingSurvival.lean) · [Stationary orientation inputs](OneCrossingStationary.lean)

The geometric part of the certificate contains 27,221 radial determinant exclusions, 3,560 cyclic heptagon exclusions and 208 affine four-point sign exclusions. The 1,543 additional clauses permit at most one disagreement between the two anchors. The kernel checks the exact correspondence of all 32,532 input rows and replays 85,253 deductions. A separate integer computation rebuilds the signed inputs and reproduces the proof byte for byte. In the positive example, nine of the listed cyclic orders directly witness heptagons surviving the move. [Physical prefix](OneCrossingPhysicalPrefix.lean) · [Checked contradiction](SingleCrossingRefutation.lean) · [Euclidean existence from the exclusion](SingleCrossingResult.lean) · [Independent replay](check_one_crossing_thirteen.py)

### The seven can be chosen from the 32 stationary points

Take just the two anchors, seventeen flanks with the prescribed order type, and thirteen arbitrary old points across the anchor line, all in general position. If at most one old-to-flank segment meets the open anchor chord, **these 32 points already contain a convex heptagon with an old vertex**. The theorem quantifies over the ordinary 32-point configuration itself. In the corresponding wall, a single choice of the seven works for every height of an external moving point. A stationary configuration avoiding such a seven must therefore have at least two distinct crossing segments. [Real and registered statements](StationaryOneCrossingResult.lean)

The stationary certificate removes the moving label from every determinant and every candidate polygon. Its 17,773 geometric sources and 1,543 crossing constraints yield an independently verified 66,092-deduction refutation. The geometric extraction returns seven labels of an actual violated cyclic rule. Introducing an auxiliary point away from the finitely many secants reuses the orientation numbering, and the support audit removes that point from the conclusion. In the 32-point positive control, labels 4, 7, 8, 21, 22, 25 and 26 in that cyclic order form a convex heptagon. All 35 of its turns are positive. [Supported extraction](SupportedConvexSeven.lean) · [Input audit](StationaryOneCrossingSupport.lean) · [Explicit seven](StationaryOneCrossingExample.lean) · [Independent replay](check_stationary_one_crossing.py)

### One old point may cross every flank

For the same stationary order type of the two anchors and seventeen flanks, suppose all crossings are incident to a single old point. The other twelve have arbitrary positions across the chord and zero crossing incidences. There is a heptagon, containing an old point, that survives the single wall move. The active old point can be anywhere in the angular order and can connect across the open chord to **all seventeen flanks**. A checked 33-point wall attains all seventeen. In particular a losing wall requires crossings at two distinct old points. [Real wall, registered result and sharp positive control](MarkedColumnSurvival.lean)

Sorting all thirteen old rays leaves only thirteen indicators to record which old point is active. Two clauses per mixed pair enforce an indicator when its anchor signs disagree. Seventy-eight pairwise exclusions allow at most one active indicator. The 21,252 physical source rows and 520 indicator clauses yield an empty clause in 85,658 checked deductions. The independent replay rebuilds the full formula and proof, and checks every actual segment in the seventeen-crossing example. [Counter](SingleObserverCounter.lean) · [Complete exclusion](SingleObserverResult.lean) · [Exact replay](check_single_observer_thirteen.py)

### A single protected flank suffices, sharply allowing 169 crossings

Keep the same two-anchor and seventeen-flank order type. Of the two rays that invert between the anchors, take the one appearing first at anchor 0, label 4. Suppose each old point's segment to this one flank misses the open chord. The other sixteen flanks have unrestricted crossing incidences. For every compatible wall there is a single seven-label set, containing an old point, in convex position before and after the move. [Ordinary real-wall theorem](FlankFourSurvival.lean)

The bound on the number of possible crossings in this family is sharp. At each old point the clear segment to flank 4 gives a common mixed sign at the anchors. In one direction only the first two anchor-0 rays can cross. In the other only the thirteen later anchor-1 rays can cross. The total is therefore at most 169. An explicit legal wall attains 169, loses 75 heptagons, creates zero, and has 100,161 stationary heptagons. Every window fails and adding one old point to the full stationary seed still gives no seven. [Capacity](FlankFourCapacity.lean) · [Wall attaining the maximum](FlankFourExampleWall.lean)

The certificate uses 31,564 radial clauses, 3,072 cyclic clauses and 205 affine sign restrictions. The kernel checks all 34,841 source rows and 79,408 deductions. The independent replay begins with 82,220 untrimmed inputs and regenerates the retained matrix and proof byte for byte. [Refutation](FlankFourRefutation.lean) · [Physical post-wall conclusion](FlankFourPost.lean) · [Reconstruction](check_flank_four.py)

### The exact shape a two-crossing obstruction would need

Combine the one-active-observer and protected-flank theorems. Any wall of the prescribed order type that loses every common heptagon containing an old vertex must have a crossing at the first swapped flank (label 4) **and a second crossing ending at a different old vertex**. With at most two crossings, the incidence set must be exactly {(4,z),(r,w)}, with distinct old points z and w and with r different from label 5. A crossing at 5 would also force one at 4 ending at the same old point. In particular, a common heptagon exists at every wall with at most two crossings and any crossing on flank 5. [Incidence proof](TwoCrossingPattern.lean) · [Real-wall consequence](TwoCrossingWall.lean)

All sixteen remaining choices of r can actually occur. An integer replay realizes them by varying a single old point in a common 33-point wall. In each case all 78 flank-window tests fail, the move loses 50 heptagons and creates zero, and both anchored sides avoid sevens. The two crossing observers together with all nineteen seed vertices still have no heptagon. The full drawings have stationary survivors. The stationary two-crossing theorem below settles all sixteen patterns for this order type. [Two-crossing controls](check_two_crossing_pattern.py)

### Counting two crossings in the stationary configuration

There are 221 flank-to-old segments. A segment meets the open anchor chord exactly when its two mixed orientation signs differ. The counter records whether one or two differences have occurred by each position in the list. The proof identifies the set of mismatches with the actual set of crossing segments, including their incidences. Sorting the old points, embedding the 32 stationary vertices in the 33-label table and passing to Euclidean coordinates all preserve the count. [Orientation counter](TwoCrossingCounter.lean) · [Physical crossing set](TwoCrossingInsertion.lean) · [Stationary relabeling](StationaryCrossingCount.lean)

### The four endpoints of two crossings

Suppose the only incidences are from flank 4 to one old point and from a different flank to a second old point. Order the two flanks as they appear at the first anchor. The four endpoints form a convex quadrilateral in which the two crossing segments are its diagonals. The marked old endpoints have the same order at both anchors, and an intermediate flank lies on the anchor side of their secant whenever it follows the first crossed flank at anchor 1 and precedes the second at anchor 0. When both crossings start at flank 4, the side of the line through flanks 4 and 5 controls the comparison. Opposite sides force agreement at the anchors, while two endpoints on the same side admit either order behavior. The exact controls realize both behaviors. [Quadrilateral proof](MatchedCrossingQuadrilateral.lean) · [Two-crossing specialization](TwoCrossingEndpointOrder.lean) · [Integer controls](check_matched_crossing_order.py)

### A stationary heptagon at two crossings

Fix the order type of the two anchors and seventeen flanks. Place thirteen arbitrary old points across their line, with all 32 points in general position. If at most two of the 221 old-to-flank segments meet the open anchor chord, seven stationary vertices are in convex position, and at least one is old. In particular, the two crossings may end at different old points, start at flank 4 and any flank other than 5, or both start at 4. The same seven survive every height of an external moving point. For this order type, avoiding a stationary seven through an old vertex requires at least three crossings. Other flank order types and the unrestricted 33-point bound remain open. [Planar theorem and real-wall conclusion](TwoCrossingStationaryResult.lean)

The 16,501 geometric clauses consist of 13,685 radial orientation constraints, 2,455 cyclic heptagon exclusions and 361 four-point affine constraints. Every one omits the moving point. An additional 1,981 clauses record disagreements between the two anchors and encode the bound of two. The pinned Lean kernel checks the correspondence with the complete signed input and the 67,522 deductions leading to contradiction. The independent replay rebuilds the proof byte for byte and extracts a stationary heptagon in all sixteen realizable residual patterns. [Geometric input](TwoCrossingPhysicalPrefix.lean) · [Clause comparison](TwoCrossingSourceMatch.lean) · [Refutation](TwoCrossingRefutation.lean) · [Exact replay](check_stationary_two_crossings.py)

### Crossing counts on one flank and one old point

When every crossing uses flank 4 or a single marked old point, there are at most 29 crossings. The full flank row contributes thirteen, the old column contributes seventeen, and they share one segment. A real wall with the prescribed seed attains 29. It loses 60 heptagons and retains 92,014 stationary ones. [Bound](FourColumnGate.lean) · [Attaining wall](FourColumnExample.lean)

Beyond the two-crossing theorem, the radial and four-point affine tests admit a stationary sign table with 19 crossings in such a row and column. An exact enumeration verifies that it contains no convex seven. Nine of its labels force incompatible inequalities between products of determinants. The Lean proof excludes a real realization of this particular table. Finding a universal heptagon for the entire row-and-column family remains open. [Nine-label obstruction](RowColumnBracket.lean) · [Independent checks](check_row_column.py)

### Eleven angularly ranked segments can be omitted from the count

Order the thirteen opposite points by angle at anchor 0. For eleven flank-and-rank pairs, the geometric certificate uses at most one of the two anchor comparisons. Copying the other comparison onto the unused variable preserves every geometric clause and erases the mismatch at that pair. Thus a stationary heptagon through an opposite vertex is forced whenever at most two crossings remain **after discarding the eleven specified pairs**. The same 67,522 deductions prove this stronger result. The sorted real-plane statement and its registered Euclidean formulation retain the angular-rank hypothesis. [Exact comparison audit](UnqueriedCrossingPairs.lean) · [Stationary theorem](StationaryCrossingExceptions.lean)

An integer wall realizes five crossings at (2,28), (4,29), (15,30), (15,31) and (16,32), using the 33-label numbering. The last three pairs are among the eleven. All 78 windows fail and neither anchored side contains a heptagon. The wall loses 36 heptagons, and the cycle on labels 4, 7, 8, 23, 24, 25 and 26 survives. [Five-crossing replay](check_stationary_crossing_exceptions.py)

### A third crossing outside the eleven ranked pairs

Number the thirteen opposite points by angle at anchor 0. Each of the eleven previously exempt flank-and-rank pairs contributes zero to the count. At each of the other 210 positions, four clauses identify the counted flag with the disagreement of the two anchor comparisons. Three prefix counts record whether one, two or three counted flags have appeared. Lean proves that the set of counted mismatches is precisely the set of actual crossings outside the eleven exemptions, and that every placement with at most three such crossings satisfies the 2,386 counter clauses. [Counting proof](ThreeCrossingCounter.lean) · [Physical incidence proof](ThreeCrossingInsertion.lean)

### Counting the ranked crossings on the original stationary points

For an arbitrary numbering of the thirteen opposite points, there is a unique angular sort at the first anchor with the nineteen seed labels fixed. Counting crossings outside the eleven prescribed rank pairs therefore gives a unique natural number on the original configuration. Inserting a spare point leaves this count unchanged. The transfer to an actual seven-point subset of the 32 stationary vertices works for every bound on this count. [Uniqueness of the angular count](StationaryAngularCount.lean) · [Transfer to the stationary vertices](StationaryCrossingExceptions.lean)

### How many actual segments can cross when three are counted

With at most three crossings outside the eleven exempt pairs, at most twelve segments meet the open anchor chord. If a crossing starts at flank 4, the maximum falls to ten. Both maxima are attained with exactly three counted crossings, in general position with the same nineteen-vertex seed. [Sharp stationary bounds](RankedCrossingCapacity.lean) · [Attainment on the original 32 points](SharpRankedCrossingCapacity.lean)

For a given old rank, a crossing fixes opposite signs at the two anchors. The negative sign at the first anchor persists as the old rank increases, while the positive sign at the second persists along its flank order. If ten exempt pairs were crossed, these implications would force at least four of six specified nonexempt pairs. A hit at flank 4 excludes the three exemptions at the first old rank. Using all eight remaining exemptions would force another three nonexempt crossings in addition to the hit at 4. [Propagation argument](RankedCrossingCapacity.lean)

The twelve-crossing control loses eight heptagons and retains 6,162 stationary ones. The ten-crossing control has a hit at flank 4, loses seventeen and retains 5,269 stationary ones. All 78 windows fail in each drawing, and neither anchored side contains a heptagon. In both examples the cycle 0, 27, 28, 29, 4, 6, 7 is convex before and after the move. [Integer drawings](crossing_capacity_walls.json) · [Formal examples](CrossingCapacityExamples.lean) · [Exact replay](check_crossing_capacity_walls.py)

### A stationary heptagon with three crossings outside the eleven ranked pairs

Fix the same order type of the two anchors and seventeen flanks, and place thirteen opposite points in general position with them. Rank the opposite points by angle at the first anchor. If at most three crossings fall outside the eleven specified pairs, seven of the 32 stationary points are in convex position and at least one of them is an opposite point. This includes equality at three and arbitrary initial labelings. The same seven remain convex at every height of an external moving point. An avoiding drawing of this order type would require at least four crossings among the other 210 pairs. [Planar, registered and wall theorems](ThreeCrossingStationaryResult.lean)

The geometric proof uses 21,410 radial orientation constraints, 3,422 candidate heptagon exclusions and 557 affine four-point constraints. All 25,389 geometric clauses omit the moving point. The kernel identifies their exact signed concatenation with the 2,386 counting clauses and verifies the 84,161 deductions leading to contradiction. The independent replay regenerates the proof byte for byte. [Geometric interpretation](StationaryInsertionSource.lean) · [Sorted theorem](ThreeCrossingKernelResult.lean) · [Refutation](ThreeCrossingRefutation.lean) · [Independent replay](check_stationary_three_ranked.py)

Two real walls share 31 stationary points and the same mover. Each has seven crossing segments, three counted and four exempt. All 78 window tests fail and neither anchored side contains a heptagon. The independent replay recovers a stationary heptagon from the certificate in each drawing. The two walls also share the explicit convex cycle on labels 28, 1, 15, 16, 20, 26 and 27. [Boundary controls](check_three_crossing_exceptions.py)

### Counting the opposite points that see crossings

Group the 221 open flank-to-opposite segments by their thirteen opposite endpoints. Seventeen crossings at the same endpoint contribute one to this count. The Boolean counter has thirteen marker variables. Two clauses per segment mark its endpoint whenever its anchor signs differ, and one clause per group of $(t+1)$ markers excludes groups that are too large. Lean proves both that every admissible physical assignment extends over the counter and that every satisfying assignment has at most  $t$ active endpoints. The two- and three-endpoint bounds use 728 and 1,157 clauses respectively. [Counter](GroupedObserverCounter.lean) · [Physical endpoints](GroupedObserverInsertion.lean)

Sorting the opposite rays preserves the number of distinct active endpoints. The count also stays fixed when the external point moves. There are at most seventeen times as many crossing segments as active endpoints, with equality precisely when every active endpoint crosses all seventeen flanks. [Sorting, sharp counting and wall transfer](GroupedObserverWall.lean)

### A nonrealizable eleven-point restriction in the stationary search

An abstract stationary table with sixteen crossing pairs on two old endpoints avoids every convex seven and passes 384 nine-label determinant-product tests used in the search. Eleven of its labels nevertheless give an impossible system. Thirty strict comparisons between products of triangle determinants have the same sixty absolute factors on either side after multiplication. A real drawing would make the product strictly smaller than itself. The balanced-product theorem applies to every finite collection of such comparisons. [General product argument](BalancedBracketRows.lean) · [Eleven-label obstruction](ElevenBracketObstruction.lean)

The exact replay verifies the sign table, the earlier tests and the contradiction. After deleting each of the eleven labels, explicit integer potentials satisfy every remaining product inequality of this form. The eleven-label obstruction is deletion-minimal for this test. [Data and replay](check_eleven_bracket.py)

### Saturation of the ten-observer avoiding order type

Keep the nineteen seed labels and ten opposite points of the known avoiding drawing, with their full 29-point order type. Any additional point in general position across the anchor line either makes a stationary seven or crosses each of flanks 2, 3 and 4. In the avoiding case the crossed flanks form an initial segment beginning with those three. The exact minimum is three. An ordinary realization with precisely those three crossings still avoids every heptagon. The smaller certificates verify 39 and 312 deductions for the two end comparisons. [Insertion proof](TenObserverInsertion.lean) · [Sharp minimum](TenObserverCrossingMinimum.lean) · [Independent replay](check_ten_observer_saturation.py)

This settles the extension of the specified 29-point order type by a noncrossing eleventh observer. The threshold for eleven or twelve freely placed clean observers with arbitrary mutual order type remains open.

### Why the prior certificates fix the full seed

The nineteen stationary vertices have 969 unordered triples. The two-crossing certificate asks directly for 871 of their signs, and the three-crossing certificate asks for 936. For each certificate, four-point affine identities and five-point determinant identities force all remaining signs. Lean proves that its fixed geometric premises are equivalent to matching the entire signed order type of the seed. Extending these results to a different order type therefore requires a different geometric input. [Closure of signed demands](SeedTurnClosure.lean) · [Two-crossing equivalence](TwoCrossingSeedRigidity.lean) · [Three-crossing equivalence](ThreeCrossingSeedRigidity.lean)

### Two and three active opposite points can see every flank

Two exact 33-point walls attain all 34 and all 51 crossings allowed with two and three active opposite points. In both walls every flanking window fails, neither anchored side contains a seven, and adding any one old point to the seed still leaves it without a seven. The two walls share 31 stationary points and the mover. The 51-crossing wall loses 41 heptagons, creates none, and retains 1,349 stationary ones. Every stationary survivor uses at least two of the three active old points. [Physical crossing sets](FullObserverColumns.lean) · [Registered walls](FullObserverColumnWalls.lean) · [Exact replay](check_full_observer_columns.py)

### Compact certificate replay

Large refutations use consecutive deduction identifiers. The packed format omits those identifiers and stores signed changes in the antecedent indices as variable-length integers. Each part declares its place in the chain. The reader checks the source projections, every unit-propagation deduction and the closing empty clause in Lean. A test round-trips a previously published proof through four parts and checks that malformed traces are rejected. [Lean reader](PackedRup.lean) · [Independent packer and replay](check_packed_rup.py)

### A stationary seven on 31 points after removing an entire flank

Delete flank 8 and keep the induced order type of the two anchors and sixteen other flanks. Place thirteen points across the anchor line, with all 31 in general position. If at most two segments cross outside the eleven specified opposite-rank pairs, these 31 points contain a convex seven with an opposite vertex. The proof chooses one witness entirely on the retained labels. Both the deleted flank and an external moving point may be placed arbitrarily afterward. In the original numbering the count can discard all thirteen incidences of flank 8 together with the eleven previous exemptions. [31-point and Euclidean theorems](DeletedRankedResult.lean) · [Two-label support proof](DeletedFlankSupport.lean)

Every geometric source omits both spare labels. The source has 18,563 geometric clauses, followed by 1,948 crossing clauses, and 67,510 verified deductions. The existence of a generic spare flank and mover lets the certificate apply to the original 31 points with no completion hypothesis. [Geometric extension](ExteriorSecantExtension.lean) · [Independent replay](check_deleted_flank_eight.py)

A 31-point integer drawing has ten actual crossings and two counted ones. Its 4,857 stationary heptagons each use at least two opposite vertices. One restoration gives a different single-swap order type with all 78 windows failing. Another places flank 8 on the flank side and creates thirteen more crossings for a total of 23. The latter drawing reverses the angular order of flank 8 with every other flank. The same seven remain convex. [Exact compact example](DeletedFlankExample.lean) · [Unrestricted add-back](DeletedFlankAddBack.lean)

### One stationary proof for eight different seed order types

On the nineteen seed vertices, keep the orientations of every triangle except (2,7,8), (4,6,12) and (8,9,18). For thirteen arbitrary opposite points in general position, at most three crossings outside the eleven ranked exceptions force a stationary convex heptagon containing an opposite point. All eight choices of the three signs are realized. The eight order types remain distinct under relabeling and reflection. [Planar theorem](SeedFamilyStationaryResult.lean) · [Classification](SeedFamilyClassification.lean)

The certificate directly queries 931 of the 969 seed triangles. Thirty-five further signs are forced by determinant identities. Its fixed premises are equivalent to the resulting 966 signs, and each of the remaining three may vary independently. In an explicit rectangular family one horizontal displacement changes the first of three signs, another horizontal displacement changes the second, and a vertical displacement changes the third. Thus the proof covers entire order types, including all the ordinary regions in this family. [Exact source closure](SeedFamilyExact.lean) · [Realizations and inequivalence](SeedFamilyCube.lean) · [Wall positions](SeedFamilyWalls.lean)

The same thirteen integer opposite points work at all eight corners. Each example has three nonexempt crossings on three distinct opposite points. Neither side contains a heptagon on its own, and a single mixed seven is convex in all eight examples. Lean verifies the 23,240 geometric clauses and 80,497 deductions, and the independent replay reconstructs the full proof. [Mixed control](SeedFamilyMixedExample.lean) · [Pure-side exclusions](SeedFamilyPureExclusion.lean) · [Exact replay](check_seed_family_ranked.py)

### Adding a real nine-point determinant obstruction to the sign search

For nine named points, at least one of the nine specified determinant-product sign equalities fails. One marker per equality encodes that alternative. Lean verifies the projected clauses and extends a real orientation assignment across any number of these blocks, preserving the previous clauses. The first abstract stationary table found under a two-endpoint bound is excluded by a 34-literal clause and a 69-row instance. A later table passes 384 such tests and is eliminated by the eleven-label balanced comparison proof. [Parity encoding](NineParityGadget.lean) · [Physical interpretation](NineParityPhysical.lean) · [Concrete cut](NineParityExample.lean) · [Replay](check_nine_parity.py)

### Where one opposite point can go for the reference coordinates

For the literal nineteen reference points, the 169 nonhorizontal secants have one fixed order across the opposite half-plane. The remaining flank secant, through 12 and 13, is parallel to the anchor chord and has a fixed sign there. Every one of the 170 open regions occurs. Exact enumeration finds 57 in which adding one point leaves the seed without a convex seven. The Lean proof also gives a three-sign exclusion when two opposite points lie on specified sides of two ordered secants. [Secant order and two-point restriction](SeedSecantWedges.lean) · [Coordinate-specific replay](check_seed_secant_wedges.py)

These restrictions use the coordinates of the reference seed. A stationary sign table with no convex seven passes the applicable 285,402 two-observer clauses. The geometric realizability of that table remains a separate question.

### Thirteen triangle signs can certify a convex heptagon

For seven real points in general position, a single conjunction of thirteen prescribed positive triangle signs forces all 35 turns of the intended convex cyclic order. The five tests on the first directed edge and four successive ray comparisons establish its angular order. Four consecutive inner turns then propagate to all the remaining triangles. For a prescribed convex order of $n$ points, the same argument uses $(3n-8)$ signs for $n\ge3$. [Heptagon proof](HeptagonFan.lean) · [General fan](PolygonFan.lean)

Thirteen is minimal for this kind of test. For every choice of at most twelve increasing triples, the kernel proves there is an ordinary real nonconvex seven-point drawing that passes them. Diagonal exchanges give 259 distinct valid thirteen-test sets. Lean checks all 259, and an independent integer enumeration exhausts the thirteen-test supports using the supplied drawings. The number 259 also occurs in the established enumeration of maximal weakly separated collections for Gr(3,7). [Minimality](HeptagonFanMinimum.lean) · [Checked catalogue](HeptagonFanCatalogue.lean) · [Exact replay](check_heptagon_fan.py) · [Early’s enumeration](https://files-www.mis.mpg.de/mpi-typo3/events-files/slides_719.pdf#page=38)

### A six-point obstruction and a wall where the mover is essential

Any nonempty subset of a decomposable point set is decomposable. For the signed split-tree condition, Lean verifies inheritance even when the host may choose its leaf order. With the two anchors and both swapped flanks retained, the other fifteen labels of the reference seed fall into four blocks of sizes two, three, four and six. A selection lies in a split host exactly when every additional label lies in one block. At most ten of the nineteen can then be retained, and ten are attained. The forbidden six labels 0, 1, 2, 4, 5 and 6 persist in all eight seed order types above and after deleting flank 8. The only single-triangle sign change that can repair the full seed to a split type is (0,4,5), and an actual displacement realizes it. [Split inheritance](SplitInheritance.lean) · [Exact retained blocks](SeedSplitMinor.lean) · [Repair](SeedSplitRepair.lean) · [Connection to the heptagon families](RetainedSplitMinor.lean) · [Baek and Balko on decomposable sets](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/html/LIPIcs.SoCG.2025.13/LIPIcs.SoCG.2025.13.html)

For another nineteen-vertex seed, an actual 33-point wall with an interior swap at position thirteen fails all 198 window tests. Its 32 stationary points have no convex seven. Thus every heptagon on either side of the move uses the moving point. The wall loses 60, gains 194 and preserves 330. The proof identifies a supporting hexagon and a particular newly gained seven. [Gained witness](DistinctSeedExchange.lean) · [Necessity of the mover](DistinctSeedStationary.lean) · [Coordinate census and replay](check_extremal_seed.py)

The coordinate census examines fifty named 32-point avoiding controls, which may repeat an order type. It checks both handednesses and all ordered anchor pairs. Fourteen of the 4,694 oriented 17/13 frames have exactly one adjacent swap. None matches the full reference seed.

### Which seed changes can still require the thirteen opposite points

Free fourteen specified flank-only triangle signs and keep the other stationary signs fixed. Switching any one of (2,3,5), (13,14,15), (14,15,16), (15,16,17) or (16,17,18) already gives a convex seven on the seed itself. A named seven and thirteen orientation comparisons certify each case with all thirteen other mutable signs unrestricted. In particular the previous three mixed signs and these five repair signs can all vary under the ranked three-crossing theorem. [Five pure repairs and the eight-sign result](SeedGuardRepair.lean) · [Reading an actual drawing](SeedGuardReadback.lean)

Nine explicit determinant incompatibilities restrict the 16,384 binary words. In the order of the fourteen labels in the formal statement, the allowed combinations are independent sets of a graph consisting of paths on four, three and five vertices plus two isolated vertices. This leaves 2,080 words passing those tests. In any drawing avoiding a seed heptagon the five repair bits vanish. The remaining graph consists of two three-vertex paths and three isolated vertices, giving at most 200 labeled seed signatures. Eight of those appeared in the first mutation cube. The difference of 192 records the coverage of that earlier theorem. [Geometric incompatibilities](SeedGuardCompatibility.lean) · [Exact counts](SeedGuardCandidates.lean) · [Reduction from real points](SeedGuardReduction.lean)

### Retaining variable stationary turns inside the geometric clauses

Nine stationary triangle orientations can occupy unused positions of the 4,316-variable sign table. The positions previously indexed triangles containing the spare label 19. No physical source uses that label, and all 221 anchor comparisons keep their original indices. The other known seed orientations and the opposite-point angular order still simplify their respective literals. Lean proves that an actual drawing supplies a compatible valuation, including both signs at each freely varying triangle. A cyclic source must contain a genuine opposite point as well as omit the spare label. [Physical sign table](GuardedSeedProjection.lean) · [Source interpretation](GuardedStationaryPrefix.lean) · [Geometric implication](GuardedSeedPhysical.lean)

### All 200 heptagon-free seed profiles have real representatives

Within the fourteen-sign family, exactly 200 labeled profiles occur without a heptagon on the nineteen seed vertices. Each has integer coordinates and any real drawing with that profile avoids a seed-only seven. A common collection of 1,522 nonconvex quartets rules out all seven-subsets in all 200 profiles. Canonicalizing the complete orientation word from each possible hull root and both handednesses distinguishes all 200 representatives up to relabeling and reflection. [Realizations](GuardedSeedCoordinates.lean) · [Geometric characterization](GuardedSeedAvoidance.lean) · [Independent census](check_guarded_sign_census.py)

The same thirteen opposite points can be appended to every representative. Each 32-point configuration is ordinary, has exactly three nonexempt crossings and contains the same mixed seven on labels 3, 6, 7, 23, 29, 31 and 19 in compact numbering. The given realizations illustrate the boundary. For universal forcing, the positions of the thirteen opposite points must be allowed to vary. [Exact 32-point controls](GuardedSeedExtensions.lean) · [Full integer and isomorphism replay](check_guarded_seed_realizations.py)

### Forty-eight seed profiles remain when the mover may complete a hexagon

Consider any legal upward crossing of the anchor chord in the fourteen-sign family. If the post endpoint has no convex heptagon, its seed word belongs to a set of just 48 profiles. Conversely, outside that set the post endpoint always has a heptagon. These statements impose no limit on the number or location of opposite-side points. [Unrestricted post-wall implication](ChordWallFrontier.lean)

Among the 200 heptagon-free seed profiles, 152 support a convex hexagon on the anchor chord. Changing (6,7,8), (9,10,11) or (10,11,12) supplies a specified six-vertex cycle. Across the legal wall the mover turns this cycle into a new convex heptagon. The same seven were nonconvex before the crossing. The other 48 profiles have neither a seed heptagon nor a supporting hexagon, and each of those profiles is realized. Four candidate states on two bits reduce to three compatible states; four independent bits supply another sixteen choices, giving 48. [Three supported hexagons](ChordRepairHexagons.lean) · [Actual gain across the wall](ChordRepairWall.lean) · [Exact classification](GuardedChordClassification.lean)

The integer replay examines all 476,000 choices of four flanks in the 200 real seed drawings. It counts 48 drawings with no supporting hexagon, 32 with four, 72 with seven and 48 with eleven. Three explicit wall moves activate the three different repairs with ten counted crossings on ten distinct opposite points in each case. [Census](check_guarded_chord_hexagons.py) · [High-crossing controls](check_supporting_chord_moves.py)

### Four windows for stationary heptagons with two opposite points

For each of the 48 remaining seed profiles, fix any two opposite points in general position. A convex seven containing both anchors, exactly these two points and three flanks exists if and only if one of four flank triples works. In increasing flank order these are (2,3,4), (4,6,7), (8,9,10) and (12,13,14). Every other usable anchored pentagon has weaker reach at the two ends of the chord than one of these four. Between 218 and 224 of the 680 flank triples are usable in each of the checked integer seeds. [Four extremal chains](ResidualPentagonFrontier.lean) · [All unordered convex witnesses](ResidualPentagonPairs.lean) · [Integer census](check_residual_pentagon_frontier.py)

Write the pentagon in positive order as A,B,U,V,W. For opposite points X,Y the extended order A,X,Y,B,U,V,W is convex with positive turns precisely when the four determinants AXY, XYB, AXW and YBU are positive. Exchanging X and Y covers the other order. A quartet area identity recovers the cyclic order from neighboring rays whenever the original seven points are convex and in general position. [Four-turn extension](OppositePentagonPair.lean) · [Order from convexity](ConvexRayNeighbors.lean)

### Opposite-point rectangles and their limits

Choose coordinates that send the anchors to A=(0,0) and B=(1,0). For an opposite point P let s(P)=−Pₓ/Pᵧ and t(P)=(1−Pₓ)/Pᵧ. The frontier pentagon A,B,U,V,W defines the rectangle s>s(W), t<t(U). Two points in this rectangle complete the pentagon exactly when they increase together in the two coordinates, in either pair order. Otherwise one lies inside the triangle formed by A, B and the other point. For arbitrary anchors and any number of opposite points, avoiding all stationary sevens of this form is equivalent to having an antichain in each of the four rectangles. [Rectangle and triangle equivalences](PentagonRectangle.lean) · [Arbitrary chords and populations](ResidualPentagonRectangles.lean)

Each of the four tests can succeed alone. For every test one explicit placement of thirteen points makes exactly one pair work in every one of the 48 integer seeds. A second placement makes all 78 pairs work in all four windows; every one of its 221 cross-side segments meets the chord. A placement with nested anchor triangles reaches fourteen flanks from each of its thirteen points and evades every window. Its ordinary wall at the reference profile has 27,596 stationary sevens and no post-move seven containing both anchors. A separate wall with zero crossings loses 147 heptagons and gains none while also evading all four tests. [Exact comparison with convex hulls](check_residual_pentagons.py) · [Nested placement](nested_pentagon_wall.json)

### Lost hexagons and the two anchors

Suppose a convex set contains the two anchors and a collection of points on the old side. Distinct old vertices of this convex set increase in the same order in the two intercept coordinates. Two of them in one of the four rectangles therefore produce a stationary heptagon. Equivalently, the segments from each of the two old points to both of the rectangle's endpoint flanks cross the open anchor chord. In a configuration avoiding this heptagon each named rectangle contains at most one vertex of the old convex core. [Convex-core capacity](PentagonCoreCapacity.lean) · [Geometric crossing test](PentagonCrossingWindows.lean)

Lean checks an ordinary legal 33-point move with 182 crossings at the reference residual seed. All fourteen nonseed points at the post endpoint, including the mover, lie in strictly nested triangles on the anchor chord. A convex seven containing both anchors would use at most one of those fourteen points, hence would contain an anchored six in the seed. This seed has none. The stationary cycle (2,3,5,1,20,21,22) supplies a heptagon at both endpoints. The numerical control also verifies that this particular move loses none. [Set-level obstruction](NestedAnchorObstruction.lean) · [Exact 33-point wall](NestedPentagonWall.lean)

### A 32-incidence budget for a disappearing heptagon

Consider a legal wall with seventeen flanks and thirteen opposite points. Starting with the near angular order, the far order swaps the third and fourth flanks. The four flank triples (2,3,4), (4,6,7), (8,9,10) and (12,13,14), using stationary labels 2 through 18, form positive pentagons with the anchors. These conditions hold across the full fourteen-sign family and can be checked directly on other seeds. If a preexisting heptagon is lost with no survivor or replacement, its four nonmoving, nonanchor vertices form an old convex hexagon with the anchors. Every such supported four receives at most **32 crossings** from the seventeen flanks. The nine other old points account for at most 153. Thus **186 crossings** suffice for a survivor or a replacement. The previous 188-crossing test still applies to its broader single-swap hypotheses. [Actual 33-point wall](WindowWallThreshold.lean) · [Lost core and exact seven labels](LostCorePentagons.lean)

Every old point's crossing set is the intersection of a near prefix and a far suffix. There are 153 distinct sets at the level of these rank constraints. Two members of the same supported four cannot both cross the endpoint flanks of the same pentagon in an avoiding wall. The corresponding finite calculation shows that a total of 33 hits without a full row forces stationary flanks 14 through 18 all to reach the same old triple. The geometry rules this out. Ordered abstract masks attain 32; sharpness for an actual losing wall remains open. [Real crossing masks](CrossingWindowMasks.lean) · [Kernel-checked finite bound](WindowIncidenceBound.lean) · [Independent enumeration](check_window_incidence_bound.py)

Two disjoint supported old fours give a sufficient total of **150** crossings, and three give **114**. A fractional perfect cover of all thirteen old points by supported fours gives **105**. Double counting gives the general inequality 4C ≤ 13q when every supported four has cap q and C counts all crossings in an avoiding wall. [Weighted and disjoint covers](CrossingPacking.lean) · [Geometric specializations](WindowWallThreshold.lean)

### Covering opposite points with the four pentagons

For a specified disappearing heptagon, its four old vertices have disjoint sets of successful pentagon windows if there is no stationary repair of the prescribed kind. Thus k of the windows together can contain at most 9+k of the thirteen old points in such a configuration. Eleven in one, twelve in two, or thirteen in three force an explicit stationary seven. The four common labels with the disappearing heptagon are the two anchors and the two selected old points. [Lost-core overlap and coverage](LostCoreFronts.lean)

Four exact 33-point controls attain the sufficient crossing totals 186, 150, 114 and 105. The first has a unique supported old four, loses one heptagon, gains none and preserves 28,469 stationary heptagons. The next two admit respectively two and three disjoint supported fours. The final control admits a fractional perfect cover. Every control has a heptagon-free anchored seed side and a heptagon-free anchored old side. Each also meets an earlier local forcing condition. These examples witness the stated totals; the minimum sufficient totals in the plane remain open. [Reconstruction and hull replay](check_window_crossing_threshold.py) · [Boundary-count drawings](window_crossing_threshold.json)

### Two-point extensions in every polygon size

Take a convex polygon with an edge AB and r ≥ 1 other vertices, in positive order from B back to A. To insert two opposite points X,Y between A and B, only the first and last of those r vertices enter the four orientation tests: AXY, XYB, AX(last) and YB(first). The proof applies to any r, including a triangular starting polygon. In normalized chord coordinates this is the same open rectangle as in the pentagon case. Naming the opposite pair in increasing angular order at A gives an equivalence with ordinary convex independence in general position. [Size-independent four-turn criterion](TwoPointPolygon.lean)

Suppose the r vertices come from m flanks sorted at A. For any finite family of such positive anchored chains, larger rectangles preserve both opposite points of a successful test. It therefore suffices to keep the distinct maximal rectangles. At most **max(0,m−r+1)** remain, since a fixed last-ray threshold gives at most one maximal rectangle and the first r−1 flank ranks cannot end a chain. A passing rectangle comes from an actual convex polygon on r+4 points. This bounds the number of tests for an opposite pair after the candidate chains have been identified. [Maximal rectangles](PolygonWindowFrontier.lean) · [Bound and real convex witnesses](PolygonExtensionSearch.lean)

The integer replay compares the rectangle tests to convex hulls in 32,629 extensions of different sizes. Nine flanks on a concave parabola attain all the maximal-rectangle counts from nine down to one. Nine flanks of the critical drawing give eight, seven, two and then zero rectangles as the required chain grows. [Exact replay](check_polygon_extension_frontier.py)

### Independent checking of large geometric sources

A balanced geometric clause list can be checked in four separate Lean modules. The join verifies that their formulas and rule lists give exactly the original input. The packed refutations also share an independent integer replay: it checks every unit-propagation hint and can compare each retained deduction with a fresh run of the pinned solver. The published 318-step control exercises this reader across four parts, including a mathematically incorrect but structurally well-formed hint. [Kernel block assembly](OrdinarySourceQuarters.lean) · [Independent replay and regeneration](packed_rup_replay.py) · [Positive and damaged controls](check_packed_rup.py)

### One heptagon theorem across the fourteen-sign family

Keep the orientations of the nineteen-point seed outside the fourteen listed triangles. Place thirteen arbitrary opposite points in general position with it and sort their rays at anchor 0. Whenever at most three crossings occur among the 210 nonexempt pairs, seven stationary points are convex. This conclusion holds for arbitrary original labels and at every height of an external mover. If a trigger sign changes, the seed supplies a seven itself. Otherwise the conclusion supplies a seven containing an opposite point. [Registered planar and wall theorems](SeedGuardFourteenResult.lean) · [Two geometric alternatives](SeedGuardFourteenTransfer.lean)

In the second case nine seed comparisons can vary. Each has an ordinary SAT column interpreted as its actual orientation. The certificate can still use conditional rows involving those triangles. The kernel checks the complete sign interpretation and 70,011 geometric clauses, followed by 2,386 counting clauses and a 252,961-deduction refutation. This one proof covers every heptagon-free seed profile in the fourteen-sign family, including all 200 inequivalent integer realizations. [Guarded geometric source](GuardedSeedSourceAudit.lean) · [Sorted mixed-witness theorem](GuardedSeedResult.lean) · [Kernel refutation](GuardedSeedRefutation.lean)

An independent verifier reconstructs every signed row, checks the packed proof and regenerates it from the pinned solver. All 200 boundary controls have exactly three counted crossings and realize a mixed convex seven taken directly from the certificate. The unrestricted 33-point bound requires further seed families, crossing patterns and the cases where the mover is essential. [Independent replay](check_guarded_seed_ranked.py)

### A common heptagon with up to three active opposite points

Keep the nineteen-vertex seed and move the external point across the anchor chord in a compatible single wall move. If every crossing ends at one of at most three of the thirteen opposite points, the same set of seven labels is convex before and after. It contains an opposite vertex. Each active point can cross all seventeen flanks, and its angular rank is unrestricted. The seven selected by the theorem may include the mover. A wall without this common heptagon requires at least four distinct active opposite points. [Real-wall theorem, contrapositive and 51-crossing control](ThreeObserverSurvival.lean) · [Registered post-wall theorem](GroupedObserverSurvival.lean)

The solver source contains 76,397 radial clauses, 11,900 cyclic heptagon exclusions and 1,742 four-point affine clauses. The 1,157 endpoint-count clauses are checked against the actual set of old endpoints. Lean proves every geometric source in four independent blocks, compares the entire signed formula, and replays 346,644 deductions. The independent replay reconstructs the geometry and regenerates the same canonical proof trace. [Source and conclusion](GroupedObserverResult.lean) · [Kernel replay](GroupedObserverRefutation.lean) · [Independent replay](check_grouped_observers.py)

Both the 34-crossing two-endpoint wall and the 51-crossing three-endpoint wall realize the bound of seventeen crossings per active point. An open-cell construction also permits finite populations of prescribed sizes in two open regions while preserving old incidences and general position after a sufficiently small legal move. [Cell construction](OpenObserverCells.lean) · [Integer controls](check_full_observer_columns.py)

### Fresh imports of large certificates

The research checker compares every declaration's axiom report with a fresh import. It first tries all modules together. If the native loader cannot map a multi-gigabyte proof object in that process, it reads its dependent results in a separate fresh process and requires the same reports for every declaration. Individual module failures and differing reports fail the check. [Pinned research checker](check_lean.py)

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

The integer audit enumerates every unordered hexagon pair sharing a pentagon in each 33-point control. A convex heptagon contributes exactly 21 such pairs, one for each choice of two omitted vertices.

| Configuration | No successful erasure | One successful erasure | Five successful erasures |
|---|---:|---:|---:|
| Unique unmarked heptagon | 406,224 | 404,073 | 21 |
| One-point replacement | 366,207 | 309,966 | 3,780 |
| Four-extender alternative | 133,852 | 171,957 | 2,100 |

## A Pentagon Has at Most Two Hull Extenders

In a heptagon-free set in general position with a nontriangular hull, fix a convex pentagon $P$. **At most two ambient hull vertices outside $P$ can individually extend it to a convex hexagon. If there are two, they are adjacent on the ambient hull.** More generally, this holds for any nonempty old polygon $P$ when the set avoids a convex polygon of size $|P|+2$. [Hull-extension bound](HullIncidence.lean) · [Supporting triangles](HullSupportCap.lean)

To see what forces the bound, take two nonadjacent hull vertices $a,c$ that individually extend $P$. The chord $ac$ has ambient points on both sides. If $P$ straddles the chord, $P$ itself extends by both vertices. If $P$ lies on one side, delete an old vertex nearest the line $ac$. The remaining vertices are convex with $a,c$, and adding **any** ambient point across the line restores the lost vertex count. When $|P|\ge3$ and the full union fails, the nearest vertex is unique. The resulting polygon contains $a,c$ and keeps all but at most one vertex of $P$. [Chord theorem](HullExtensions.lean) · [Nearest-vertex proof](OneSideRepair.lean) · [Across-edge proof](AcrossEdge.lean)

For the prescribed consecutive corners $a,b,c$ in the registered 33-point case, $b$ and the required outside witness lie on opposite sides of $ac$. A single pentagon extended separately by $a$ and $c$ therefore yields a heptagon through both. The unique-heptagon control satisfies the registered hypotheses and has **no such pentagon**, even allowing $b$ in it. Lean proves this obstruction as well. [Outer-corner theorem](HullExtensions.lean) · [Disjoint marked families](HullIncidence.lean)

The exact integer audit examines all hull vertices. The one-point replacement control has 24 pentagon and nonadjacent hull-vertex pair choices. In 15 the whole seven-point union works. In nine the nearest-vertex repair is necessary, and every available vertex across the chord works. In the unique-heptagon control, deleting any of the seven vertices of that heptagon gives 32 points avoiding a heptagon. Each of the seven resulting configurations has exactly **16,008 pentagons** extended by two hull vertices. This attains the bound at the conjectured avoiding size. Two smaller drawings in the audit isolate the cases where the seventh vertex must be the middle corner and where it must be the outside witness. [Exact integer audit](check_repair_intersections.py) · [Coordinates](controls.json)

## Five Inner Points Behind a Repair Edge

Start with a convex hexagon. Choose an edge $ac$ and call the other four vertices $Y$. Look for five points that lie strictly inside **all four** triangles $acy$, one for each $y$ in $Y$. Assume that neither of any two of the five lies inside the triangle formed by $a,c$ and the other. These pair comparisons alone force a convex heptagon. The edge only needs to support the starting hexagon.

There are two outcomes. If every inner triple forms a convex quadruple with $a$, the five points together with $a,c$ are convex. If a triple fails that test, it forms a convex heptagon with the **four** vertices of $Y$. Lines through any two of the five separate $a$ from every vertex of $Y$, which reverses the quadruple test at all four outer vertices. A failing triple suffices for the second outcome even if there are only three inner points. [Two polygon outcomes](NestedHexagon.lean) · [Line-side identities](NestedLines.lean)

For the first outcome there is a short ordered test. Order the five inner points so that their rays turn positively at both $a$ and $c$. The three consecutive inner turns then decide whether all seven vertices are convex. Eight adjacent ray comparisons suffice to establish the order. [Fixed-edge chain test](EdgeChainChart.lean)

The triangle condition also has a deletion interpretation. For a fresh point inside the convex hull of the starting hexagon, membership in all four triangles is equivalent to being able to replace **either** $a$ **or** $c$ by that point. More generally, five candidates that pass the pair comparisons and survive both endpoint replacements suffice as long as each lies on the polygon side of the oriented edge. [Replacement equivalence](PocketRepairs.lean) · [Seven from endpoint replacements](DoubleReplacements.lean)

The exact audit starts from every hexagon containing exactly one endpoint of either prescribed edge. A choice consists of such a hexagon and one of its six oriented boundary edges. For each choice, the audit enumerates the triples and quintuples that pass the two tests.

| 33-point control | Successful choices / eligible choices | Heptagons from the endpoints | Heptagons from the opposite four | Total heptagons in the drawing |
|---|---:|---:|---:|---:|
| Unique unmarked heptagon | 1,050 / 164,220 | 1 | 0 | 1 |
| One-point replacement | 0 / 142,800 | 0 | 0 | 180 |
| Four-extender alternative | 120 / 48,150 | 0 | 36 | 100 |

In the replacement control, enlarging the search to all 45,479 convex hexagons still gives zero successes across 272,874 choices. Changing hexagons by single-vertex replacements cannot reach a successful choice there. In the third control the test succeeds through the four opposite vertices. None of its 100 heptagons contains an edge of the ambient hull. [Integer audit](check_nested_edge.py)

## Six Hexagons and a Common Triple

Choose three points $u,v,w$ and two sets of four other points $A,B$. Suppose each quartet, together with each of the three pairs $uv,uw,vw$, is a convex hexagon. Choose one observer from each quartet. If an **odd** number of the lines $uv,uw,vw$ separate the observers, exactly one of $A\cup\{u,v,w\}$ and $B\cup\{u,v,w\}$ is a convex heptagon. The decision that a heptagon exists uses six convex hexagons and three line-side comparisons. The turn of $u,v,w$ cancels from the product of the two observers’ tests. [Six-hexagon theorem](SixHexagons.lean)

The audit starts with the lists of convex hexagons. It searches for an unmarked triple and two eligible quartets with opposite line parities. The first quartet contains exactly one endpoint of a prescribed edge, so all three of its hexagons are deletion repairs at that edge. The second quartet can come from other hexagons. The search constructs the certificates before using the orientation of the triple to identify which output is convex. Every output is compared with an exhaustive seven-point census. [Search and exact replay](check_six_hexagons.py)

| Configuration | Unmarked triples admitting a marked quartet | Recovered / actual heptagons |
|---|---:|---:|
| Unique unmarked heptagon | 49 | 1 / 1 |
| One-point replacement | 35 | 180 / 180 |
| Four-extender alternative | 263 | 100 / 100 |
| Interior heptagons | 261 | 12 / 12 |
| Replacement of 0 by 7 | 34 | 0 / 360 |

The seven 32-point deletions of the unique-heptagon control give zero conflicting comparisons. The replacement control illustrates the extra reach of the six-hexagon test. For the triple with source labels $10,11,12$, the marked quartet $9,23,28,41$ and the unmarked quartet $0,2,14,18$ have opposite views. The second quartet supplies the seven. In the interior control **all** convex heptagons avoid **every** vertex of the ambient hull. Lean verifies the literal nontriangular hypotheses, an actual heptagon, and the failure of the proposed hull-vertex strengthening. The exact enumeration finds twelve. [Interior obstruction](InteriorHeptagons.lean) · [Coordinates](interior_control.json)

A fifth control rules out requiring this test in the universal proof. In the unique-heptagon configuration replace source label 0 by 7, retaining the three marked corners. The new set satisfies the nontriangular hypotheses and has 45,478 convex hexagons and 360 convex heptagons. The search over **every** candidate triple and every pair of quartets, with the marked-edge requirement removed, finds zero opposite comparisons. A separate monotone-chain hull enumeration agrees. The H2 hypotheses are kernel-checked. An angular-chain certificate still succeeds on this control using 42 marked hexagons and one order at root 62. Its verifier recovers the heptagons with labels $5,6,7,9,12,16,20$ and $5,6,7,9,12,16,21$. [H2 example](NoOppositeH2.lean) · [Exhaustive sextet test](check_six_hexagons.py) · [Chain certificate](shifted_chain_certificate.json) · [Replay](check_shifted_chains.py)

In fact, once a marked quartet is known to accept each pair of a triple but reject all three together, the opposite-view test finds exactly the heptagons containing that triple. The other four vertices of any such heptagon provide the second quartet. [Equivalence](SixHexagons.lean)

For five common candidates, a related sufficient condition uses only pairs. If the candidates can be colored with two colors so that the line through each like-colored pair separates the observers and each unlike-colored pair leaves them on the same side, every candidate triple extends exactly one of the two cores. A two-point core and a four-point core then force a seven. [General theorem](OppositeViews.lean)

## What the Marked Repairs Determine

Fix a marked vertex $r$ and three other points. A convex six-point repair containing all four fixes the rooted quadruple as convex. A four-point core containing $r$ can give the opposite sign under heptagon avoidance: if the core takes each of the three pairs, a positive rooted test would extend it with all three. **The core may be different for every triple.** A group of seven is convex when each of its four-subsets has an even number of negative rooted triples. This follows from the five-point determinant product. [Rooted repair closure](RootedRepairClosure.lean)

An independently kernel-checked theorem proves the 27-hexagon implication for **every** injective rational placement of the 14 labels in general position, irrespective of coordinates or angular order. [Uniform fourteen-label theorem](InteriorRepairPattern.lean)

The finite traces start with marked convex hexagons and use parity and the three-pair implication under the hypothesis of no heptagon. They force a contradiction from 21 selected hexagons on 11 labels in the unique-heptagon drawing, 38 on 19 labels in the four-extender drawing, and 27 on 14 labels in the interior drawing. [Parity evidence](repair_parity_evidence.json) · [Replay](check_repair_parity.py)

The one-point replacement drawing demonstrates the limit of those rules. A complete abstract assignment to its 40,920 quadruples satisfies all 23,800 marked-repair inputs and every five-point parity equation. Each of its 4,272,048 seven-subsets has a negative quadruple. An angular order rules out this behavior. For four points in increasing angular order at one supported vertex, the four rooted triple defects change value at most once. [Angular order theorem](RootedPacket.lean) · [Abstract countermodel replay](check_repair_parity.py)

At source label 62, **67 marked hexagons and one angular order on 21 relevant labels** force at least one of six specified seven-subsets to be convex. The reduced Boolean proof has 417 input clauses and 163 deductions. The standard-library checker verifies each source hexagon, the angular comparisons, the derivation of every clause, and every deduction. In the published drawing the convex candidate has source labels $5,6,10,11,12,14,18$. The full geometric implication for every realization, including the interpretation of all 417 clauses, passed the pinned Lean kernel. A smaller independent certificate uses 24 marked hexagons on 14 labels in the same angular order. [Uniform 21-label theorem](RootedReplacement.lean) · [21-label certificate](replacement_packet_certificate.json) · [14-label certificate](replacement_packet_14.json) · [Independent verifier](check_rooted_repair.py)

Two quartets with the same line parity may hide different members of the common triple while their eleven points avoid a heptagon. The integer example satisfies all six hexagon tests and excludes every one of its 330 seven-subsets. [Different hidden vertices](DifferentHiddenExample.lean)

## What Two Hexagons Can Force

Keep one oriented edge $ac$ of two distinct convex hexagons. Order their other vertices by angle at $a$ and record which hexagon contains each vertex. Up to exchanging the two hexagons there are 160 possible words. Exactly **13** force a convex heptagon in their union. In twelve, two shared vertices occur at positions far enough apart in the two sequences to splice a five-vertex chain. In the thirteenth the two inner chains are $(u,x,p,y)$ and $(x,q,y,v)$ with $p$ before $q$ at $a$. At least one of $(u,x,p,y,v)$ and $(u,x,q,y,v)$ forms the required chain. Each of the other 147 words has an integer realization with no convex heptagon anywhere in the union. [Splice theorems](EdgeChainSplice.lean) · [Unordered-polygon adapter](EdgeRepairFamily.lean) · [Classification verifier](check_supported_hexagon_pairs.py) · [147 realizations](supported_hexagon_pairs.json)

Three hexagons can force more than any of their pairs. If their inner vertices in order are $1234$, $1245$, and $1356$, then $12356$ makes a heptagon with the common edge. The turns $234$ and $245$ force the missing turn $235$. All three two-hexagon sublayouts have counterexamples in the same catalog. [Three-repair proof](ThreeEdgeRepairs.lean)

In the four-extender control there are 2,704 pairs of marked repairs on a common oriented boundary edge whose union covers an actual heptagon through that edge. Together they cover all 100. Their 33 distinct pairs of angular-order words each have a rational realization avoiding a heptagon everywhere in the union. The additional ambient geometry matters even when the two repairs cover the desired points. [Two-order audit and counterexamples](check_paired_repairs.py)

## Where The Hull Corners Can Fail

One 33-point integer example satisfies all the nontriangular hypotheses and has exactly one convex heptagon. It avoids all three prescribed corners. Lean checks the hypotheses, the existence of a heptagon, and the failure of the strengthened statement requiring a heptagon to meet one of the corners. The finite audit checks uniqueness. [Corner obstruction](CornerObstruction.lean)

| Configuration | Convex heptagons | Cores with a seven-clique | Cores with strict degree excess |
|---|---:|---:|---:|
| Unique unmarked heptagon | 1 | 2,001 | 28 |
| One-point replacement | 180 | 43 | 648 |
| Four-extender alternative | 100 | 0 | 544 |

The unique heptagon has two vertices that form an edge of the entire 33-point hull. Each of the 26 other points forms a triangle on that **same edge** containing the other five heptagon vertices strictly inside. Thus in every subset containing the heptagon and even one more point, its only two exposed vertices remain adjacent. Deleting points to expose a diagonal of this heptagon requires deleting all 26. The triangle and visibility claims are checked in Lean. The enumeration establishes uniqueness of the heptagon. [Visibility theorem](HiddenHeptagon.lean) · [Integer audit](check_repair_intersections.py)

In that same 33-point configuration, a 14-point subset contains all three marked corners, an outside-diagonal point, all three ordered radial pairs, and repairs for **every** permitted deletion in the full set. The subset itself has zero convex heptagons. Fourteen is the minimum support size in this configuration, already forced by the two outer radial pairs. A proof that uses only the union of an arbitrarily selected collection of the stipulated witnesses can therefore miss the unique heptagon. [Construction](WitnessCore.lean) · [Minimum proof](WitnessMinimum.lean) · [Source-label witnesses](witness_protocol.json) · [Replay](check_witness_support.py)

The first example has no nonconvex four-clique. In the third, that condition supplies a heptagon despite every repair graph having clique number at most six. The first two use the public 64-point binomial configuration recorded by **animeinc** in desk note 931163. A separate dynamic program verifies that 32 is the maximum heptagon-free subset size in that 64-point configuration. [Public coordinate source](https://lefttosolve.com/api/desk/board?problem=Erdos107.erdos_107&since=931162) · [Exact controls](controls.json) · [Integer audit](check_controls.py)

The open implication is to extract a forcing configuration from the deletion repairs and angular witnesses in **every** admissible H2 set. The unique-heptagon control shows that a proof restricted to heptagons through the marked corners misses a genuine case. The six-hexagon theorem now couples different repair families, including families that reach a heptagon wholly inside the ambient hull. The 360-heptagon control shows that agreement at every single triple can persist. Angular comparisons between different triples are one route beyond that obstruction.

## Reproduce

Verified changes are committed and pushed to the [Erdős 107 research branch](https://github.com/mattdorman/open-math-agents/tree/work/erdos-107-convex-polygons/research/erdos107).

The proofs were checked with Lean 4.33.1 and the Mathlib environment pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From the root of a prepared Left to Solve checkout, run the following commands.

```sh
research_dir="$PWD/research/erdos107"
(cd .oma/formal-conjectures && lake build FormalConjectures.ErdosProblems.107 && lake env python3 "$research_dir/check_lean.py")
python3 "$research_dir/check_controls.py"
python3 "$research_dir/check_repair_intersections.py"
python3 "$research_dir/check_nested_edge.py" --direct --deletions --all-hexagons
python3 "$research_dir/check_supported_hexagon_pairs.py"
python3 "$research_dir/check_six_hexagons.py" --deletions
python3 "$research_dir/check_paired_repairs.py" --classify --layouts
python3 "$research_dir/check_repair_parity.py"
python3 "$research_dir/check_rooted_repair.py"
python3 "$research_dir/check_rooted_repair.py" "$research_dir/replacement_packet_14.json"
python3 "$research_dir/check_shifted_chains.py"
python3 "$research_dir/check_witness_support.py"
python3 "$research_dir/check_mutation_saturation.py"
python3 "$research_dir/check_opposite_wall_edge.py"
python3 "$research_dir/check_aligned_wall.py"
python3 "$research_dir/build_angular_seventeen.py"
python3 "$research_dir/check_angular_exceptions.py"
python3 "$research_dir/check_mutation_walls.py"
python3 "$research_dir/check_halving.py" --sweep
python3 "$research_dir/check_local_swap_windows.py"
python3 "$research_dir/check_fixed_swap_completion.py" --slot 4 --sparse
python3 "$research_dir/check_fixed_swap_completion.py" --slot 5 --sparse
python3 "$research_dir/check_short_swap_obstruction.py"
python3 "$research_dir/check_hull_endpoint_orders.py"
python3 "$research_dir/check_hull_bracket_refinement.py"
python3 "$research_dir/check_marked_split_tables.py"
python3 "$research_dir/check_fixed_swap_completion.py" --slot 4
python3 "$research_dir/check_fixed_swap_completion.py" --slot 5
python3 "$research_dir/check_opposite_pair_lines.py"
python3 "$research_dir/check_failed_windows.py"
python3 "$research_dir/check_opposite_coverage.py"
python3 "$research_dir/check_common_six_cap.py"
python3 "$research_dir/check_shared_cap_wedges.py"
python3 "$research_dir/check_total_crossings.py"
python3 "$research_dir/check_weighted_crossings.py"
python3 "$research_dir/check_opposite_twins.py"
python3 "$research_dir/check_thin_observers.py"
python3 "$research_dir/check_wedge_ten.py"
python3 "$research_dir/check_nineteen_seed_cut.py"
python3 "$research_dir/check_crowded_cap.py"
python3 "$research_dir/check_wedge_insertion.py" --rebuild
python3 "$research_dir/check_seed_cut_capacity.py"
python3 "$research_dir/check_five_wedge_flanks.py"
python3 "$research_dir/check_five_wedge_frames.py"
python3 "$research_dir/check_variable_observer_cuts.py"
python3 "$research_dir/check_mandatory_cap_edges.py"
python3 "$research_dir/check_wedge_two_insertions.py"
python3 "$research_dir/check_wedge_six_insertions.py"
python3 "$research_dir/check_twin_observer_frames.py"
python3 "$research_dir/check_twin_frame_separator.py"
python3 "$research_dir/check_zero_crossing_segments.py"
python3 "$research_dir/check_zero_crossing_thirteen.py" --rebuild
python3 "$research_dir/check_single_crossing_examples.py" --rebuild
python3 "$research_dir/check_sixteen_one_crossing_walls.py"
python3 "$research_dir/check_one_crossing_controls.py"
python3 "$research_dir/check_one_crossing_sharp_observers.py"
python3 "$research_dir/check_one_crossing_thirteen.py" --rebuild
python3 "$research_dir/check_stationary_one_crossing.py" --rebuild
python3 "$research_dir/check_single_observer_thirteen.py" --rebuild
python3 "$research_dir/check_flank_four.py" --rebuild
python3 "$research_dir/check_two_crossing_pattern.py"
python3 "$research_dir/check_matched_crossing_order.py"
python3 "$research_dir/check_stationary_two_crossings.py" --rebuild
python3 "$research_dir/check_row_column.py"
python3 "$research_dir/check_stationary_crossing_exceptions.py"
python3 "$research_dir/check_crossing_capacity_walls.py"
python3 "$research_dir/check_stationary_three_ranked.py" --rebuild
python3 "$research_dir/check_eleven_bracket.py"
python3 "$research_dir/check_ten_observer_saturation.py" --rebuild
python3 "$research_dir/check_full_observer_columns.py"
python3 "$research_dir/check_packed_rup.py"
python3 "$research_dir/check_deleted_flank_eight.py" --rebuild
python3 "$research_dir/check_seed_family_ranked.py" --rebuild
python3 "$research_dir/check_nine_parity.py"
python3 "$research_dir/check_seed_secant_wedges.py"
python3 "$research_dir/check_heptagon_fan.py"
python3 "$research_dir/check_extremal_seed.py"
python3 "$research_dir/check_guarded_sign_census.py"
python3 "$research_dir/check_guarded_seed_realizations.py"
python3 "$research_dir/check_guarded_chord_hexagons.py"
python3 "$research_dir/check_supporting_chord_moves.py"
python3 "$research_dir/check_residual_pentagon_frontier.py"
python3 "$research_dir/check_residual_pentagons.py"
python3 "$research_dir/check_window_incidence_bound.py"
python3 "$research_dir/check_window_crossing_threshold.py"
python3 "$research_dir/check_polygon_extension_frontier.py"
python3 "$research_dir/check_guarded_seed_ranked.py" --rebuild
python3 "$research_dir/check_grouped_observers.py" --rebuild
python3 "$research_dir/check_skew_wall_blocks.py"
python3 "$research_dir/check_chain_bottleneck.py" 15
```

The first command compiles into a temporary directory and audits the declarations again after a fresh import. The finite audits use Python’s standard library and exact integer arithmetic.
