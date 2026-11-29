# Friedland tensor rank handoff

Matt Dorman · 29 November 2026

The open target is Friedland’s conjecture on the generic rank of complex
three-tensors in the ordered critical range. The enclosed proofs establish
families of the conjecture and geometric lemmas for proving further cases.
The general conjecture remains open.

## Main theorem

Let k≥1, a≥4k+6, and c=(a−1−k)(b+a−2). Whenever (a−k)(a−2)≤kb, the
generic complex rank of an a×b×c tensor is

    (a−1)b − floor(kb/(a−k)).

Under a≤b, the strict funding inequality is exactly Friedland’s ordered
critical condition c≤(a−1)(b−1). Every critical middle width on these
integer lines is covered. The kernel checks include 31×121×3600 of rank
3601; 48×429×18050 of rank 20064; and 53×473×22008 of rank 24486.
An earlier sufficient test missed 72 formats in its finite range. All 72
are covered by the theorem. Their dimensions are in the accompanying table.

The key construction is a cyclic evaluation pattern with two Cauchy
systems. Its pure square fits every width at least the number of missing
marks. This lets a low normal-height configuration be moved across one
stride to the remaining high heights. Copies of the full packet fill the
third side, with any division remainder placed in a zero-width summand.

[Full source](FriedlandFullIntegerCritical.lean) · [Exact replay receipt](verification.json) · [Former screen misses](former-screen-misses.tsv)

## Where to start in Lean

| Declaration | What it supplies |
|---|---|
| `FriedlandIntegerWidths.every_critical` | Integer slopes under the original critical inequality |
| `FriedlandIntegerWidths.every_funded` | The rank formula and its adjacent funded boundary |
| `FriedlandIntegerWidths.lower_third` | Projection to smaller third sides with the same count |
| `FriedlandCyclicSquare.pure_square` | The cyclic Cauchy square, including equal widths |
| `FriedlandStrideRescue.pool` | Assembly of full packets and leftover ordinary marks |
| `FriedlandRationalWidening.gcd_widths` | All sufficiently large middle widths on compatible rational slopes |
| `FriedlandAllMiddleSides.critical_rank` | Every critical midpoint width when six divides the first dimension |
| `FriedlandCyclicRectangle.all_savings` | Pure rectangles admitted by the fibre budget, including large savings |

The last declaration is in a separate standalone file. It proves
`Aug a b c 0 0 (c+k) ((a−1)b−f)` under 2≤a, 0<b, k≤a−2 and fc≤kb.
Its square specialization `FriedlandCyclicRectangle.unrestricted_square`
holds for every positive width. The two files are independent compilations.

[Rectangular interpolation proof](UnrestrictedPureRectangleAudit.lean)

## Remaining work

The integer-line theorem assumes a≥4k+6. A concrete next test is the range
3k+6≤a<4k+6. In the existing stride proof, weaken the lower bound on the
starting width K from n=a−2 to K≥2, keeping the explicit sample and width
inequalities. The unrestricted square supplies the geometric input at
K<n. At high height h=n+j, try ℓ=floor(a/k) and K=b−hℓ. Prove the
remaining transverse and low-height inequalities before treating the
result as established. The format 186×878×132750 is a useful test;
its dimension-count prediction is 162012. The broader conjecture also
includes third dimensions outside the proved lines and plateaus.

## Replay

Use the formal-conjectures checkout at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its compiled Mathlib
dependencies and Lean 4.33.1. From the handoff directory, run

    python3 replay.py /path/to/formal-conjectures

The script checks both source digests, replays the audit bytes recorded
in `verification.json` with warnings as errors, and checks the axiom
reports. It only adds temporary files in a disposable directory. The
main replay used a single Lean worker and about 10.2 GiB of memory.
The proof archive and its SHA-256 index preserve earlier mathematical
sources, including intermediate attempts. Use the two standalone files
and their receipts for the checked results above.

[Open project target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) · [Earlier three-slice proof PR](https://github.com/lefttosolve2/open-math-agents/pull/110046) · [Friedland’s paper](https://arxiv.org/abs/0805.3777)
