# Generic Complex Rank on Four Consecutive Slices

Matt Dorman · December 6, 2026

Let `T(b) = floor(43(b+8)/5)`. For every integer `b ≥ 200`, the generic complex tensor rank of `10 × b × (T(b)+3)` is `ceil(10bc/(b+c+8))`, where `c = T(b)+3`. The preceding three slices give the same formula throughout the critical band `T(b) ≤ c ≤ T(b)+3`, `10 ≤ b`, `c ≤ 9(b−1)`. Below each slice's critical cutoff the rank is `min(10b,c)` by the previously proved unbalanced result. For example, the format `10 × 12,032 × 103,547` has generic complex rank **107,787**. [Four-slice theorem and examples](FriedlandFourSliceBand.lean)

## The Three Exceptional Classes

Smaller tensor formats supply spanning tangent spaces for 117 residue classes modulo 120 at all sufficiently large widths. A finite proof covers the initial critical interval from 200 through 4,469. The donor construction applies from 4,183 with four additional widths handled by a full packet at intercept 200. [Initial interval](FourthPrefix.lean) · [Donor decompositions](FourthDonorBridge.lean) · [Assembly](FriedlandFourSliceBand.lean)

The three exceptional progressions have `b = 120t+270+e`, with `e = 0, 1, 2`. The old construction for the remaining block required `25J ≤ 24M+120`, where `J` is its number of slices and `M` its number of ordinary points. Here `25J−24M = 121+e` for every `t`. Adding periods leaves the deficit unchanged. Distributing the points across blocks of the middle axis gives the required spanning tangent on all three progressions. [Exact deficit](FourthPrefix.lean) · [Geometric construction](FourthResidualGeometry.lean) · [Exceptional progressions](FourthExceptionalResidual.lean)

The full packets on those progressions have intercepts 198, 199, and 200 in the relation `b = 24h+K`. The published construction already handles 198. The unit grid handles 199. For 200, the large-height construction uses 26 tiles and a square with eight extra coordinates. A separate interpolation argument supplies that square at every remaining odd parameter. [Intercept 199](FourthFull199.lean) · [Odd square](FourthEightSquare.lean) · [Intercept 200](FourthFull200.lean)

On one progression the residual construction extends two offsets farther and proves one rank for ten consecutive third dimensions. [Proof and replay](transfer/README.md)

## Reproduce The Proof

Use the prepared `formal-conjectures` checkout and Lean 4.33.1 described in the [base replay instructions](../README.md). From the directory containing the existing `replay.py`, run the same command with `--fourth-slice`.

```sh
python3 replay.py "$FC_CHECKOUT" "$HANDOFF" "$BUILD" --lean "$LEAN_BIN" --fourth-slice
```

`FC_CHECKOUT` is the pinned Lean project, `HANDOFF` is this fork's `research/friedland-handoff` directory, `BUILD` is a separate output directory, and `LEAN_BIN` is the Lean executable. The extension pins the original source manifest and adds the modules needed for `FriedlandFourSliceBand.band`. The checker treats warnings as errors and audits the reported axioms. [Extension manifest](manifest.json) · [Independent replay receipt](verification.json)
