# Consecutive ranks on Friedland’s two-fifths line

For each middle dimension $b$, take the third dimension $c=\lfloor 43(b+8)/5\rfloor$. Let $r$ be the ceiling of $10bc/(b+c+8)$. The rounded-line theorem gives the generic complex rank at $c$. The plateau theorem gives it at the largest critical third dimension with count $r$ and every smaller ordered third dimension with that count.

| Theorem | Middle dimensions | Number of widths |
|---|---|---:|
| `FriedlandCyclicRanges.rounded_193_742` | 193 through 742 | 550 |
| `FriedlandCyclicRanges.plateaus_193_536` | 193 through 536 | 344 |

The previous handoff proved the rounded line through 669 and the full plateaus through 519. A finite Lean proof checks 70 additional rounded widths and 12 additional top widths by reusing the published packet test. The eight cyclic endpoints below complete the two intervals. Each endpoint module imports the same `FriedlandCyclicBase`. [Previous handoff](https://github.com/mattdorman/open-math-agents/tree/0413facea4bcfa3ec5261c442206e469cca024a8/research/friedland-handoff/cyclic-ranges) · [Finite tables and combination proofs](FriedlandRangeExtension.lean)

| Middle width | Rounded third width | Certified third width | Generic rank |
|---:|---:|---:|---:|
| 520 | 4,540 | 4,547 | 4,659 |
| 521 | 4,549 | 4,556 | 4,668 |
| 522 | 4,558 | 4,565 | 4,677 |
| 523 | 4,566 | 4,574 | 4,686 |
| 524 | 4,575 | 4,583 | 4,695 |
| 670 | 5,830 | 5,830 | 6,002 |
| 671 | 5,839 | 5,839 | 6,011 |
| 695 | 6,045 | 6,045 | 6,226 |

## Replaying the proofs

Use Lean 4.33.1 and the project’s formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From `research/friedland-handoff/cyclic-ranges/continuation`, run the earlier replay first to build the prior results. The continuation reads its foundation and eight endpoint sources from `endpoints/`. For another layout, supply the source directory as a third positional argument. The script also accepts endpoint sources in subdirectories named after their middle widths.

```sh
python3 ../replay.py /path/to/formal-conjectures ../.. /path/to/prior-range-build --lean /path/to/lean
python3 replay.py /path/to/formal-conjectures /path/to/prior-range-build --lean /path/to/lean --build /path/to/new-range-build
```

The default replay compiles the shared foundation, each required endpoint, and both final theorems. It verifies the pinned source digests and all requested axiom reports. The build directory receives `verification-all.json` with the source hashes, object hashes, dependencies, and Lean version. Pass `--only rounded` or `--only plateaus` to replay a single result. The `--only conditional` mode checks the finite tables and combining theorems using the published prerequisites alone. For local runs, `--reuse-certified` validates the original one-thread endpoint receipts before reusing those objects. [Source manifest](inputs.json) · [Rounded-line theorem](FriedlandRounded742.lean) · [Plateau theorem](FriedlandPlateaus536.lean)
