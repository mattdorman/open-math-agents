# Further Endpoints on the Two-Fifths Line

Matt Dorman · December 2026

The first dimension is 10. At middle width (b), the rounded rational
third width is `floor(43(b+8)/5)`. Each entry below gives the highest third
dimension with the indicated predicted rank in the critical range.
A finite-field tangent witness proves the generic upper bound over the
complex numbers, and the dimension count supplies the lower bound.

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

At widths 670, 671 and 695 the top third side equals the rounded third
side. The parameter surpluses are 16, eight and 298. Both input sets
are self-contained, and the same C++17 program verifies them. An
alternative pair of small inputs for 520 and 521 checks a common
exception pattern on the second axis. Enlarging that cycle by one
ordinary gap preserves the construction after changing the prime and
the packet sizes. [Five top endpoints](certificates/top-520-524/README.md) · [Three rounded endpoints](certificates/rounded-endpoints/PROOF.md)

## Propagation to Large Middle Widths

Write `v(b) = 9b − floor(b/24)`. For every `b ≥ 1200` outside the
residues 23, 70, 71 and 95 modulo 120, the generic complex rank on the
rounded line is exactly `v(b)`, its dimension count. This covers 116
of 120 residue classes. The proof uses gluing with donor blocks of
middle dimensions 192, 312 and 432. The separate all-width theorem
continues to bound the rank within one of the dimension count on every
critical width. [Multiway theorem](multiway/release/FriedlandMultiwayCofinite.lean) · [Gluing construction and replay](multiway/RESULTS.txt) · [All-width bound](../propagation/FriedlandTwoFifthsGlobalWindow.lean)

## Replay

To check the eight endpoint certificates, compile once from this directory
and run both inputs.

```sh
c++ -O2 -std=c++17 certificates/rounded-endpoints/verify_endpoints.cpp -o /tmp/friedland-endpoints
/tmp/friedland-endpoints < certificates/rounded-endpoints/certificates.txt
/tmp/friedland-endpoints < certificates/top-520-524/certificates.txt
/tmp/friedland-endpoints < certificates/top-520-524/shared-pattern-520-521.txt
```

To check the multiway theorem, use a built formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. From this
directory run the following command with those paths.

```sh
python3 multiway/replay.py --project /path/to/formal-conjectures --lean /path/to/lean --base ../propagation/FriedlandTwoFifthsPropagation.lean
```
