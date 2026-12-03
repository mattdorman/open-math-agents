# Five additional Friedland endpoints on the two-fifths line

The generic complex ranks below apply at the **top** third side of each indicated rank plateau. The floored rational line has third side `floor(43(b+8)/5)`. The common first dimension is ten.

| Middle side | Rounded third side | Top third side | Generic rank | Prime field |
| ---: | ---: | ---: | ---: | ---: |
| 464 | 4,059 | 4,062 | 4,157 | 24,943 |
| 475 | 4,153 | 4,161 | 4,256 | 8,513 |
| 507 | 4,429 | 4,430 | 4,542 | 13,627 |
| 510 | 4,454 | 4,457 | 4,569 | 45,691 |
| 511 | 4,463 | 4,466 | 4,578 | 9,157 |

## Independent replay

Compile and run the C++17 verifier beside `certificates.txt`.

```sh
c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
./verify_endpoints < certificates.txt
```

The verifier reconstructs every matrix from the two exponent lists. The first is explicit, and the second is compressed as exceptions to the default cyclic gap of nine. The remaining input describes groups of translated packets. The output records the selected rows and determinant of a full minor for each shared packet. The five-case readback is in `verification.json`.

## Why the certificate determines generic rank

Write a=10, b for the middle side, n for the top third side, and r for the claimed rank. Set D=ab−r, h=D−(a+b−2), q=r−n, and m=floor(D/h). In the specified prime field choose the primitive rth root ω in the input. At each time t=0,…,r−1 take rank-one factors with coordinates ω raised to tαᵢ and tβⱼ.

Fourier inversion says a bilinear form vanishes on the r products precisely when the coefficients in each color αᵢ+βⱼ modulo r sum to zero. The verifier checks all r colors occur. The annihilator consequently has D free coordinates, one for each nonpivot physical cell. In those coordinates the identity-time row and column tangent equations form the signed incidence matrix assembled directly by the verifier. Its kernel has dimension h. At time t the normal coefficients are obtained by multiplying the free coordinates by the inverse character of their colors.

A relation row with m exclusive marks at successive times gives hm independent normal columns. The calculation checks their rank and a basis of their left kernel. A packet with u relation rows and v additional shared marks uses u copies of the exclusive block. Every shared mark has coefficient one in each row. Projecting the shared columns to the exclusive left kernels reduces the remaining check to u(D−hm) rows and hv columns. Translation in time multiplies the physical coordinates by invertible characters, so the same minor suffices for every occurrence of a given packet. The verifier checks full column rank for every packet type, the total of q relation rows, and all r active points. The relation matrix has full row rank because every row has exclusive marks.

Take the third factor matrix to have columns forming a basis of the kernel of this q-by-r relation matrix. The computed injectivity kills the entire dual tangent annihilator. Thus the Jacobian at the r constructed points surjects over the prime field. Lifting the coordinates of all three factors to integers preserves a nonzero integral minor in characteristic zero. The complex sum-of-simple-tensors map is therefore dominant at r points, giving the generic upper bound. The verifier separately checks that (r−1)(a+b+n−2)<abn≤r(a+b+n−2), giving the lower bound.

These five finite-field certificates were checked by two exact computations. Their individual Lean proof status is reported separately from the C++ readback.
