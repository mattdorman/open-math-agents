# Five consecutive Friedland plateau tops

For each middle width b=520 through 524, the complex generic rank of the tensor format (10,b,N) is 9b−21, where N=9b−133 is the largest third dimension on that rank plateau. The rounded rational line is c=floor(43(b+8)/5).

| b | Rounded c | Top N | Generic rank | Prime | Shared minor determinants |
|---:|---:|---:|---:|---:|---:|
| 520 | 4,540 | 4,547 | 4,659 | 9,319 | 4,913 and 596 |
| 521 | 4,549 | 4,556 | 4,668 | 9,337 | 1,466 and 4,767 |
| 522 | 4,558 | 4,565 | 4,677 | 46,771 | 16,323 and 27,558 |
| 523 | 4,566 | 4,574 | 4,686 | 23,431 | 19,894 and 19,673 |
| 524 | 4,575 | 4,583 | 4,695 | 9,391 | 7,616 and 8,529 |

## Replay

A C++17 compiler and its standard library suffice. Compile the verifier once. The main input reconstructs all five witnesses from 938 bytes. The second input independently certifies the shared exponent pattern described below.

```sh
c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
./verify_endpoints < certificates.txt
./verify_endpoints < shared-pattern-520-521.txt
```

Each output line reports the rank, the prime and character, the physical arm and ordinary ranks, and the rows and determinant of a full minor for each remaining system. The recorded outputs are in verification.json and shared-pattern-verification.json.

## What stays the same

Write r=9b−21, D=10b−r=b+21, and H=D−(10+b−2). All five cases have H=13 and r−N=112. Each of the 112 relation rows has 41 exclusive marked points. The number of shared points is 67, 76, 85, 94 and 103 respectively. The spare dimension in the full parameter count is 25, 20, 15, 10 and 5.

The first factors have character exponents 0 through 8 together with one exceptional exponent. The second-factor exponent list is specified by cyclic gaps whose default value is nine. Total shortening relative to the default is 21 in every case.

At b=520 and 521 a single literal exception pattern suffices. Both use the full first-factor list (0,1,2,3,4,5,6,7,8,1096), and both use the same exceptional second-axis gap values at the same positions. Appending one final ordinary gap of nine changes the width from 520 to 521. The prime and relation-packet sizes are chosen for the new rank. The alternative pair of inputs and their replay show that the arithmetic of the exponents survives this extension.

## Why the finite tests give the complex ranks

In the prime field choose the primitive rth root in each record. At time t the first and second factors at indices i and j have entries ω^(tαᵢ) and ω^(tβⱼ). Fourier inversion identifies their common bilinear annihilator with the matrices whose entries of each color αᵢ+βⱼ modulo r sum to zero. The verifier checks every color occurs. The free-cell differences give D coordinates, and the signed row and column incidence equations at the identity reduce this to a 13-dimensional local normal space. At each subsequent time the coordinates of its basis are multiplied by the inverse characters of the free-cell colors.

The ordinary block for 41 consecutive exclusive marks has 533 independent columns. Projecting shared columns to the ordinary left kernels leaves the two small matrices explicitly checked in each record. The packets use coefficient one on each shared mark. Translations multiply rows by invertible characters, so each recorded full minor works on every translated copy. The verifier checks the complete allocation has 112 relation rows, r marked points, and rH independent normal columns. The relation matrix has independent rows because each row has exclusive marks.

Take the columns of the third-factor matrix to be a basis of the relation kernel. Injectivity on the weighted normals then makes the Jacobian of the r-term tensor parameterization surject. Its nonzero minor remains nonzero after lifting the three factors to integer representatives and then to the complex numbers. The parameter dimension for r−1 summands is smaller than the ambient dimension in all five cases. These two bounds give the ranks in the table. The portable calculation verifies the finite-field witnesses exactly. Individual Lean kernel receipts, when present, are separate from these readbacks.
