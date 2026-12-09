# Generic complex rank of 10 × 431 × 3775 tensors

The generic rank is **3861**. A cyclic Jacobian over the prime field of order 7723 gives the upper bound with four spare dimensions. The dimension of the family of 3860-term tensors gives the lower bound.

## Reproduce the certificate

The self-contained C++17 verifier reconstructs the coordinates from the gap list below and checks the ranks by modular elimination.

```sh
c++ -O2 -std=c++17 verify_gap431.cpp -o verify_gap431
./verify_gap431
```

It obtains a 90 × 90 determinant of **1218** and a 50 × 50 minor of **3069**, both modulo 7723.

## The cyclic factors

Over this field, ω=9 has order r=3861. Write x[t,i]=ω^(t α[i]) and y[t,j]=ω^(t β[j]) for 0≤t<r. The first-axis exponents are 0,1,…,8,998. The 431 second-axis exponents start at zero. Their cyclic gaps are nine except for a gap of seven at index 282 and gaps of eight at indices 48, 62, 87, 108, 150, 175, 177, 188, 193, 194, 228, 279, 294, 300, 346, and 401. All indices are zero-based.

The color of cell (i,j) is α[i]+β[j] modulo r. Every color occurs. The r Fourier rows force a matrix orthogonal to all x[t]⊗y[t] to have sum zero in each color class. Choose one pivot per class. The other 449 cells are free coordinates on this common annihilator V.

At t=0, the row and column sums of such a matrix must vanish to annihilate the first and second tangent arms. The resulting matrix on V has rank 439. Its ten-dimensional kernel supplies the columns of a 449 × 10 matrix N. At mark t, these ten basis vectors acquire the inverse character ω^(−t color) on each entry. Multiplying by the forward character recovers the row and column sums at t=0.

## Short relation blocks

Build an 86 × 3861 matrix W in nine consecutive blocks. Eight blocks have ten rows and 449 columns. In each large block, row g has ones in its 44 private columns, numbered 44g through 44g+43, and in the nine shared columns 440 through 448. The last block has six groups of 44 private columns and five shared columns. All remaining entries are zero. Each row contains a private unit column, so W has rank 86. The 3861 rows of any basis matrix Z for its kernel are the third factors in dimension 3775.

For each group the matrix of its 44 private normal spaces has rank 440. Each group thus leaves nine rows of independent linear conditions. Let L span this left kernel at the first group. In a block of u groups with v shared marks, twisting away the starting character of each group gives the quotient matrix with (g,j)-block

```text
L diag(ω^((44g−44u−j) color[d])) N,    0 ≤ g < u, 0 ≤ j < v.
```

The verifier checks full column rank in both cases. For (u,v)=(10,9), the quotient matrix has 90 rows and 90 columns. For (6,5) these dimensions are 54 and 50. The shared coefficients must therefore vanish, and independence of each private block then forces its private coefficients to vanish. Translating all the indices in a block scales each physical row by a nonzero character. The global normal system consequently has rank 8·4490+2690=38610 in 86·449=38614 rows.

For a tensor annihilating the full tangent Jacobian, variation of the third factors puts every matrix slice in V. Its contractions at the marks belong to the ten-dimensional normal spaces by the other two tangent arms. These contractions obey W times the contraction tuple equal to zero because WZ=0. The normal system just checked is injective, so every contraction vanishes. Z has independent columns, and all original matrix slices must vanish. This proves surjectivity of the Jacobian over the finite field.

The Jacobian entries are integer polynomials in the coordinates of the three factors. Lifting the finite-field coordinates to integers gives a full minor whose nonzero residue proves it is nonzero over the complex numbers. The 3861-term parameterization is therefore dominant and its image contains a nonempty Zariski-open set. A rank-one tensor in this format has 4214 parameters. The 3860-term family has dimension at most 16266040, below the ambient 16270250. Together these bounds give the exact complex generic rank.
