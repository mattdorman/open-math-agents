# The generic complex rank of 10 × 430 × 3766 tensors

The rank is **3852**. A cyclic construction over the field of 3853 elements gives a surjective Jacobian for a sum of 3852 simple tensors. The parameter count excludes 3851. The check below reconstructs every matrix from 20 exceptional cyclic gaps and works with at most 448 columns.

## Replay

A C++17 compiler and the standard library suffice. Compile and run the verifier with

```sh
c++ -O2 -std=c++17 verify_gap430.cpp -o verify_gap430
./verify_gap430
```

Its nonzero shared determinant is **1194 modulo 3853**. It verifies ranks 438, 440, and 40 in the three eliminations described below. Together they give rank 38520 for the coupled normal equations.

## The cyclic points

Let `p=3853`, `r=3852`, and `ω=2` in the prime field. The verifier checks that ω has order r. The r points have first and second factors

```text
x[t,i] = ω^(t α[i]),      y[t,j] = ω^(t β[j]),       0 ≤ t < r.
```

The first-axis exponents are 0,1,…,8,2690. The 430 second-axis exponents start at zero. Their cyclic gaps are nine except for a gap of ten at index 246 and gaps of eight at indices 5, 9, 118, 148, 157, 221, 224, 249, 294, 311, 313, 319, 341, 359, 370, 375, 377, 392, and 421. These are zero-based indices.

Give cell (i,j) the color α[i]+β[j] modulo r. Every color occurs. The Fourier matrix on the colors is nonsingular, so the matrices orthogonal to every x[t]⊗y[t] are exactly those whose entries sum to zero in each color class. Call this space V. It has dimension 4300−3852=448. Taking one pivot cell in each color class gives explicit independent coordinates for V.

At t=0, the matrices in V that also annihilate variations in the first and second factors have all row and column sums zero. The resulting arm matrix on V has rank 438, leaving a ten-dimensional normal space. Its computed basis gives an array N with 448 rows and 10 columns. At time t, a normal vector has free coordinates

```text
diag(ω^(−t color[d])) N v[t],      v[t] ∈ F_p^10.
```

Multiplication by ω^(t color) on each entry takes the two arm conditions to row and column sums at the identity while preserving the common color constraints.

## The third factors and the eight spare equations

Build a matrix W with 86 rows and 3852 columns. Use seventeen blocks of five rows and 224 consecutive columns, followed by one row and 44 columns. In each large block, row g has weight one on its 44 private columns and on the last four columns shared by all five rows. All its other entries are zero. The last row has weight one on its 44 private columns. Each row has a private column, so W has rank 86. Let the columns of Z be any basis of its kernel. The 3852 rows of Z are the third factors z[t] in dimension 3766.

Within the first large block the 44 private normal matrices give an ordinary matrix with 448 rows and 440 columns. It has full column rank. Its eight-dimensional left kernel supplies all remaining equations for that group. Twisting each group by its starting character identifies its ordinary matrix with the first one. For shared column j, the resulting block of its quotient matrix is

```text
L diag(ω^((44g−220−j) color[d])) N,      0 ≤ g < 5, 0 ≤ j < 4,
```

where the rows of L span the ordinary left kernel. The resulting 40 × 40 matrix has determinant 1194. Consequently all forty shared unknowns vanish in a homogeneous relation, and the private columns then force all their own unknowns to vanish. Each large block contributes rank 2240, and the last private-only block contributes 440. Translating a block in time scales its rows by nonzero characters, so the overall rank is 17·2240+440=38520. The complete system has 86·448=38528 rows.

To see why this proves the required tangent rank, take a dual tensor orthogonal to all values of the Jacobian. Variations in z[t] force all of its matrix slices to lie in V. Contracting with each chosen z[t] gives matrices F[t] in the ten-dimensional normal spaces at their corresponding times. Their coordinate tuple obeys WF=0 because WZ=0. The preceding injectivity gives F[t]=0 for all t. Since the columns of Z are independent, all original slices vanish. The Jacobian therefore surjects onto the full tensor space.

Lift the coordinates of x, y and Z to integer representatives. The Jacobian has integer polynomial entries, so a full minor nonzero modulo 3853 remains nonzero over the complex numbers. The 3852-summand map is dominant and its image contains a nonempty Zariski-open subset. A simple tensor has 10+430+3766−2=4204 parameters, so a sum of 3851 simple tensors has dimension at most 16189604, less than the ambient dimension 16193800. This proves the stated generic rank.
