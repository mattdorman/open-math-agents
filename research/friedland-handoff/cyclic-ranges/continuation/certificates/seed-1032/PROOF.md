# Generic rank at the 1032-width perfect endpoint

The generic complex rank of the format **10 × 1032 × 8944 is 9245**. An integer coordinate certificate gives a full Jacobian over the field of 73961 elements. Its 175 × 175 reduced determinant is **59528**.

The same C++17 verifier used for the earlier two-fifths endpoints reads the complete cyclic exponents and packet shape from `certificates-1032.txt`.

```sh
c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
./verify_endpoints < certificates-1032.txt
```

Let ω=256 modulo 73961, of order 9245. The first two factors at time t have coordinates ω^(t α[i]) and ω^(t β[j]). The first exponents are 0,1,…,8,8291; the input lists exceptions to a gap of nine in the second exponents.

All 9245 colors α[i]+β[j] modulo 9245 occur. Thus the common annihilator of the first two outer products has 1075 free cell coordinates. The first and second tangent arms at zero impose 1040 independent row and column sum equations in this space, leaving 35 normal directions. The corresponding normals at time t are obtained by twisting each cell by ω^(−t color).

Split the 9245 point indices into 43 consecutive blocks of 215. Each block has seven groups with 30 private points per group and five points shared by all seven groups with weight one. The resulting block relation matrix has seven rows with distinct unit columns. The basis matrix for the full relation kernel has 9245 rows and 43(215−7)=8944 independent columns; its rows give the third factors.

Within each group, the 30 private packets contribute 1050 independent columns. Taking the quotient by those columns leaves 25 equation rows. Across the seven groups the 175 rows meet the 35·5 shared columns exactly. The verifier computes the nonzero determinant stated above. Translating all times in a block only multiplies the physical matrix rows by nonzero Fourier factors. All 43 blocks therefore give injective normal systems, filling a 323575 × 323575 global system.

A dual tensor annihilating the Jacobian has all matrix slices in the common annihilator by the third-factor tangent arms. Contracting with the constructed third factors yields a tuple in the normal spaces just described, obeying the block relations. Injectivity forces all contractions to vanish. Since the third-factor matrix has independent columns, all original slices vanish. The Jacobian over the finite field consequently has full rank.

Lifting the factor coordinates as integers retains a nonzero Jacobian minor over the complex numbers, so the 9245-term parameterization is dominant and contains a nonempty Zariski-open set in its image. Each simple tensor uses 9984 parameters. The ambient dimension equals 92302080=9245·9984, and the family of sums of 9244 simple tensors has dimension at most 92292096. This proves the exact generic rank.
