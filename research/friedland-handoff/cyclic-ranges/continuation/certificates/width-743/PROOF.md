# Generic rank at middle dimension 743

The generic complex rank of a **10 × 743 × 6458** tensor is **6656**. Exact finite-field elimination gives a full-rank Jacobian modulo 13313. The nonzero minors in the shared blocks are 10360 and 4520.

The complete input is `certificates-743.txt`. It uses the same C++17 verifier as the other two-fifths endpoints.

```sh
c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
./verify_endpoints < certificates-743.txt
```

Use the primitive 6656th root 9 modulo 13313. At a mark t, the first two factors have coordinates ω^(t α[i]) and ω^(t β[j]). The input gives α=(0,1,…,8,5038) and the exceptional gaps of β. The common annihilator of all outer products has 774 free cell coordinates, one per nonpivot occurrence of a color α[i]+β[j] modulo 6656. Row and column sums in the identity-mark arm equations have rank 751, leaving 23 normal directions, transported to other marks by inverse-character scaling.

Use 24 blocks with eight groups and five shared marks and one block with six groups and two shared marks. Each group uses 33 private marks. The blocks partition all 6656 time indices. Their 198 total group rows have a private unit column each, and the rows of a basis matrix for the group-relation kernel give the third factors in dimension 6458.

For each group the ordinary columns have rank 33·23=759, with a nonzero minor 2687. The remaining 15 equations per group are the left kernel of the ordinary matrix. For eight groups they give a 120 × 115 shared matrix of rank 115; for six groups they give a 90 × 46 matrix of rank 46. Translating each block only rescales its rows by nonzero characters. The resulting coupled normal matrix is injective on all 23·6656=153088 columns.

A dual tensor annihilating the Jacobian has every slice in the common color annihilator by the third-factor tangent arms. Its contractions with the third factors give a tuple of normal matrices satisfying the group relations. The verified injectivity makes the tuple zero, and the third-factor basis matrix has independent columns, so all original slices also vanish. This proves Jacobian surjectivity. Lifting the coordinates to integers preserves a nonzero minor over the complex numbers, giving the generic-rank upper bound. Each simple tensor has 7209 parameters, and 6655 terms fall short of the ambient dimension. Hence the generic rank is exactly 6656.
