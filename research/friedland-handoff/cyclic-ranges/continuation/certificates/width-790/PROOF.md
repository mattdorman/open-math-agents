# Generic rank at middle width 790

The complex generic rank of a **10 × 790 × 6862** tensor is **7077**. A cyclic construction over the field of 28,309 elements yields a full Jacobian with 20 spare parameter dimensions. The ordinary 800-column submatrix has a nonzero minor 12666. Two independently checked shared minors are 3383 and 1740.

Compile the shared verifier and give it the 274-byte input.

```sh
c++ -O2 -std=c++17 verify_endpoints.cpp -o verify_endpoints
./verify_endpoints < certificates-790.txt
```

Take cyclic factors with coordinates ω^(t α[i]) and ω^(t β[j]), where ω=16 has order 7077. The first exponents are 0,1,…,8,5220. The input lists the exceptional second-axis gaps; all the other gaps equal nine. All colors α[i]+β[j] occur. The common annihilator of the first two factors has 823 free cell coordinates. Their arm constraints at the identity mark have rank 798, leaving 25 normal coordinates. At mark t, twist them by the inverse character of each cell's color.

Use seventeen packets with twelve groups of 32 private marks and eleven shared marks. Add one packet with eleven groups of 32 private marks and ten shared marks. Every shared weight is one. The resulting 215-row relation matrix on 7077 marks has 6862 independent null vectors, whose basis matrix supplies the third factors. After the private marks are eliminated, each group leaves 23 conditions. The 276 × 275 and 253 × 250 shared matrices have full column rank. Translating the packets rescales equations by nonzero characters, proving injectivity on all 176925 normal variables.

For any dual tensor killing the Jacobian, its third-axis slices lie in the color annihilator and its contractions at the marks lie in the corresponding arm kernels. These contractions satisfy the relation equations by construction. Injectivity forces them to vanish, and independence of the third-factor columns gives zero for every original slice. Thus the Jacobian surjects in the finite field. Lifting factor coordinates to integers preserves its nonzero full minor over the complex numbers. The rank-7077 parameterization is dominant. The dimension bound for 7076 summands is strictly below the 54209800-dimensional tensor space, giving the stated generic rank.
