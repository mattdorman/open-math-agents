# A binary witness for the 10 × 1,032 × 8,944 endpoint

The generic complex rank is **9,245**. This coordinate-star construction is independent of the cyclic witness over the field of 73,961 elements.

## Reproduce the certificate

Run the independent verifier with the 5,416-byte certificate beside it. Python 3 and its standard library suffice.

```sh
python3 -B verify_star.py
```

The output reports the ranks of the 215 local normal systems and the determinant of the final 7,525-by-7,525 matrix over the binary field. The saved receipt is in verification.json. To regenerate the same data with the search routine, run `python3 -B search_star.py 1 4`. The search uses high-coordinate pivots. The independent verifier uses low-coordinate pivots, derives new bases for every normal space, checks every basis vector against the original equations, and projects to a different set of common free coordinates.

## The coordinate-star construction

In column j of a 10-by-1,032 matrix retain row zero and row 1+(j mod 9). Use every other matrix unit as a rank-one sample. This gives 8,256 coordinate samples. An additional 989 rank-one samples have normalized left factor (1,ξₛ) and right factor ηₛ. The compact input supplies the nine-bit ξₛ, the seed for the ηₛ, the 215 marked sample indices, and their seven-bit weights. Each marked first factor occurs just once. The other first factors may recur with independent right factors. The 989 additional product constraints are independent on the 2,064 surviving matrix cells, giving a common annihilator of dimension 1,075.

At mark t, the column tangent equations express its top free cell in terms of the other free cell vⱼ, via the (j mod 9)th bit of ξₜ. The 988 other product equations and the nine remaining row tangent equations impose 997 independent constraints on v. Every marked normal space has dimension 35. The seven weighted relations then map the direct sum of those 215 normal spaces to seven copies of the common annihilator. Both dimensions equal 7,525. The determinant is one modulo two. The seven-row weight matrix is surjective because all seven coordinate unit columns occur.

Lift the fixed factors and weights to integral representatives. The matrix of weighted bilinear and arm equations has integral polynomial entries; its injectivity modulo two supplies a nonzero minor over the complex numbers. A packet with 215 marked points and seven relations therefore contributes 208 third coordinates. Simultaneous complex specialization permits 43 copies of this packet with their required disjoint ordered markings on the same 9,245 samples. The full tangent space is spanned in third dimension 43·208=8,944. The volume 10·1,032·8,944 is exactly 9,245 times (10+1,032+8,944−2), so the dimension lower bound gives equality.

The Lean file Star1032Reduction.lean expresses the characteristic transfer, packet gluing and reduced-equation sufficiency over the previously checked Friedland library. This independent route uses exact Python for the binary determinant computation.
