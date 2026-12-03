# The two-period mixed cap

The finite cap is the augmented tensor assertion `Aug 10 240 190 148 0 45 2002`. It supplies a 190-dimensional third space from 148 full marked points, 45 middle-direction fibres and 2,002 last-direction fibres. Its nominal tangent surplus is four.

## Why one period cannot work

For any spanning `Aug a b c r α β γ`, the common matrix annihilator E of the r+γ last-direction product samples has dimension e≥ab−r−γ. On E-valued third-coordinate tensors, contracting with each of the r ordinary third factors returns at most one element of E. The remaining α and β fibres test at most aα+bβ scalars. Dimension comparison therefore forces (c−r)(ab−r−γ)≤aα+bβ. This inequality is proved in `FriedlandCapObstruction.projection_bound`.

The one-period candidates `Aug 10 120 (118+72j) 74 0 (44+75j) 1001` miss this bound by 220 dimensions for every j≥0. Keeping further neutral strips preserves the deficit. For the two-period cap the corresponding test is 10,500≤10,800.

## The exact binary construction

In each of 240 columns retain row zero and row 1+(j mod 9). Take the other 1,920 coordinate matrix units and 230 additional products as the 2,150 common constraints. The first 148 additional products supply the ordinary marked factors. The others and the coordinate units supply the 2,002 extra last-direction fibres. The 45 middle-direction fibres have separately chosen normalized first factors.

The common matrix annihilator has dimension 250. Column tangent equations on each marked contraction reduce that matrix to 240 free cells. At each ordinary mark the other product constraints and the nine remaining left-arm equations have rank 238, leaving a two-dimensional normal. At each extra middle-direction mark the product constraints have rank 230, leaving ten dimensions. There are 148·2+45·10=746 independent local scalar coordinates before gluing.

Partition the contractions into three groups. The first two contain 50 ordinary contractions and 15 middle-fibre contractions apiece; the third contains 48 and 15. The sum of the matrices in each group is required to vanish. After projecting each group to the 250 free coordinates of the common annihilator, the stacked matrix has rank 746 on 750 rows. The three indicator rows are independent. Choose the 193-by-190 third-factor matrix with column space the kernel of those rows, and lift the integer representatives to characteristic zero. The mixed normal equations then kill every possible dual tensor on the 10-by-240-by-190 ambient space.

The file cap2-certificate.json records the marked points and the seed of the explicit right factors. verify_cap2.py re-derives every local basis using pivots opposite to those in find_cap2.py, checks its equations against the original products, and verifies the 750-by-746 matrix in both row and column order. The verifier also generates MixedCapData.lean, including the row-packed local equations, free coordinates, bases and global weights.
