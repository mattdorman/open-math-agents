# An independent binary witness for 10 × 430 × 3,766

Seventeen packets with 224 marked points and five independent relations each give 3,723 third coordinates. An ordinary packet with 44 marked points and one relation gives another 43. The full construction uses 3,852 points.

## The perfect packet

Work first over the two-element field. In column j of a 10-by-430 matrix retain row zero and row 1+(j mod 9). For each of the 3,440 remaining entries take its coordinate matrix unit as one rank-one sample. Take 412 further rank-one samples with left factors (1,ξₛ) and right factors ηₛ. The common annihilator of all 3,852 samples has dimension 448.

Choose 224 of the additional samples as marks. A normal matrix at mark t is described by one scalar vⱼ in each column. Its two free cells are the product of vⱼ and the (j mod 9)th bit of ξₜ and vⱼ. The other 411 rank-one samples impose 411 scalar equations on the 430 variables. The nine remaining left-arm equations each involve the columns in one residue class modulo nine. All 420 equations are independent at each selected mark. Each individual normal therefore has ten free parameters.

Give the 224 marks the columns of the supplied five-row binary weight matrix. It contains all five coordinate unit columns. Its five relations send the direct sum of the 224 ten-dimensional normal spaces to five copies of the common 448-dimensional annihilator. The resulting square matrix has 2,240 rows and columns. Gaussian elimination gives determinant one modulo two.

Running the verifier generates `star-data.json` with all 412 coordinate pairs, all marks and weights, a basis for each of the 224 local normal spaces, and the free indices of the common annihilator. `verify_star.py` independently constructs the normal spaces using least-index pivots, checks their equations, and computes the determinant on the free common coordinates. Run `python3 -B verify_star.py` beside `star-certificate.json`. It requires only the Python standard library.

## Passage to complex generic rank

The weighted normal equations at the chosen integer representatives form an integral matrix. Its reduction modulo two is injective. An integral lift of a modular left inverse has product determinant odd, so that same matrix is injective over the complex numbers. The five unit columns make the complex weights surjective. The 44-point ordinary marking follows from the established marking theorem at normal height ten. Simultaneous complex specialization provides the two factor arrays for all 18 packets at once, including their requested placements among the 3,852 global points. Block-diagonal gluing gives a full tangent at 3,852 rank-one tensors. The dimension lower bound gives equality.

The included Python verifier checks the finite elimination and writes its result to `independent-star-verification.json`. The separate cyclic construction also supplies a fully kernel-checked exact rank theorem. [Lean proof](../../Friedland430.lean#L8809)
