import OneCrossingPhysicalPrefix
import SingleCrossingRowMatch

/-! # Global one-crossing exclusion for the 33-point failed-window chamber

A single refutation covers the entire set of 221 possible crossing
segments and the case of zero crossings. The source reader checks the
geometric rules and the affine circuit clauses against their own
coordinates. The computation below identifies their concatenation
with all 1543 physical mismatch and counter rows in the LRAT input. -/
namespace E107SingleCrossingResult
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered Witness)
open E107MutationSaturation (Point)
open E107SingleCrossingInsertion (UniqueCrossing)
open E107OneCrossSources (geometryPrefix demandRules)

/-- With the thirteen old points in angular order at the first anchor,
at most one old-to-flank segment crossing the chord forces a convex seven
through an old point in the prescribed seed-sign chamber. The kernel
checks both clause blocks and the closing refutation. -/
theorem ordered_post (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (ranked : Ordered p) (one : UniqueCrossing p) : Witness p :=
  E107SingleCrossingGlue.acceptance (vars := E107OneCrossSources.variables) all_rows_match
    crossing_grid prefix_bounded E107SingleCrossingCertificate.certificate p gp hi lo one
    (E107OneCrossSources.physical_prefix p given gp lo ranked)

#print axioms ordered_post
end E107SingleCrossingResult
