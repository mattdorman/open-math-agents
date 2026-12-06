import ThreeCrossingInsertion
import ThreeCrossingOrdinarySources
import ThreeCrossingSourceAudit
import ThreeCrossingSourceMatch

/-! # A stationary heptagon with at most three charged crossings

The thirteen opposite labels are in angular order at the first anchor.
Only crossings outside the eleven specified flank/old rank pairs count
toward the bound. The seven extracted vertices include an old label and
omit position 19.
-/
namespace E107ThreeCrossSources
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107MutationSaturation (Point)
open E107SupportedConvexSeven (Witness)

theorem ordered_stationary (p : Label → Point) (seed : E107ZeroCrossingSeed.MatchesSeed p)
    (gp : Ordinary p) (hi : Above p) (lo : Below p) (ranked : Ordered p)
    (few : (E107OneCrossing.crossings p \ E107UnqueriedCrossingPairs.exceptionPairs).card ≤ 3) : Witness 19 p := by
  apply E107ThreeCrossingInsertion.force_any_checked (vars:=ordinary.variables) all_rows_match
    crossing_grid prefix_bounded E107ThreeCrossCertificate.certificate p gp hi lo few
  exact E107StationaryInsertionSource.physical_prefix ordinary.sources ordinary_avoids
    affine_rows affine_checked pins_exact p (fixed_from_seed seed) gp lo ranked

#print axioms ordered_stationary
end E107ThreeCrossSources
