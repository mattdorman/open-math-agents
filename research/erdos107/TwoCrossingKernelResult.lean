import TwoCrossingInsertion
import TwoCrossingPhysicalPrefix
import TwoCrossingSourceMatch

/-! # The sorted stationary source with at most two chord crossings

The crossing locations are arbitrary. The extracted seven uses an old
label and omits the spare point.
-/
namespace E107TwoCrossSources
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered)
open E107MutationSaturation (Point)
open E107SupportedConvexSeven (Witness)

theorem ordered_stationary (p : Label → Point) (seed : E107ZeroCrossingSeed.MatchesSeed p)
    (gp : Ordinary p) (hi : Above p) (lo : Below p) (ranked : Ordered p)
    (two : (E107OneCrossing.crossings p).card ≤ 2) : Witness 19 p := by
  apply E107TwoCrossingInsertion.force_any_checked (vars:=ordinary.variables) all_rows_match
    crossing_grid prefix_bounded E107TwoCrossCertificate.certificate p gp hi lo two
  exact physical_prefix p (fixed_from_seed seed) gp lo ranked

#print axioms ordered_stationary
end E107TwoCrossSources
