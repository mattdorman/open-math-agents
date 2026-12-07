import ThreeCrossingInsertion
import SeedFamilyOrdinarySources
import SeedFamilySourceAudit
import SeedFamilySourceMatch

/-! # A stationary heptagon from the shared orientation demands

The fixed comparisons used by the certificate suffice. The thirteen
opposite labels are in angular order at the first anchor. Crossings
at the eleven specified flank/old rank pairs are unrestricted. The
seven extracted vertices include an old label and omit position 19.
-/
namespace E107SeedFamilySources
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered)
open E107MutationSaturation (Point)
open E107SupportedConvexSeven (Witness)

theorem ordered_fixed (p : Label → Point) (given : FixedRows demandRules p)
    (gp : Ordinary p) (hi : Above p) (lo : Below p) (ranked : Ordered p)
    (few : (E107OneCrossing.crossings p \ E107UnqueriedCrossingPairs.exceptionPairs).card ≤ 3) : Witness 19 p := by
  apply E107ThreeCrossingInsertion.force_any_checked (vars:=ordinary.variables) all_rows_match
    crossing_grid prefix_bounded E107SeedFamilyCertificate.certificate p gp hi lo few
  exact E107StationaryInsertionSource.physical_prefix ordinary.sources ordinary_avoids
    affine_rows affine_checked pins_exact p given gp lo ranked

#print axioms ordered_fixed
end E107SeedFamilySources
