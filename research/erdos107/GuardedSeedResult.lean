import GuardedSeedRowMatch
import GuardedSeedPhysical
import GuardedSeedOrdinarySources
import GuardedSeedSourceAudit

/-! # A stationary heptagon with nine seed orientations free

The nineteen stationary labels may vary at all nine specified comparisons.
After sorting the thirteen opposite points, at most three nonexempt
crossings force seven stationary vertices including an opposite point. -/
namespace E107GuardedSeedResult
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107MutationSaturation (Point)
open E107SupportedConvexSeven (Witness)
open E107GuardedSeedPhysical (Agrees)
open E107GuardedSeedSources

theorem ordered_stationary (p : Label → Point) (agreement : Agrees p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (ranked : Ordered p)
    (few : (E107OneCrossing.crossings p \ E107UnqueriedCrossingPairs.exceptionPairs).card ≤ 3) :
    Witness 19 p :=
  E107GuardedSeedPhysical.force_checked (vars:=ordinary.variables) ordinary.sources
    (fun _ mem => ordinary_valid mem) ordinary_avoids ranked_halfplanes affine_rows affine_checked_zero
    all_rows_match crossing_grid prefix_bounded E107GuardedSeedRefutation.certificate
    p agreement gp hi lo ranked few

#print axioms ordered_stationary
end E107GuardedSeedResult
