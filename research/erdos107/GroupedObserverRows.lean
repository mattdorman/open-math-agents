import GroupedObserverQuarterOne
import GroupedObserverQuarterTwo
import GroupedObserverQuarterThree
import GroupedObserverQuarterFour
import AffineCircuitRealization

/-! # Satisfying the ordinary and affine clauses on a drawing without a witness -/
namespace E107ObserverSources
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered Witness)
open E107SingleCrossingInsertion (values)
open E107NormalizedInsertion (actual)
open E107MutationSaturation (Point)
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false in
join_ordinary_quarters

theorem physical_prefix (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (lo : Below p) (ranked : Ordered p) (absent : ¬Witness p) :
    (values E107ObserverSources.variables (actual p)).satisfies_fmla geometryPrefix :=
  E107AffineCircuit.sorted_prefix ordinary.sources affine_rows affine_checked pins_exact p given gp lo ranked absent

#print axioms ordinary.sources
#print axioms physical_prefix
end E107ObserverSources
