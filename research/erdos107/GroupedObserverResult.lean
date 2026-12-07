import GroupedObserverRefutation
import GroupedObserverRows
import GroupedObserverInsertion

/-! # A convex heptagon under the certified bound on distinct old endpoints

The signed DIMACS rows consumed by the refutation must agree with the
geometric source and any observer clauses. Each old endpoint contributes
one unit to the bound irrespective of how many flank segments cross. -/
namespace E107ObserverSources
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered Witness)
open E107MutationSaturation (Point)
open E107OneCrossing (crossings)
open E107GroupedObserverCounter (assumptions)
open E107InsertionFormulaMatch (sameRows)
open E107SingleCrossingInsertion (gridCheck)
open E107SingleCrossingCounter (bounded)
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

private noncomputable def grouped : Bool := E107ObserverRefutation.formula.length != geometryPrefix.length

theorem crossing_grid : gridCheck E107ObserverSources.variables=true := by decide +kernel

theorem prefix_bounded : bounded geometryPrefix=true := by decide +kernel

theorem all_rows_match : sameRows E107ObserverRefutation.formula
    (if grouped then geometryPrefix.and (assumptions limit) else geometryPrefix)=true := by decide +kernel

theorem ordered_post (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (ranked : Ordered p)
    (few : ((crossings p).image Prod.snd).card ≤ limit) : Witness p := by
  have matchRows := all_rows_match
  cases mode : grouped with
  | false =>
    simp only [mode,Bool.false_eq_true,if_false] at matchRows
    exact E107InsertionFormulaMatch.force_from_match matchRows E107ObserverRefutation.certificate
      (physical_prefix p given gp lo ranked)
  | true =>
    simp only [mode,if_true] at matchRows
    exact E107GroupedObserverInsertion.force_any_checked (vars:=E107ObserverSources.variables)
      matchRows crossing_grid prefix_bounded E107ObserverRefutation.certificate
      p gp hi lo few (physical_prefix p given gp lo ranked)

#print axioms crossing_grid
#print axioms prefix_bounded
#print axioms all_rows_match
#print axioms ordered_post
end E107ObserverSources
