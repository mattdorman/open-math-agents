import OneCrossingInput

/-! # Source data for the 33-point one-crossing certificate -/
namespace E107OneCrossSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
load_one_crossing_data "one_crossing_thirteen.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev «variables» := ordinary.variables
noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

/-- The added stationary comparisons are exactly the fixed determinants of the affine cuts. -/
theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem dimensions : coords.size=20 ∧ ordinary.rules.length=30781 ∧ cuts.length=208 ∧
    geometryPrefix.length=30989 ∧ (E107OneCrossSources.variables.toList.map Array.size).sum=4316 := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
end E107OneCrossSources
