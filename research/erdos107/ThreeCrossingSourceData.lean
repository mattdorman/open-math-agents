import OneCrossingInput

/-! # Source data for three crossings outside the eleven ranked pairs

The capsule uses the stationary 33-label orientation encoding. Its
ordinary clauses and affine circuit clauses form the geometric prefix,
followed in the complete input by the counter for the charged pairs.
-/
namespace E107ThreeCrossSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
load_one_crossing_data "stationary_three_ranked.json"

noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem dimensions : ordinary.coords.size = 20 ∧
    geometryPrefix.length = ordinary.rules.length + cuts.length ∧
    (ordinary.variables.toList.map Array.size).sum = 4316 := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
end E107ThreeCrossSources
