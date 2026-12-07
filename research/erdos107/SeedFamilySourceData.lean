import OneCrossingInput

/-! # Three-crossing source data for a family of stationary seeds

The same fixed demands are used throughout the seed family. The
ordinary clauses and affine circuit clauses form the geometric prefix,
followed in the complete input by the counter for the charged pairs.
-/
namespace E107SeedFamilySources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
load_one_crossing_data "seed_family_ranked.json"

noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem dimensions : ordinary.coords.size = 20 ∧
    geometryPrefix.length = ordinary.rules.length + cuts.length ∧
    (ordinary.variables.toList.map Array.size).sum = 4316 := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
end E107SeedFamilySources
