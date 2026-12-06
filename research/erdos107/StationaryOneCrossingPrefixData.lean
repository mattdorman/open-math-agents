import OneCrossingInput

/-! # The mover-free geometric source of the one-crossing certificate -/
namespace E107StationaryOneCross
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
load_one_crossing_data "stationary_one_crossing.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev «variables» := ordinary.variables
noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem dimensions : coords.size = 20 ∧ ordinary.rules.length = 17526 ∧ cuts.length = 247 ∧
    geometryPrefix.length = 17773 ∧ (ordinary.variables.toList.map Array.size).sum = 4316 := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
end E107StationaryOneCross
