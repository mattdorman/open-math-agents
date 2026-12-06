import OneCrossingInput

/-! # Geometric source of the stationary two-crossing certificate

The existing 33-label reader keeps the 4316 physical orientation variables.
Label 19 is a spare position. Thirteen labels are free on the opposite side.
The ordinary geometric clauses and affine circuit clauses are read before
the separate crossing-counter suffix.
-/
namespace E107TwoCrossSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
load_one_crossing_data "stationary_two_crossings.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev «variables» := ordinary.variables
noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem dimensions : coords.size = 20 ∧ geometryPrefix.length = ordinary.rules.length + cuts.length ∧
    (ordinary.variables.toList.map Array.size).sum = 4316 := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
end E107TwoCrossSources
