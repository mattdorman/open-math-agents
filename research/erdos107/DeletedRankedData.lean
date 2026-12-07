import OneCrossingInput

/-! # The geometric prefix for deletion at two charged crossings -/
namespace E107DeletedRanked
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false in
load_one_crossing_data "deleted_flank_eight_two_ranked.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev vars := ordinary.variables
noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def prefixFormula := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20)=affinePins := by rfl
theorem dimensions : coords.size=20 ∧ prefixFormula.length=ordinary.rules.length+cuts.length ∧
    (ordinary.variables.toList.map Array.size).sum=4316 := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
end E107DeletedRanked
