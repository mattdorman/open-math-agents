import OneCrossingInput

/-! # Sorted input for the case in which crossings share an old point

The physical block uses all thirteen old points in angular order at anchor 0.
Both anchor signs of every mixed pair remain independent here. The 520
counter clauses express the restriction on the common old endpoint.
-/
namespace E107MarkedColumnSources
open E107SingleCrossingInsertion (constants)
open E107NormalizedInsertion (decodedFormula)
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
load_one_crossing_data "single_observer_thirteen.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev «variables» := ordinary.variables
noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem dimensions : coords.size=20 ∧ ordinary.rules.length=20786 ∧ cuts.length=466 ∧
    geometryPrefix.length=21252 ∧ (E107MarkedColumnSources.variables.toList.map Array.size).sum=4316 := by decide +kernel

theorem affine_rows : decodedFormula E107MarkedColumnSources.variables affineFormula =
    cuts.map (E107AffineCircuit.reduced constants 20) := by rfl

theorem affine_checked : cuts.all (E107AffineCircuit.check 20 coords)=true := by decide +kernel

theorem affine_omits_twins : cuts.all (fun q => !(q.a==4 && q.b==5 && q.c==19)) = true := by decide +kernel

#print axioms pins_exact
#print axioms dimensions
#print axioms affine_rows
#print axioms affine_checked
#print axioms affine_omits_twins
end E107MarkedColumnSources
