import GuardedSeedInput

/-! # Physical orientation data for the nine-free stationary branch -/
namespace E107GuardedSeedSources
open E107ManyWedgeCertificate (atom)
open E107GuardedSeedProjection (slot freeAt replacement)
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false in
load_guarded_seed_data "guarded_seed_ranked.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev «variables» := ordinary.variables
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem reference_matches : coords=E107ZeroCrossingSources.coords := by decide +kernel

theorem table_matches : E107GuardedSeedSources.variables =
    E107ZeroCrossingSources.variables.map (fun group => group.map replacement) := by decide +kernel

theorem guard_slots : ∀ j : Fin 9,
    atom E107ZeroCrossingSources.variables (slot j) = (0,19,⟨20+j.val,by omega⟩) ∧
    atom E107GuardedSeedSources.variables (slot j) = freeAt j := by decide +kernel

theorem dimensions : ordinary.coords.size=20 ∧ geometryPrefix.length=ordinary.rules.length+cuts.length ∧
    (ordinary.variables.toList.map Array.size).sum=4316 := by decide +kernel

#print axioms reference_matches
#print axioms table_matches
#print axioms guard_slots
#print axioms dimensions
end E107GuardedSeedSources
