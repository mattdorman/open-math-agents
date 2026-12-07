import DeletedRankedData
import DeletedFlankSupport
import OneCrossingAuditReader

/-! # Exact label support and integer signs of the retained source rows -/
namespace E107DeletedRanked
open E107DeletedSupport (Outside omitted RetainedOrder)
open E107ZeroCrossing (Label FixedRows)
open E107MutationSaturation (Point)
open E107SingleCrossingInsertion (constants)
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

theorem support : demandRules.all (Outside omitted)=true := by decide +kernel
theorem regular_support : ordinary.rules.all (Outside omitted)=true :=
  (Bool.and_eq_true_iff.mp ((List.all_append ..) ▸ support)).1
theorem cuts_supported : cuts.all (fun q =>
    [q.a,q.b,q.c,q.d].all (fun i => decide (i∉omitted)))=true := by decide +kernel
theorem affine_rows : E107NormalizedInsertion.decodedFormula ordinary.variables affineFormula =
    cuts.map (E107AffineCircuit.reduced constants 20) := by rfl
theorem affine_checked : cuts.all (E107AffineCircuit.check 20 coords)=true := by decide +kernel

check_single_crossing_seed E107DeletedRanked.demandRules as sign_audit

theorem fixed_from_eighteen {p : Label → Point} (order : RetainedOrder p) : FixedRows demandRules p :=
  E107DeletedSupport.fixed_from_eighteen support sign_audit.facts.1 order

#print axioms support
#print axioms cuts_supported
#print axioms affine_rows
#print axioms affine_checked
#print axioms fixed_from_eighteen
end E107DeletedRanked
