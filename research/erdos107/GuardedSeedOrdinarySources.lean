import GuardedSeedQuarterOne
import GuardedSeedQuarterTwo
import GuardedSeedQuarterThree
import GuardedSeedQuarterFour
import GuardedSeedSourceAudit

/-! # Checked ordinary guarded clauses and their old vertices -/
namespace E107GuardedSeedSources
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false in
join_ordinary_quarters

theorem ordinary_valid {r : E107JointInsertion.Rule 33} (hr : r ∈ ordinary.rules) :
    E107JointInsertion.valid 20 r = true := by
  have all := List.all_eq_true.mp ordinary.sources.checked r hr
  exact E107GuardedSeedProjection.valid_twenty
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1 (old_if_cyclic hr)

#print axioms ordinary.sources
#print axioms ordinary_valid
end E107GuardedSeedSources
