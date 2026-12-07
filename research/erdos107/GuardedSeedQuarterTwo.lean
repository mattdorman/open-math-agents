import GuardedSeedSourceData
import OrdinarySourceQuarters

/-! # Guarded geometric source quarter 2 -/
namespace E107GuardedSeedSources
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false in
check_ordinary_quarter 1 at 0 using E107GuardedSeedProjection.projection
#print axioms ordinary.quarterTwo
end E107GuardedSeedSources
