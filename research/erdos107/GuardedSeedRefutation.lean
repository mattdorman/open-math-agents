import PackedRup

/-! # Empty-clause certificate for the guarded stationary input -/
namespace E107GuardedSeedRefutation
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_packed_rup "guarded_seed_ranked.json" proof "guarded_seed_ranked.rup"
#print axioms certificate
end E107GuardedSeedRefutation
