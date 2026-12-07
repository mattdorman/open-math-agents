import PackedRup

/-! # Empty-clause certificate for the grouped-observer input -/
namespace E107ObserverRefutation
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_packed_rup "grouped_observers.json" proof "grouped_observers.rup"
#print axioms certificate
end E107ObserverRefutation
