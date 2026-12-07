import GroupedObserverData
import OneCrossingAuditReader

/-! # Transporting the fixed orientation requests across the wall

Each fixed request has its reference sign and omits the ambiguous triple
consisting of the swapped pair and the moving point. -/
namespace E107ObserverSources
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false in
check_single_crossing_seed E107ObserverSources.demandRules as checked

theorem reference_matches : coords=E107ZeroCrossingSources.coords := by decide +kernel

#print axioms checked
#print axioms reference_matches
end E107ObserverSources
