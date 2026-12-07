import GroupedObserverData
import OrdinarySourceQuarters

/-! # Checking ordinary source quarter 3 of four -/
namespace E107ObserverSources
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option Elab.async false in
check_ordinary_quarter 2
#print axioms ordinary.quarterThree
end E107ObserverSources
