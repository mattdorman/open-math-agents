import ZeroCrossingData

/-! # Kernel comparison of all normalized zero-crossing source rows -/
namespace E107ZeroCrossingSources
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false in
check_normalized_wedge "zero_crossing_thirteen.json" fixed 20 of 33 using changeSign

#print axioms sources
end E107ZeroCrossingSources
