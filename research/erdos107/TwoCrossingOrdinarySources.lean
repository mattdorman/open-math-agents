import TwoCrossingSourceData

/-! # Kernel comparison of every ordinary two-crossing source row -/
namespace E107TwoCrossSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_one_crossing_ordinary "stationary_two_crossings.json"

#print axioms ordinary.sources
end E107TwoCrossSources
