import ThreeCrossingSourceData

/-! # Ordinary source rows in the ranked three-crossing formula -/
namespace E107ThreeCrossSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_one_crossing_ordinary "stationary_three_ranked.json"

#print axioms ordinary.sources
end E107ThreeCrossSources
