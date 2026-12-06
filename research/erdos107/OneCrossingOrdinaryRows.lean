import OneCrossingPrefixData

/-! # The 30,781 ordinary geometric clauses in the one-crossing refutation -/
namespace E107OneCrossSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_one_crossing_ordinary "one_crossing_thirteen.json"
#print axioms ordinary.sources
end E107OneCrossSources
