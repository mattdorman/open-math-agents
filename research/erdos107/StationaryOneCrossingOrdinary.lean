import StationaryOneCrossingPrefixData

/-! # The ordinary rows of the reduced stationary certificate -/
namespace E107StationaryOneCross
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_one_crossing_ordinary "stationary_one_crossing.json"
#print axioms ordinary.sources
end E107StationaryOneCross
