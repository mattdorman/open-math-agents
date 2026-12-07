import DeletedRankedData

/-! # Ordinary geometric source rows for the two-charged-crossing deletion -/
namespace E107DeletedRanked
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false in
check_one_crossing_ordinary "deleted_flank_eight_two_ranked.json"
#print axioms ordinary.sources
end E107DeletedRanked
