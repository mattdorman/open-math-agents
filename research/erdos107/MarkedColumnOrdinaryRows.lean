import MarkedColumnData

/-! # The 20,786 ordinary clauses in the single-observer certificate -/
namespace E107MarkedColumnSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_one_crossing_ordinary "single_observer_thirteen.json"
#print axioms ordinary.sources
end E107MarkedColumnSources
