import OneCrossingPrefixData
import SingleCrossingGlue

/-! # The finite variable ranges of the global one-crossing proof

The geometric clauses use only orientation variables, and the 221 pairs
refer to exactly their two anchor comparisons in the geometric decoder. -/
namespace E107SingleCrossingResult
open E107SingleCrossingCounter (bounded)
open E107SingleCrossingInsertion (gridCheck)
open E107OneCrossSources (geometryPrefix)

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false in
theorem prefix_bounded : bounded geometryPrefix=true := by decide +kernel

theorem crossing_grid : gridCheck E107OneCrossSources.variables=true := by decide +kernel

#print axioms prefix_bounded
#print axioms crossing_grid
end E107SingleCrossingResult
