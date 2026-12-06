import StationaryOneCrossingPrefixData
import StationarySingleCrossingRefutation
import SingleCrossingGoal

/-! # Exact layout of the stationary one-crossing exclusion

The geometric clauses omit the moving label, while the 33-label
orientation numbering and the global crossing assumptions agree
with the larger one-crossing formula. The checks below use the
stationary capsule itself for both the prefix and complete row stream. -/
namespace E107StationarySingleCrossingLayout
open E107SingleCrossingCounter (bounded)
open E107SingleCrossingInsertion (gridCheck)
open E107SingleCrossingGlue (splitCheck)
open E107StationaryOneCross (geometryPrefix)
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem crossing_grid : gridCheck E107StationaryOneCross.ordinary.variables=true := by decide +kernel

theorem prefix_bounded : bounded geometryPrefix=true := by decide +kernel

theorem all_rows_match :
    splitCheck E107StationarySingleCrossingCertificate.formula geometryPrefix=true := by decide +kernel

#print axioms crossing_grid
#print axioms prefix_bounded
#print axioms all_rows_match
end E107StationarySingleCrossingLayout
