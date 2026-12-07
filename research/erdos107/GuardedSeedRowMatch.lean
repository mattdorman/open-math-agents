import GuardedSeedRefutation
import GuardedSeedSourceData
import ThreeCrossingCounter
import InsertionFormulaMatch

/-! # Exact signed formula for the nine free stationary orientations -/
namespace E107GuardedSeedSources
set_option maxRecDepth 240000
set_option maxHeartbeats 0
set_option Elab.async false in
theorem all_rows_match : E107InsertionFormulaMatch.sameRows E107GuardedSeedRefutation.formula
    (geometryPrefix.and E107ThreeCrossingCounter.assumptions)=true := by decide +kernel

#print axioms all_rows_match
end E107GuardedSeedSources
