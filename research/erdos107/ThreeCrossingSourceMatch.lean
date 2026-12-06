import ThreeCrossingSourceData
import ThreeCrossingCounter
import ThreeCrossingRefutation
import InsertionFormulaMatch

/-! # Exact signed clause match for the ranked three-crossing refutation -/
namespace E107ThreeCrossSources
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false in
theorem all_rows_match :
    E107InsertionFormulaMatch.sameRows E107ThreeCrossCertificate.formula
      (geometryPrefix.and E107ThreeCrossingCounter.assumptions) = true := by decide +kernel

#print axioms all_rows_match
end E107ThreeCrossSources
