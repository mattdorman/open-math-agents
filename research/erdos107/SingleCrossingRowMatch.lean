import SingleCrossingLayoutFacts
import SingleCrossingRefutation

/-! # Exact clause identity for the global one-crossing certificate

Every geometric and auxiliary clause, including literal order and sign,
agrees between the independently interpreted source and the LRAT input. -/
namespace E107SingleCrossingResult
open E107OneCrossSources (geometryPrefix)
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false in
theorem all_rows_match :
    E107SingleCrossingGlue.splitCheck E107SingleCrossingCertificate.formula geometryPrefix=true := by
  decide +kernel

#print axioms all_rows_match
end E107SingleCrossingResult
