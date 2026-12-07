import SeedFamilySourceData
import ThreeCrossingCounter
import SeedFamilyRefutation
import InsertionFormulaMatch

/-! # Exact signed clause match for the seed-family refutation -/
namespace E107SeedFamilySources
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false in
theorem all_rows_match :
    E107InsertionFormulaMatch.sameRows E107SeedFamilyCertificate.formula
      (geometryPrefix.and E107ThreeCrossingCounter.assumptions) = true := by decide +kernel

#print axioms all_rows_match
end E107SeedFamilySources
