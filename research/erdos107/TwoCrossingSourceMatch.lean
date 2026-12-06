import TwoCrossingSourceData
import TwoCrossingCounter
import TwoCrossingRefutation
import InsertionFormulaMatch

/-! # Exact full-row identity for the stationary two-crossing proof

The complete checked LRAT input is exactly the geometric prefix followed
by the crossing clauses. The check includes literal signs and order,
the order of clauses, and every variable index.
-/
namespace E107TwoCrossSources
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false in
theorem all_rows_match :
    E107InsertionFormulaMatch.sameRows E107TwoCrossCertificate.formula
      (geometryPrefix.and E107TwoCrossingCounter.assumptions) = true := by decide +kernel

#print axioms all_rows_match
end E107TwoCrossSources
