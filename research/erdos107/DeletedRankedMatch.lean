import DeletedRankedData
import DeletedRankedRefutation
import MaskedTwoCrossing

/-! # Matching all geometric clauses and the masked two-crossing suffix -/
namespace E107DeletedRanked
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem all_rows_match : E107InsertionFormulaMatch.sameRows E107DeletedRankedRefutation.formula
    (prefixFormula.and E107MaskedTwoCrossing.assumptions)=true := by decide +kernel
theorem crossing_grid : E107SingleCrossingInsertion.gridCheck ordinary.variables=true := by decide +kernel
theorem bounded : E107SingleCrossingCounter.bounded prefixFormula=true := by decide +kernel

#print axioms all_rows_match
#print axioms crossing_grid
#print axioms bounded
end E107DeletedRanked
