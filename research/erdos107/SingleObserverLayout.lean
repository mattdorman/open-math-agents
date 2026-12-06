import MarkedColumnData
import SingleObserverRefutation
import SingleObserverCounter

/-! # Exact input identity for the sorted single-observer refutation

The geometric reader independently parses its 21,252 rows. This
comparison checks every signed DIMACS row in the full LRAT input
against that prefix followed by the 520 single-observer clauses. -/
namespace E107SingleObserverResult
open E107SingleCrossingCounter (bounded)
open E107SingleCrossingInsertion (gridCheck)
open E107InsertionFormulaMatch (sameRows)
open E107SingleObserverCounter (assumptions)
open E107MarkedColumnSources (geometryPrefix)
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem crossing_grid : gridCheck E107MarkedColumnSources.variables=true := by decide +kernel

theorem prefix_bounded : bounded geometryPrefix=true := by decide +kernel

theorem all_rows_match :
    sameRows E107SingleObserverCertificate.formula (geometryPrefix.and assumptions)=true := by decide +kernel

#print axioms crossing_grid
#print axioms prefix_bounded
#print axioms all_rows_match
end E107SingleObserverResult
