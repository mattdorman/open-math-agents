import MarkedColumnData
import OneCrossingAuditReader

/-! # Interpolating the marked-column certificate at the moving label

The fixed requests consist of the ordinary source rules and the affine
quartet signs. Check them against the stationary reference once, with
the swapped-ray secant excluded.
-/
namespace E107MarkedColumnGeometry

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_single_crossing_seed E107MarkedColumnSources.demandRules as checked

theorem reference_matches : E107MarkedColumnSources.coords=E107ZeroCrossingSources.coords := by decide +kernel

#print axioms checked
#print axioms reference_matches
end E107MarkedColumnGeometry
