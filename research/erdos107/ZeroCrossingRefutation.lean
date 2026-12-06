import ManyWedgeCertificate

/-! # The propositional exclusion for thirteen opposite-side points at a zero-crossing wall -/
namespace E107ZeroCrossingCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
set_option erdos107.traceReplay true
verify_wedge_refutation "zero_crossing_thirteen.json"
#print axioms certificate
end E107ZeroCrossingCertificate
