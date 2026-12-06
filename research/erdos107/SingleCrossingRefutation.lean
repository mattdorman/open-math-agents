import ManyWedgeCertificate

/-! # The global 33-label one-crossing refutation

The source comprises 30,989 geometric clauses and 1,543 sequential-counter
and XOR clauses. Each LRAT deduction leading to the empty clause is checked
against this complete formula. -/
namespace E107SingleCrossingCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "one_crossing_thirteen.json"

#print axioms certificate
end E107SingleCrossingCertificate
