import ManyWedgeCertificate

/-! # The propositional exclusion for six freely placed old points -/
namespace E107SixWedgeCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option erdos107.traceReplay true
verify_wedge_refutation "wedge_six_insertions.json"
#print axioms certificate
end E107SixWedgeCertificate
