import ManyWedgeCertificate

/-! The checker replays the 79,408 deductions of the protected-flank empty-clause proof. -/

namespace E107FlankFourRefutation
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "flank_four_proof.json"
#print axioms certificate
end E107FlankFourRefutation
