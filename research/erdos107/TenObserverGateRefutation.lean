import ManyWedgeCertificate

/-! # Refuting avoidance in the two gate regions -/
namespace E107TenObserverGate
set_option maxHeartbeats 0
set_option maxRecDepth 70000
set_option Elab.async false
namespace LeftProof
verify_wedge_refutation "tenth_flank_2.json"
#print axioms certificate
end LeftProof
namespace RightProof
verify_wedge_refutation "tenth_flank_4.json"
#print axioms certificate
end RightProof
end E107TenObserverGate
