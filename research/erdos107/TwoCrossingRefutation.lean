import ManyWedgeCertificate

/-! # LRAT refutation of the stationary two-crossing formula

The verifier imports the complete DIMACS formula and replays the deductions
ending in the empty clause. The physical prefix and the two-crossing suffix
are identified independently in TwoCrossingSourceMatch.
-/
namespace E107TwoCrossCertificate
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "stationary_two_crossings.json"

#print axioms certificate
end E107TwoCrossCertificate
