import ManyWedgeCertificate

/-! # LRAT refutation for three charged crossings at fixed ranks

The checker replays every retained deduction from the original signed
clauses to the empty clause. The full input is matched to the geometric
prefix and the charged-pair counter in ThreeCrossingSourceMatch.
-/
namespace E107ThreeCrossCertificate
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "stationary_three_ranked.json"

#print axioms certificate
end E107ThreeCrossCertificate
