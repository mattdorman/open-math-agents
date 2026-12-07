import ManyWedgeCertificate

/-! # The checked empty clause for sixteen retained flanks and two charged crossings -/
namespace E107DeletedRankedRefutation
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false
set_option erdos107.traceReplay true
verify_wedge_refutation "deleted_flank_eight_two_ranked.json"
#print axioms certificate
end E107DeletedRankedRefutation
