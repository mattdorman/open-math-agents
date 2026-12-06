import ManyWedgeCertificate

/-! # The stationary one-crossing refutation

This formula uses the original 33-label index space, with geometric
sources omitting the moving label 19. Its 17,773 geometric rows are
followed by the same global 1,543 XOR and sequential-counter clauses. -/
namespace E107StationarySingleCrossingCertificate
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "stationary_one_crossing.json"
#print axioms certificate
end E107StationarySingleCrossingCertificate
