import ManyWedgeCertificate

/-! # All crossings incident to one observer in the 33-label configuration

The geometric input is followed by 442 implications marking an active
observer and 78 pairwise exclusions. The pinned kernel checks the
empty-clause proof for the complete 21,772-clause input. -/
namespace E107SingleObserverCertificate
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "single_observer_thirteen.json"
#print axioms certificate
end E107SingleObserverCertificate
