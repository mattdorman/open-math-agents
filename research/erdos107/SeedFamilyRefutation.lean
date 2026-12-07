import ManyWedgeCertificate

/-! # LRAT refutation for three charged crossings across the seed family

The checker replays every retained deduction from the original signed
clauses to the empty clause. The full input is matched to the geometric
prefix and the charged-pair counter in SeedFamilySourceMatch.
-/
namespace E107SeedFamilyCertificate
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option erdos107.traceReplay true
set_option Elab.async false
verify_wedge_refutation "seed_family_ranked.json"

#print axioms certificate
end E107SeedFamilyCertificate
