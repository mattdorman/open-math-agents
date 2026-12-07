import SeedFamilySourceData

/-! # Ordinary source rows shared by the stationary seed family -/
namespace E107SeedFamilySources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_one_crossing_ordinary "seed_family_ranked.json"

#print axioms ordinary.sources
end E107SeedFamilySources
