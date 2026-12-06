import FlankFourData

/-! The kernel compares each retained orientation row with its radial or cyclic geometric source. -/

namespace E107FlankFourSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
check_normalized_wedge "flank_four_geometry.json" fixed 20 of 33 using changeSign
#print axioms sources
end E107FlankFourSources
