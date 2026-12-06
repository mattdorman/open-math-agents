import FlankAgreement
import NormalizedInsertionSource

/-! # Geometric sources for the protected fourth flank -/
namespace E107FlankFourSources
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
abbrev changeSign : E107NormalizedInsertion.Substitution 33 := E107FlankAgreement.substitution 4
load_normalized_wedge_data "flank_four_geometry.json" fixed 20 of 33
/-- The retained ordinary rules and formula have the same length. Every orientation atom
of a triple meeting the thirteen old labels occurs in the full lookup table. -/
theorem dimensions : coords.size=20 ∧ rules.length=34636 ∧ formula.length=34636 ∧
    (variables.toList.map Array.size).sum=4316 := by decide +kernel
#print axioms dimensions
end E107FlankFourSources
