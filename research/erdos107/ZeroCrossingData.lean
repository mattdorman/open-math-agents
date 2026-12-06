import NormalizedInsertionSource
import ZeroAnchorSubstitution

/-! # Twenty fixed labels and thirteen freely placed old points -/
namespace E107ZeroCrossingSources
abbrev Label := Fin 33
abbrev base := 20
abbrev changeSign : E107NormalizedInsertion.Substitution 33 := E107ZeroAnchor.substitution base true

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false in
load_normalized_wedge_data "zero_crossing_thirteen.json" fixed 20 of 33
/-- Sizes of the fixed part, checked geometric source array and full orientation-atom table. -/
theorem data_size : coords.size=20 ∧ rules.length=23779 ∧ formula.length=23779 ∧
    (variables.toList.map Array.size).sum=4316 := by decide +kernel

#print axioms data_size
end E107ZeroCrossingSources
