import FriedlandTwoFifthsPropagation
import FriedlandKnownUnbalanced

/-! Values to the left of the first critical middle width.
The unbalanced-rank and flattening results invoked here are from the
credited, already accepted upstream proof of isGenericRank_of_gt_critical. -/

namespace FriedlandCompleteLine

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)

/-- For b≤49 there are at least 10b third coordinates. A generic flattening
has rank 10b, also the elementary upper bound on tensor rank. -/
theorem small_middle (b : ℕ) (small : b ≤ 49) : IsGenericRank [10,b,third b] (10*b) := by
  have fit : 10*b ≤ third b := by unfold FriedlandTwoFifths.third; omega
  obtain ⟨U,op,den,lower⟩ := Critical.lower3 10 b (third b) (10*b) fit le_rfl
  exact ⟨U,op,den,fun T hT => le_antisymm (Critical.cprank_le_mul T) (lower T hT)⟩

/-- For 50≤b≤192 the unbalanced generic rank equals the number of slices. -/
theorem below_critical (b : ℕ) (left : 50 ≤ b) (right : b ≤ 192) :
    IsGenericRank [10,b,third b] (third b) := by
  have bound : (10-1)*(b-1)<third b := by unfold FriedlandTwoFifths.third; omega
  have fit : third b ≤ 10*b := by unfold FriedlandTwoFifths.third; omega
  simpa only [Nat.min_eq_left fit] using
    (Critical.main (m₁:=10) (m₂:=b) (m₃:=third b) (by decide) (by omega) bound)

end FriedlandCompleteLine

#print axioms FriedlandCompleteLine.small_middle
#print axioms FriedlandCompleteLine.below_critical
