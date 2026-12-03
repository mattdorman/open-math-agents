import FriedlandRounded742
import FriedlandTo789
import Friedland743

/-! A full 120-width interval and all 597 consecutive rounded middle dimensions. -/

namespace FriedlandCyclicRanges

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)

/-- Every rounded width from the first critical middle dimension through 789. -/
theorem rounded_193_789 (b : ℕ) (lo : 193≤b) (hi : b≤789) :
    IsGenericRank [10,b,third b] (price b) :=
  rounded_to_789 rounded_193_742 Friedland743.rank b lo hi

/-- The interval 670 through 789 contains a checked representative of each
of the 120 middle-width residues in the two-fifths period. -/
theorem checked_period (s : Fin 120) :
    ∃ b : ℕ, 670≤b ∧ b≤789 ∧ b%120=s.val ∧ IsGenericRank [10,b,third b] (price b) := by
  by_cases short : s.val<70
  · exact ⟨720+s.val,by omega,by omega,by omega,
      rounded_193_789 _ (by omega) (by omega)⟩
  · exact ⟨600+s.val,by omega,by omega,by omega,
      rounded_193_789 _ (by omega) (by omega)⟩

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.rounded_193_789
#print axioms FriedlandCyclicRanges.checked_period
