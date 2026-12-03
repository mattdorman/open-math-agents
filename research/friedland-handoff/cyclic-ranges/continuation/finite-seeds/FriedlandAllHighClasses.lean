import FriedlandAffineRemainder
import Friedland1032

/-! The perfect cyclic endpoint b=1032 closes the only finite exception
to the exact 116-class gluing theorem. -/

namespace FriedlandExactSectors

open Arxiv.«0805.3777»

/-- Every critical width outside the four listed residue classes attains
the sharp parameter count, with no lower threshold beyond criticality. -/
theorem all_nonnegative (b : ℕ) (critical : 193 ≤ b)
    (sector : b%120 ≠ 23 ∧ b%120 ≠ 70 ∧ b%120 ≠ 71 ∧ b%120 ≠ 95) :
    IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b) := by
  exact FriedlandAffineRemainder.high_classes_of_center Friedland1032.rank critical
    (by unfold FriedlandPeriod120.lowCharge;tauto)

end FriedlandExactSectors

#print axioms FriedlandExactSectors.all_nonnegative
