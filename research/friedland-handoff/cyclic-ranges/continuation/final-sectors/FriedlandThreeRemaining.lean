import FriedlandSeventySolved
import FriedlandSeventyOneMixed
import FriedlandTwentyThreeMixed
import FriedlandNinetyFiveMixed

/-! Combining the three mixed-block inductions with the preceding 117 classes. -/

namespace FriedlandCompleteLine

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)

/-- The new inductions all use exactly the same finite augmented tangent. -/
theorem critical_of_cap (cap : FriedlandSeventyOneMixed.Cap) (b : ℕ) (critical : 193 ≤ b) :
    IsGenericRank [10,b,third b] (price b) := by
  by_cases s23 : b % 120 = 23
  · exact FriedlandTwentyThree.all_class23 cap b critical s23
  by_cases s71 : b % 120 = 71
  · exact FriedlandSeventyOneMixed.all_class71 cap b critical s71
  by_cases s95 : b % 120 = 95
  · exact FriedlandNinetyFiveMixed.all_class95 cap b critical s95
  exact FriedlandSeventySolved.exact_117_classes b critical ⟨s23,s71,s95⟩

end FriedlandCompleteLine

#print axioms FriedlandCompleteLine.critical_of_cap
