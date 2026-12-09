import FriedlandThreeRemaining
import FriedlandCap71
import FriedlandFinalArithmetic

/-! The exact generic complex rank on the whole critical two-fifths line
with first tensor dimension ten. -/

namespace FriedlandCompleteLine

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)

/-- Every critical middle width on the rounded two-fifths line attains the
dimension lower bound. The third dimension is floor(43(b+8)/5). -/
theorem critical (b : ℕ) (hb : 193 ≤ b) :
    IsGenericRank [10,b,third b] (price b) :=
  critical_of_cap FriedlandCap71.verified b hb

/-- An equivalent formula using just the middle width and its residue. -/
theorem explicit_rank (b : ℕ) (hb : 193 ≤ b) :
    IsGenericRank [10,b,third b] (closedRank b) := by
  rw [← count_eq b hb]
  exact critical b hb

/-- Adding 120 middle coordinates adds 1032 third coordinates and exactly
1075 to the generic rank. -/
theorem period (b : ℕ) (hb : 193 ≤ b) :
    IsGenericRank [10,b+120,third b+1032] (price b+1075) := by
  have shifted : third (b+120)=third b+1032 := by unfold FriedlandTwoFifths.third; omega
  rw [← shifted, ← count_period b hb]
  exact critical _ (by omega)

/-- The same rank holds throughout the portion of each dimension-count
plateau below the proved third width. -/
theorem project (b k : ℕ) (hb : 193 ≤ b) (below : k ≤ third b)
    (same : 10*b*k ⌈/⌉ (10+b+k-2) = price b) :
    IsGenericRank [10,b,k] (price b) :=
  FriedlandPeriodCore.CriticalHigher.generic_rank_project below (by omega) same (critical b hb)

example : IsGenericRank [10,791,6871] 7086 := critical 791 (by decide)
example : IsGenericRank [10,815,7077] 7301 := critical 815 (by decide)
example : IsGenericRank [10,863,7490] 7731 := critical 863 (by decide)

end FriedlandCompleteLine

#print axioms FriedlandCompleteLine.critical
#print axioms FriedlandCompleteLine.explicit_rank
#print axioms FriedlandCompleteLine.period
#print axioms FriedlandCompleteLine.project
