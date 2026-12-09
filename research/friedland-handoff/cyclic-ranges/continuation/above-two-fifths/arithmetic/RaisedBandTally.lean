import RaisedBandProfile
import RaisedSeedCoordinates

/-! Finite residue counts for the first raised ray and its exact vertical bands. -/

namespace FriedlandRaised

abbrev bonusPeriods (s : ℕ) :=
  if origin s≤lastBonus s then (lastBonus s-origin s)/120+1 else 0

/-- The extra plateau stays one slice longer exactly over this many initial
critical occurrences of each residue. -/
theorem initial_band_bonus (s n : ℕ) (small : s<120) :
    band (origin s+120*n)=stableBand s+1 ↔ n<bonusPeriods s := by
  have phase : (origin s+120*n)%120=s := by unfold origin;split <;> omega
  unfold band bonusPeriods
  rw [phase]
  by_cases ok : origin s≤lastBonus s
  · rw [if_pos ok]
    split
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
  · have miss : ¬ origin s+120*n≤lastBonus s := by omega
    rw [if_neg ok,if_neg miss,Nat.add_zero]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem tally : ((List.range 120).filter (fun s => decide (highCharge s))).length=11 ∧
    ((List.range 120).filter (fun s => decide (jump s))).length=15 ∧
    ((List.range 120).map bonusPeriods).sum=114 := by decide

theorem largest_stable_band : stableBand 119=9 := by decide

end FriedlandRaised

#print axioms FriedlandRaised.initial_band_bonus
#print axioms FriedlandRaised.tally
#print axioms FriedlandRaised.largest_stable_band
