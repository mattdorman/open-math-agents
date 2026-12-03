import FriedlandBandClosure
import RaisedFlexibleFull
import RaisedFourAnalytic
import FriedlandFiniteJ7A1Cap
import FriedlandFiniteD2J7A1Cap
import RaisedTwoSliceUnbalanced

/-! Generic complex tensor rank on three consecutive third dimensions above
the two-fifths boundary with first dimension ten. -/

namespace FriedlandThreeSliceBand

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open FriedlandRaisedTwo (C R critical)

/-- The two finite binary caps, together with the geometric caps, close
the full marked packet at every height of each required intercept. -/
theorem packets : FriedlandBandClosure.Packets := by
  have witnesses:=FriedlandMixedSplit.two_witnesses
    FriedlandFiniteJ7A1Cap.verified FriedlandFiniteD2J7A1Cap.verified
  intro k h low high
  exact FriedlandFinitePacking.all_six witnesses.1 witnesses.2 FriedlandMixedSplit.all_four
    k h low (by omega)

/-- Every critical width at one additional slice attains the dimension count. -/
theorem first (b : ℕ) (hb : 195 ≤ b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) :=
  FriedlandBandClosure.first_of_packets packets b hb

/-- Every critical width at two additional slices also attains the count. -/
theorem second (b : ℕ) (hb : 198 ≤ b) :
    IsGenericRank [10,b,third b+2] (predicted b 2) :=
  FriedlandBandClosure.second_of_packets packets first b hb

/-- On every one of the three consecutive third widths, the generic rank
equals the dimension count whenever the format is in Friedland’s critical range. -/
theorem band (b c : ℕ) (order : 10 ≤ b) (lower : third b ≤ c)
    (upper : c ≤ third b+2) (within : c ≤ 9*(b-1)) :
    IsGenericRank [10,b,c] (10*b*c ⌈/⌉ (10+b+c-2)) := by
  rcases (show c=third b ∨ c=third b+1 ∨ c=third b+2 by omega) with z|one|two
  · rw [z] at within ⊢
    exact FriedlandCompleteLine.critical _ ((FriedlandTwoFifths.critical_range _ order).mp within)
  · rw [one] at within ⊢
    exact first _ ((FriedlandRaisedTwo.critical_domain b 1 (Or.inl rfl) order).mp within)
  · rw [two] at within ⊢
    exact second _ ((FriedlandRaisedTwo.critical_domain b 2 (Or.inr rfl) order).mp within)

/-- Below each new critical cutoff, the previously known unbalanced theorem
gives the rank. This includes every middle width at both raised offsets. -/
theorem all_raised_widths (b d : ℕ) (level : d=1 ∨ d=2) :
    IsGenericRank [10,b,C b d]
      (if b < FriedlandRaisedTwo.cutoff d then min (C b d) (10*b) else R b d) := by
  apply FriedlandRaisedTwo.all_widths_of_critical _ b d level
  intro m l choice ok
  rcases choice with h|h <;> subst l
  · exact first _ ok
  · exact second _ ok

example : IsGenericRank [10,4825,41564] 43224 := first 4825 (by decide)
example : IsGenericRank [10,4825,41565] 43225 := second 4825 (by decide)

end FriedlandThreeSliceBand

#print axioms FriedlandThreeSliceBand.packets
#print axioms FriedlandThreeSliceBand.first
#print axioms FriedlandThreeSliceBand.second
#print axioms FriedlandThreeSliceBand.band
#print axioms FriedlandThreeSliceBand.all_raised_widths
