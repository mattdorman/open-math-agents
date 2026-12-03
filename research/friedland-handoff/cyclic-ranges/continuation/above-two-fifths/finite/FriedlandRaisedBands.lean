import FriedlandRaisedBandTable
import FriedlandRaisedOneFinite
import Friedland578

/-! Unconditional finite rank bands for eight integer lifts of the two-fifths line. -/

namespace FriedlandRaisedFinite
open Arxiv.«0805.3777»

/-- Each shift d from 1 through 8 has a continuous interval of middle widths. -/
theorem band (b d : ℕ) (pos : 1 ≤ d) (near : d ≤ 8) (cut : b ≤ bound d) :
    IsGenericRank [10,b,n b d] (predicted b (n b d)) :=
  bands_of_first_gap Friedland578.rank b d pos near cut

theorem first_lift (b : ℕ) (hi : b ≤ 697) :
    IsGenericRank [10,b,n b 1] (predicted b (n b 1)) :=
  band b 1 (by decide) (by decide) hi

theorem first_lift_critical (b : ℕ) (lo : 195 ≤ b) (hi : b ≤ 697) :
    IsGenericRank [10,b,n b 1] (count b (n b 1)) := by
  have crit:=(one_critical_iff b).mpr lo
  simpa only [predicted,if_neg (by omega : ¬(10-1)*(b-1)<n b 1)] using first_lift b hi

/-- The common all-width interval for the eight lifted lines. -/
theorem eight_lifts (b d : ℕ) (pos : 1 ≤ d) (near : d ≤ 8) (cut : b ≤ 582) :
    IsGenericRank [10,b,n b d] (predicted b (n b d)) := by
  apply band b d pos near
  interval_cases d <;> (dsimp [bound];omega)

/-- The first lifted rank is certified at an additional 485 of the next 502 widths. -/
theorem selected_through_1199 (b : ℕ) (hi : b ≤ 1199) (ok : b ∉ remaining) :
    IsGenericRank [10,b,n b 1] (predicted b (n b 1)) :=
  first_lift_seed_table Friedland578.rank b hi ok

/-- Every first-lift rank in the published initial critical band now has a proof. -/
example : IsGenericRank [10,698-1,n (698-1) 1] (count (698-1) (n (698-1) 1)) :=
  first_lift_critical 697 (by decide) (by decide)

end FriedlandRaisedFinite

#print axioms FriedlandRaisedFinite.band
#print axioms FriedlandRaisedFinite.first_lift_critical
#print axioms FriedlandRaisedFinite.eight_lifts
#print axioms FriedlandRaisedFinite.selected_through_1199
