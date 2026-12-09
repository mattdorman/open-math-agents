import FriedlandRangeExtension
import Batteries.Tactic.OpenPrivate

/-! One final cyclic endpoint suffices for the 120-width interval starting at 670. -/

namespace FriedlandCyclicRanges

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)
open private height sideConditions material rank_from_material from FriedlandCyclicRanges

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem last_period_table : ∀ j : Fin 46,
    let b:=744+j.val
    sideConditions b (third b) ∧ material b (third b) := by
  unfold sideConditions material CriticalRationalPackets.Fits
  decide

/-- Every rounded width strictly above the 743 obstruction through 789
is independently covered by the previously proved packet criteria. -/
theorem rounded_744_789 (b : ℕ) (lo : 744≤b) (hi : b≤789) :
    IsGenericRank [10,b,third b] (price b) := by
  have entry:=last_period_table ⟨b-744,by omega⟩
  dsimp only at entry
  rw [show 744+(b-744)=b by omega] at entry
  exact rank_from_material entry.1 entry.2

/-- A single additional cyclic endpoint at 743 joins the next 47 widths. -/
theorem rounded_to_789
    (through742 : ∀ b : ℕ, 193≤b → b≤742 → IsGenericRank [10,b,third b] (price b))
    (at743 : IsGenericRank [10,743,6458] 6656) (b : ℕ) (lo : 193≤b) (hi : b≤789) :
    IsGenericRank [10,b,third b] (price b) := by
  rcases (show b≤742 ∨ b=743 ∨ 744≤b by omega) with old|rfl|tailWidth
  · exact through742 b lo old
  · exact at743
  · exact rounded_744_789 b tailWidth hi

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.rounded_744_789
#print axioms FriedlandCyclicRanges.rounded_to_789
