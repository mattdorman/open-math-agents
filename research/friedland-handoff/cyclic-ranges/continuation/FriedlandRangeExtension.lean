import FriedlandFiveTops
import Batteries.Tactic.OpenPrivate

/-! Extending the previously proved intervals on the rational two-fifths line. -/

namespace FriedlandCyclicRanges

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)
open private height cap sideConditions material rank_from_material from_top from FriedlandCyclicRanges

private abbrev roundedException (b : ℕ) : Prop := b=670 ∨ b=671 ∨ b=695

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem rounded_extension_table : ∀ j : Fin 73,
    let b:=670+j.val
    roundedException b ∨ (sideConditions b (third b) ∧ material b (third b)) := by
  unfold roundedException sideConditions material CriticalRationalPackets.Fits
  decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem top_extension_table : ∀ j : Fin 12,
    let b:=525+j.val
    b ≤ third b ∧ third b ≤ cap b ∧ sideConditions b (cap b) ∧ material b (cap b) := by
  unfold cap FriedlandNeighborEndpoints.top sideConditions material CriticalRationalPackets.Fits
  decide

/-- Three independently checkable endpoints close the interval on the rounded line. -/
theorem rounded_to_742
    (at670 : IsGenericRank [10,670,5830] 6002) (at671 : IsGenericRank [10,671,5839] 6011)
    (at695 : IsGenericRank [10,695,6045] 6226) (b : ℕ) (lo : 193≤b) (hi : b≤742) :
    IsGenericRank [10,b,third b] (price b) := by
  by_cases old : b≤669
  · exact rounded_193_669 b lo old
  have entry:=rounded_extension_table ⟨b-670,by omega⟩
  dsimp only at entry
  rw [show 670+(b-670)=b by omega] at entry
  rcases entry with gap|⟨sides,budget⟩
  · rcases gap with rfl|rfl|rfl
    · exact at670
    · exact at671
    · exact at695
  · exact rank_from_material sides budget

/-- Five consecutive cyclic endpoints, followed by twelve rows certified by the
packet test, extend every top and every lower third width on the same plateau. -/
theorem top_to_536
    (at520 : IsGenericRank [10,520,4547] 4659) (at521 : IsGenericRank [10,521,4556] 4668)
    (at522 : IsGenericRank [10,522,4565] 4677) (at523 : IsGenericRank [10,523,4574] 4686)
    (at524 : IsGenericRank [10,524,4583] 4695) (b : ℕ) (lo : 193≤b) (hi : b≤536) : Plateau b := by
  by_cases old : b≤519
  · exact plateaus_193_519 b lo old
  rcases (show b=520 ∨ b=521 ∨ b=522 ∨ b=523 ∨ b=524 ∨ 525≤b by omega) with
    rfl|rfl|rfl|rfl|rfl|tailWidth
  · exact from_top (by decide) (by decide) at520
  · exact from_top (by decide) (by decide) at521
  · exact from_top (by decide) (by decide) at522
  · exact from_top (by decide) (by decide) at523
  · exact from_top (by decide) (by decide) at524
  · have entry:=top_extension_table ⟨b-525,by omega⟩
    dsimp only at entry
    rw [show 525+(b-525)=b by omega] at entry
    exact from_top entry.1 entry.2.1 (rank_from_material entry.2.2.1 entry.2.2.2)

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.rounded_to_742
#print axioms FriedlandCyclicRanges.top_to_536
