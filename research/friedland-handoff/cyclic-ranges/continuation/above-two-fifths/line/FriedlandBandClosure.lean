import RaisedBandThresholds
import FriedlandRaisedAll114
import SecondConditional118

/-! The remaining middle-width congruences on each of the first two raised
lines are discharged by full packets at five fixed intercepts. -/

namespace FriedlandBandClosure

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open FriedlandRaisedTwo (K H coordinates)
open FriedlandSecondAnchors (FirstLayer FinalGap)

abbrev Packets := ∀ k h : ℕ, 193 ≤ k → k ≤ 197 → FriedlandRaisedFull.Full k h

theorem first_of_packets (packets : Packets) (b : ℕ) (critical : 195 ≤ b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  by_cases hard : FriedlandAnchorTable.Hard (b%120)
  · obtain a|a|a := FriedlandRaisedBand.hard_intercepts b critical hard
    all_goals
      apply FriedlandRaisedBand.rank_of_full b 1 (Or.inl rfl) critical
      change FriedlandRaisedFull.Full (K b 1) (H b 1)
      rw [a]
      exact packets _ _ (by decide) (by decide)
  · exact FriedlandRaisedBackfill.all_114 b critical hard

private theorem second_table : ∀ i : Fin 120, FinalGap i.val →
    FriedlandRaisedTwo.seed i.val 2=196 ∨ FriedlandRaisedTwo.seed i.val 2=197 := by decide

theorem second_of_packets (packets : Packets) (first : FirstLayer) (b : ℕ) (critical : 198 ≤ b) :
    IsGenericRank [10,b,third b+2] (predicted b 2) := by
  by_cases low : b ≤ 4344
  · exact FriedlandRaisedBand.through_4344 b 2 (Or.inr rfl) critical low
  by_cases hard : FinalGap (b%120)
  · have coord:=coordinates b 2 (Or.inr rfl) critical
    have two : K b 2=196 ∨ K b 2=197 := by
      rw [coord.residue];exact second_table ⟨b%120,Nat.mod_lt _ (by decide)⟩ hard
    apply FriedlandRaisedBand.rank_of_full b 2 (Or.inr rfl) critical
    change FriedlandRaisedFull.Full (K b 2) (H b 2)
    rcases two with a|a <;> rw [a] <;> exact packets _ _ (by decide) (by decide)
  · exact FriedlandSecondAnchors.RaisedTable.cofinite_118 first b (by omega) hard

end FriedlandBandClosure

#print axioms FriedlandBandClosure.first_of_packets
#print axioms FriedlandBandClosure.second_of_packets
