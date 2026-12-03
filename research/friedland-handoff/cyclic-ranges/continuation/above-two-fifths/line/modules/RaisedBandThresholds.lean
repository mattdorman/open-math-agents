import RaisedBandFraction
import RaisedShortStride
import FriedlandRaisedDouble
import RaisedDonorCoverage

/-! Certified intervals of the two raised levels and the finite middle window
for the six hard phases on the first. -/

namespace FriedlandRaisedBand

open Arxiv.«0805.3777» FriedlandRaisedTwo
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)

private theorem intercept_table : ∀ i : Fin 120, ∀ l : Fin 3, 1 ≤ l.val →
    193≤FriedlandRaisedTwo.seed i.val l.val := by decide

private theorem hard_table : ∀ i : Fin 120, FriedlandAnchorTable.Hard i.val →
    FriedlandRaisedTwo.seed i.val 1 = 193 ∨ FriedlandRaisedTwo.seed i.val 1 = 194 ∨
      FriedlandRaisedTwo.seed i.val 1 = 195 := by decide

theorem hard_intercepts (b : ℕ) (ok : 195≤b) (hard : FriedlandAnchorTable.Hard (b%120)) :
    K b 1=193 ∨ K b 1=194 ∨ K b 1=195 := by
  rw [(coordinates b 1 (Or.inl rfl) ok).residue]
  exact hard_table ⟨b%120,Nat.mod_lt _ (by decide)⟩ hard

/-- Both raised levels attain the dimension count throughout the entire short-height range. -/
theorem height_172 (b d : ℕ) (level : d=1 ∨ d=2) (ok : critical b d) (short : H b d ≤ 172) :
    IsGenericRank [10,b,C b d] (R b d) := by
  have data:=coordinates b d level ok
  have first : 193≤K b d := by
    rw [data.residue]
    exact intercept_table ⟨b%120,Nat.mod_lt _ (by decide)⟩ ⟨d,by omega⟩ (by change 1≤d;omega)
  exact rank_of_full b d level ok (FriedlandRaisedFull.short_stride _ _ first data.seedRange.2 short)

/-- The first 4,150 critical middle widths of T+1, and the first 4,147 of
T+2, follow from the same full and fractional packet proof. -/
theorem through_4344 (b d : ℕ) (level : d=1 ∨ d=2) (ok : critical b d) (bound : b ≤ 4344) :
    IsGenericRank [10,b,C b d] (R b d) := by
  have data:=coordinates b d level ok
  have width:=data.width
  have first : 193≤K b d := by
    rw [data.residue]
    exact intercept_table ⟨b%120,Nat.mod_lt _ (by decide)⟩ ⟨d,by omega⟩ (by change 1≤d;omega)
  exact height_172 b d level ok (by omega)

/-- A single constant-size correction gives all sufficiently large widths at the first offset. -/
theorem eventual_of_correction (cap : FriedlandRaisedDouble.Cap) (b : ℕ) (large : 44100 ≤ b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  by_cases hard : FriedlandAnchorTable.Hard (b%120)
  · have ok : 195≤b := by omega
    have data:=coordinates b 1 (Or.inl rfl) ok
    have width:=data.width
    have top:=data.seedRange.2
    have high : 1827≤H b 1 := by omega
    apply rank_of_full b 1 (Or.inl rfl) ok
    change FriedlandRaisedFull.Full (K b 1) (H b 1)
    rcases hard_intercepts b ok hard with a|a|a
    · rw [a]; exact FriedlandRaisedFull.full_packet _ (by omega)
    · rw [a]; exact FriedlandRaisedDouble.full_packet_194 cap _ (by omega)
    · rw [a]; exact FriedlandRaisedFull.full_packet_195 _ high
  · exact FriedlandRaisedDonors.cofinite_114 b (by omega) hard

end FriedlandRaisedBand

#print axioms FriedlandRaisedBand.hard_intercepts
#print axioms FriedlandRaisedBand.height_172
#print axioms FriedlandRaisedBand.through_4344
#print axioms FriedlandRaisedBand.eventual_of_correction
