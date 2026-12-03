import RaisedResidualGeometry
import RaisedTwoSliceCoordinates
import FriedlandSaturatedCap

/-! The same finite mixed tangent supplies the fractional part of both raised slices,
at every critical width. Only one full-packet test remains at the requested width. -/

namespace FriedlandRaisedBand

open Arxiv.«0805.3777» FriedlandPeriodCore
open FriedlandRaisedResidual (Full Partial)
open FriedlandRaisedTwo (C R H K S D M J critical cutoff coordinates)

set_option maxRecDepth 40000

abbrev FullAt (b d : ℕ) := Full (K b d) (H b d)
abbrev PartialAt (b d : ℕ) := Partial (K b d) (H b d) (J b d) (M b d)

set_option maxHeartbeats 6000000 in
private theorem initial : ∀ i : Fin 438, ∀ l : Fin 3, 1 ≤ l.val → critical i.val l.val →
    H i.val l.val < 10 →
    FriedlandRaisedResidual.Start (K i.val l.val) (H i.val l.val) (J i.val l.val) (M i.val l.val) := by
  decide

/-- The fractional spanning packet is unconditional at either of the first two offsets.
Both sets of starting cases and every two-period extension use actual tangents. -/
theorem fraction (b d : ℕ) (levels : d=1 ∨ d=2) (ok : critical b d) : PartialAt b d := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases small : H b d < 10
    · have bound:=(FriedlandRaisedTwo.initial_height b d levels ok).mp small
      have window : cutoff d ≤ 198 := by unfold cutoff;split <;> decide
      have short : b < 438 := by omega
      have pos : 1 ≤ d := by rcases levels with rfl|rfl <;> decide
      have tiny : d < 3 := by rcases levels with rfl|rfl <;> decide
      exact FriedlandRaisedResidual.seed _ _ _ _ (initial ⟨b,short⟩ ⟨d,tiny⟩ pos ok small)
    · obtain ⟨prev,back,shift⟩ := FriedlandRaisedTwo.predecessor b d levels ok (by omega)
      have prior := ih (b-240) (by omega) prev
      have geom := coordinates (b-240) d levels prev
      have large := geom.seedRange.1
      have size := geom.partialThird
      have baseBound : 195 ≤ cutoff d := by unfold cutoff;split <;> decide
      have initialB : 195 ≤ b-240 := baseBound.trans prev
      have depth : 48 ≤ J (b-240) d := by rw [size]; dsimp only [S]; omega
      have marks := geom.active
      have room : M (b-240) d ≤ FriedlandRaisedResidual.Z (K (b-240) d) (H (b-240) d) := by
        change M (b-240) d ≤ 215*H (b-240) d+9*K (b-240) d-8
        rw [← geom.rankLine]
        exact Nat.sub_le _ _
      have advanced := FriedlandRaisedResidual.step FriedlandSaturatedCap.verified _ _ _ _
        large depth (by omega) room geom.capBalance prior
      rw [← shift.height, ← shift.partialThird, ← shift.partialMarks, ← shift.seed, back] at advanced
      exact advanced

/-- One sharp full packet at the specified (K,h) certifies the predicted generic rank.
All remaining geometry in this implication has been discharged for the two-slice band. -/
theorem rank_of_full (b d : ℕ) (levels : d=1 ∨ d=2) (ok : critical b d)
    (full : FullAt b d) : IsGenericRank [10,b,C b d] (R b d) := by
  have c:=coordinates b d levels ok
  have w : FriedlandRaisedResidual.B (K b d) (H b d) = b := c.width.symm
  have z : FriedlandRaisedResidual.Z (K b d) (H b d) = R b d := c.rankLine.symm
  have axes : FriedlandRaisedResidual.S (K b d) (H b d)=S b := by
    change 24*H b d+K b d+8=b+8;rw [← c.width]
  have normal : FriedlandRaisedResidual.D (K b d) (H b d)=D b d := by
    rw [c.priceGap]
    change 25*H b d+K b d+8=b+8+H b d
    have eq:=c.width
    omega
  have cost : M b d+8*FriedlandRaisedResidual.D (K b d) (H b d) =
      FriedlandRaisedResidual.Z (K b d) (H b d) := by rw [normal,z,Nat.add_comm];exact c.full.2
  have made:=FriedlandRaisedResidual.assemble _ _ _ _ cost full (fraction b d levels ok)
  rw [w,z,axes, Nat.add_comm (J b d) _, c.full.1] at made
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) c.ordered.1 c.ordered.2 rfl
    (CriticalAugmented.zero_iff_spans.mp made)

end FriedlandRaisedBand

#print axioms FriedlandRaisedBand.fraction
#print axioms FriedlandRaisedBand.rank_of_full
