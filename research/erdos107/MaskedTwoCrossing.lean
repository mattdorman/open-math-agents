import ThreeCrossingInsertion

/-! # At most two crossings outside the eleven exempt pairs

The comparison block omits the eleven designated differences. The two-level
counter sees the remaining differences, in the original sorted order.
The orientation valuation retains both anchor signs at every pair. -/

namespace E107MaskedTwoCrossing
open Finset
open E107SingleCrossingCounter (PairIndex differenceIndex bounded)
open E107TwoCrossingCounter (secondIndex)
open E107ThreeCrossingCounter (comparisonRows counted tally extend)
open E107ZeroCrossing (Label Ordinary Above Below Wing Extra)
open E107OneCrossing (crossings)
open E107TwoCrossingInsertion (RegularMixed)
open E107SingleCrossingInsertion (values Grid gridCheck)
open E107NormalizedInsertion (actual)
open E107UnqueriedCrossingPairs (exceptionPairs)
open E107ManyWedgeCertificate (Atoms)
open E107MutationSaturation (Point)
open E107InsertionFormulaMatch (sameRows)
open private E107ThreeCrossingCounter.at_difference E107ThreeCrossingCounter.at_second
  E107ThreeCrossingCounter.tally_add from ThreeCrossingCounter

def assumptions : Sat.Fmla :=
  (List.finRange 221).flatMap comparisonRows ++
    (List.finRange 221).flatMap E107TwoCrossingCounter.counterRows

theorem dimensions : ((List.finRange 221).flatMap comparisonRows).length = 851 ∧
    ((List.finRange 221).flatMap E107TwoCrossingCounter.counterRows).length = 1097 ∧
    assumptions.length = 1948 ∧ secondIndex 219 + 1 = 4977 := by
  have first := E107ThreeCrossingCounter.dimensions.1
  have second := E107TwoCrossingCounter.dimensions.2.1
  exact ⟨first, second, by rw [assumptions, List.length_append, first, second],
    E107TwoCrossingCounter.dimensions.2.2.2⟩

/-- Only the overflow clause differs from the first two levels of the
three-level counter. -/
private theorem shared_or_overflow (i : PairIndex) {c : Sat.Clause}
    (h : c ∈ E107TwoCrossingCounter.counterRows i) :
    c ∈ E107ThreeCrossingCounter.counterRows i ∨
      (0 < i.val ∧ c = [.neg (secondIndex (i.val-1)), .neg (differenceIndex i.val)]) := by
  rcases (List.mem_append.mp h).imp_left List.mem_append.mp with (h|h)|h
  · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ h))
  · split at h
    · rename_i mid
      left
      apply List.mem_append_left
      apply List.mem_append_right
      rw [if_pos mid]
      exact List.mem_append_left _ h
    · cases h
  · split at h
    · exact Or.inr ⟨‹0 < i.val›, List.mem_singleton.mp h⟩
    · cases h

theorem extend_satisfies (v : Sat.Valuation) (few : (counted v).card ≤ 2) :
    (extend v).satisfies_fmla assumptions := by
  have larger := E107ThreeCrossingCounter.extend_satisfies v (few.trans (by decide : 2 ≤ 3))
  constructor
  intro c hc
  rcases List.mem_append.mp hc with comparison|counter
  · exact larger.prop c (List.mem_append_left _ comparison)
  · obtain ⟨i, _, row⟩ := List.mem_flatMap.mp counter
    rcases shared_or_overflow i row with shared|⟨pos, rfl⟩
    · exact larger.prop c (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, shared⟩))
    · have prev : i.val-1 < 220 := by omega
      simp only [Sat.Valuation.satisfies, Sat.Valuation.neg,
        E107ThreeCrossingCounter.at_second v _ prev, E107ThreeCrossingCounter.at_difference]
      intro prior current
      have total : tally v i.val ≤ (counted v).card := card_le_card (filter_subset _ _)
      rw [E107ThreeCrossingCounter.tally_add v i pos current] at total
      omega

theorem physical_extension {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p)
    (few : (crossings p \ exceptionPairs).card ≤ 2) :
    (extend (values vars (actual p))).satisfies_fmla assumptions :=
  extend_satisfies _ ((E107ThreeCrossingInsertion.counted_card grid p regular hi lo).trans_le few)

/-- A refutation with the masked two-crossing suffix proves any conclusion
whose negation supplies the physical geometric clauses. -/
theorem force_any_checked {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matched : sameRows full (geometry.and assumptions) = true) (grid : gridCheck vars = true)
    (bound : bounded geometry = true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (few : (crossings p \ exceptionPairs).card ≤ 2)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  let v := values vars (actual p)
  have regular : RegularMixed p := fun r z wr ez => gp 0 r z
    (by rintro rfl; exact (by decide : ¬Wing 0) wr)
    (by rintro rfl; exact (by decide : ¬Extra 0) ez)
    (by rintro rfl; have := wr.2; unfold Extra at ez; omega)
  apply E107InsertionFormulaMatch.refutation_from_match matched refutation (extend v)
  constructor
  intro c hc
  rcases List.mem_append.mp hc with geo|aux
  · exact (E107SingleObserverCounter.preserve_bounded bound
      (fun i hi => (E107ThreeCrossingCounter.original_value v hi).symm) (source absent)).prop c geo
  · exact (physical_extension (E107SingleCrossingInsertion.grid_of_check grid) p regular hi lo few).prop c aux

#print axioms dimensions
#print axioms extend_satisfies
#print axioms physical_extension
#print axioms force_any_checked

end E107MaskedTwoCrossing
