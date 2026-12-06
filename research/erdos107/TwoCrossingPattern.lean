import OneOldColumn
import OneCrossingProfiles

/-! # The two crossings that remain after excluding a single active observer

A crossing by the first swapped flank and another crossing with a
different old endpoint account for both incidences when the total is
at most two. Nesting at the swapped pair rules out the second swapped
flank as the remaining flank.
-/
namespace E107TwoCrossingPattern
open Finset E107OneCrossing E107OneOldColumn E107ZeroCrossing
open E107MutationSaturation (Point orient)
open scoped Classical

theorem distinct_old_ends {p : Label → Point} (first : ∃ z, Extra z ∧ Crosses p 4 z)
    (many : ¬OneColumn p) :
    ∃ z w r, Extra z ∧ Extra w ∧ Wing r ∧ z≠w ∧ Crosses p 4 z ∧ Crosses p r w := by
  classical
  obtain ⟨z,ez,hit⟩ := first
  by_contra! h
  apply many
  refine ⟨z,ez,?_⟩
  intro r w wr ew wz cross
  exact h z w r ez ew wr wz.symm hit cross

theorem exact_pair {p : Label → Point} (high : Above p) (low : Below p) (orders : FlankOrders p)
    (first : ∃ z, Extra z ∧ Crosses p 4 z) (many : ¬OneColumn p) (two : (crossings p).card≤2) :
    ∃ z w r, Extra z ∧ Extra w ∧ Wing r ∧ z≠w ∧ r≠5 ∧
      crossings p = {(4,z),(r,w)} := by
  classical
  obtain ⟨z,w,r,ez,ew,wr,zw,a,b⟩ := distinct_old_ends first many
  have ne : ((4:Label),z) ≠ (r,w) := fun eq=>zw (congrArg Prod.snd eq)
  have sub : ({(4,z),(r,w)} : Finset (Label × Label)) ⊆ crossings p := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_crossings.mpr ⟨by decide,ez,a⟩,mem_crossings.mpr ⟨wr,ew,b⟩⟩
  have same : ({(4,z),(r,w)} : Finset (Label × Label)) = crossings p :=
    eq_of_subset_of_card_le sub (by simpa only [card_pair ne] using two)
  have impossible : r≠5 := by
    rintro rfl
    have fwd := (orders 4 5 (by decide) (by decide)).1 (by decide)
    have rev := (orders 5 4 (by decide) (by decide)).2 (by decide)
    have reversed : orient (p 1) (p 4) (p 5)<0 := by
      have sw : orient (p 1) (p 4) (p 5) = -orient (p 1) (p 5) (p 4) := by unfold orient;ring
      exact sw.trans_lt (neg_neg_of_pos rev)
    have another := inverted_crossings_nested (high 4 (by decide)) (high 5 (by decide)) (low w ew) fwd reversed b
    have member : ((4:Label),w)∈crossings p := mem_crossings.mpr ⟨by decide,ew,another⟩
    rw [←same,mem_insert,mem_singleton] at member
    rcases member with l|r
    · exact zw (congrArg Prod.snd l).symm
    · exact (by decide : (4:Label)≠5) (congrArg Prod.fst r)
  exact ⟨z,w,r,ez,ew,wr,zw,impossible,same.symm⟩

#print axioms distinct_old_ends
#print axioms exact_pair
end E107TwoCrossingPattern
