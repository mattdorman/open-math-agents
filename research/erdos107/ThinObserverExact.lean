import OldChainCriterion
import ThinObserverSix

/-! # The exact criterion on every restriction of the thirteen old labels

For the fixed 32-point stationary drawing in the zero-crossing example,
a subset of opposite-side labels gives a convex heptagon together with
the seed precisely when it contains a four-cup or four-cap.
-/
namespace E107ThinObserverExample
open Finset E107OldChainCriterion E107OpposedTriples
open E107MutationSaturation (Point orient)
noncomputable section

private theorem selected_positive {q : Fin 3 → Point} (h : 0 < orient (q 0) (q 1) (q 2)) :
    Positive q := by
  intro i j k ij jk
  have no : i=0 := by omega
  have one : j=1 := by omega
  have two : k=2 := by omega
  subst i; subst j; subst k; exact h

private theorem example_conditions : TwoBlocks seed observer 5 := by
  refine ⟨fun j => ordered _ (mem_image_of_mem observer (mem_univ j)),?_,?_,?_,?_,regular,
    old_regular,?_,no_six,no_four_left,no_four_right⟩
  · intro i left j k jk
    have eq : orient (seed i) (observer j) (observer k) =
        orient (observer j) (observer k) (seed i) := by unfold orient; ring
    exact eq.trans_gt (prefix_sign jk i left)
  · intro i right j k jk
    have eq : orient (seed i) (observer j.rev) (observer k.rev) =
        -orient (observer k.rev) (observer j.rev) (seed i) := by unfold orient; ring
    exact eq.trans_gt (neg_pos.mpr (suffix_sign (Fin.rev_lt_rev.mpr jk) i right))
  · let e := OrderEmbedding.ofStrictMono leftLabels (by decide +kernel)
    have low : ∀ i, (leftLabels i).val < 5 := by decide +kernel
    have pos : 0 < zturn (seedLabel (leftLabels 0)) (seedLabel (leftLabels 1))
        (seedLabel (leftLabels 2)) := by decide +kernel
    refine ⟨e,low,selected_positive ?_⟩
    change 0 < orient (realPoint _) (realPoint _) (realPoint _)
    rw [cast_turn]; exact_mod_cast pos
  · let e := OrderEmbedding.ofStrictMono rightLabels (by decide +kernel)
    have high : ∀ i, 5 ≤ (rightLabels i).val := by decide +kernel
    have pos : 0 < zturn (seedLabel (rightLabels 0)) (seedLabel (rightLabels 1))
        (seedLabel (rightLabels 2)) := by decide +kernel
    refine ⟨e,high,selected_positive ?_⟩
    change 0 < orient (realPoint _) (realPoint _) (realPoint _)
    rw [cast_turn]; exact_mod_cast pos
  · rintro ⟨H,sub,seven,ind⟩
    exact six_can_fail (sub.trans contains_seed) seven ind

/-- One statement classifies all 8192 subsets of the thirteen indexed
observers using their four-point chains. -/
theorem all_observer_subsets (A : Finset Old) :
    HasSeven (A.image observer ∪ univ.image seed) ↔ HasFourChain observer A :=
  seven_iff_four example_conditions A

#print axioms all_observer_subsets
end
end E107ThinObserverExample
