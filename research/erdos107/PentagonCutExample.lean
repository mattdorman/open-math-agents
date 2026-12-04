import PentagonCut

/-! # A ten-label obstruction at the middle edge of a rooted four-cup

The sixteen integer points include both edge endpoints, four replacement
vertices with exactly one adjacent angular interchange, and ten stationary
points on the old side. All ten are in the attachment sector of the
four-cup and reverse their order at its middle edge.
-/

namespace E107PentagonCutExample
open Finset E107AdjacentHull E107EdgeChainChart
open E107ChainForcing (Angular)

def a : Point := (0,0)
def c : Point := (-16384,-2048)
def p : Fin 4 → Point := ![(4096,-12288),(8192,-16384),(12288,-12288),(16384,0)]
def y : Fin 10 → Point :=
  ![(10240,8192),(10224,10240),(10206,12288),(10211,14336),(10197,16384),
    (10185,18432),(10278,20480),(10264,22528),(10252,24576),(10242,26624)]
def swap : Fin 4 → Fin 4 := ![1,0,2,3]
def left : Finset Point := {a,c,p 0,p 1}
def right : Finset Point := {p 2,p 3}
def old : Finset Point := points y
def roots := left ∪ right
def drawing := roots ∪ old

private instance (S : Finset Point) : Decidable (E107AdjacentHull.Poly S) :=
  inferInstanceAs (Decidable (∀ x ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, 0 ≤ four x b c d))
private instance (S : Finset Point) : Decidable (GP S) :=
  inferInstanceAs (Decidable (∀ x ∈ S, ∀ b ∈ S, ∀ c ∈ S, x ≠ b → x ≠ c → b ≠ c → area x b c ≠ 0))

set_option maxRecDepth 20000 in
theorem position : GP drawing ∧ drawing.card = 16 ∧ old.card = 10 ∧
    Angular a p ∧ Angular c (p ∘ swap) ∧ (∀ i, 0 < area a c (p i)) ∧
    (∀ i j k, i<j → j<k → 0 < area (p i) (p j) (p k)) ∧
    (∀ k, area a c (y k)<0 ∧ 0<area (y k) a (p 0) ∧ 0<area (y k) (p 2) (p 3)) ∧
    Angular (p 1) y ∧ (∀ i j, i<j → area (p 2) (y i) (y j)<0) := by decide +kernel

private def TripleObstruction (w : Point) (T : Finset Point) : Prop :=
  ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, four w i j k < 0

private instance (w : Point) (T : Finset Point) : Decidable (TripleObstruction w T) :=
  inferInstanceAs (Decidable (∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, four w i j k < 0))

set_option maxRecDepth 30000 in
private theorem left_tests : ∀ w ∈ left, ∀ T ∈ old.powersetCard 4, TripleObstruction w T := by decide +kernel

set_option maxRecDepth 30000 in
private theorem right_tests : ∀ w ∈ right, ∀ T ∈ old.powersetCard 5, TripleObstruction w T := by decide +kernel

set_option maxRecDepth 30000 in
private theorem side_tests : ∀ T ∈ old.powersetCard 7, ¬E107AdjacentHull.Poly T := by decide +kernel

set_option maxRecDepth 30000 in
private theorem mixed_tests : ∀ u ∈ left, ∀ v ∈ right, ∀ i ∈ old, ∀ j ∈ old, i≠j → four u v i j < 0 := by
  decide +kernel

private theorem cap {S : Finset Point} {w : Point} {n : ℕ} (wm : w ∈ S) (poly : E107AdjacentHull.Poly S)
    (test : ∀ T ∈ old.powersetCard n, TripleObstruction w T) : (S ∩ old).card < n := by
  by_contra! many
  obtain ⟨T,inside,ct⟩ := (S ∩ old).exists_subset_card_eq many
  obtain ⟨i,hi,j,hj,k,hk,bad⟩ := test T (mem_powersetCard.mpr ⟨inside.trans inter_subset_right,ct⟩)
  exact bad.not_ge (poly w wm i (mem_inter.mp (inside hi)).1 j (mem_inter.mp (inside hj)).1
    k (mem_inter.mp (inside hk)).1)

private theorem card_split {S : Finset Point} (sub : S ⊆ drawing) :
    S.card ≤ (S ∩ left).card + (S ∩ right).card + (S ∩ old).card := by
  have cover : S ⊆ (S ∩ left) ∪ (S ∩ right) ∪ (S ∩ old) := by
    intro v hv
    rcases (show (v ∈ left ∨ v ∈ right) ∨ v ∈ old by simpa only [drawing,roots,mem_union] using sub hv) with (l|r)|o
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,l⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv,r⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,o⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

/-- No seven of the sixteen points form a convex polygon. -/
theorem ten_can_fail {S : Finset Point} (sub : S ⊆ drawing) (seven : S.card=7) : ¬E107AdjacentHull.Poly S := by
  intro poly
  have split := card_split sub
  have rbound : (S ∩ right).card ≤ 2 :=
    (card_le_card (show S ∩ right ⊆ right from inter_subset_right)).trans (by decide +kernel)
  have lbound : (S ∩ left).card ≤ 3 := by
    by_contra! large
    have eq : S ∩ left = left := eq_of_subset_of_card_le inter_subset_right
      (calc left.card = 4 := by decide +kernel
            _ ≤ _ := large)
    have all : left ⊆ S := fun x hx => (mem_inter.mp (eq.symm ▸ hx : x ∈ S ∩ left)).1
    have bad : four a c (p 0) (p 1)<0 := by decide +kernel
    exact bad.not_ge (poly a (all (by decide +kernel)) c (all (by decide +kernel)) (p 0) (all (by decide +kernel)) (p 1) (all (by decide +kernel)))
  have many : 2 ≤ (S ∩ old).card := by omega
  by_cases ln : (S ∩ left).Nonempty
  · obtain ⟨u,hu⟩ := ln
    have small := cap (mem_inter.mp hu).1 poly (left_tests _ (mem_inter.mp hu).2)
    by_cases rn : (S ∩ right).Nonempty
    · obtain ⟨v,hv⟩ := rn
      obtain ⟨T,inside,ct⟩ := (S ∩ old).exists_subset_card_eq many
      obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ct
      have hi := mem_inter.mp (inside (mem_insert_self i _))
      have hj := mem_inter.mp (inside (mem_insert_of_mem (mem_singleton_self j)))
      have bad := mixed_tests _ (mem_inter.mp hu).2 _ (mem_inter.mp hv).2 _ hi.2 _ hj.2 ij
      exact bad.not_ge (poly u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 i hi.1 j hj.1)
    · rw [not_nonempty_iff_eq_empty.mp rn,card_empty] at split; omega
  · rw [not_nonempty_iff_eq_empty.mp ln,card_empty] at split
    by_cases rn : (S ∩ right).Nonempty
    · obtain ⟨v,hv⟩ := rn
      have small := cap (mem_inter.mp hv).1 poly (right_tests _ (mem_inter.mp hv).2)
      omega
    · have inside : S ⊆ old := by
        intro u hu
        rcases (show (u ∈ left ∨ u ∈ right) ∨ u ∈ old by simpa only [drawing,roots,mem_union] using sub hu) with (l|r)|h
        · exact (ln ⟨u,mem_inter.mpr ⟨hu,l⟩⟩).elim
        · exact (rn ⟨u,mem_inter.mpr ⟨hu,r⟩⟩).elim
        · exact h
      exact side_tests S (mem_powersetCard.mpr ⟨inside,seven⟩) poly

#print axioms position
#print axioms ten_can_fail
end E107PentagonCutExample
