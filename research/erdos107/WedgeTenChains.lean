import WedgeTenData
import OldChainCriterion

/-! # Three old classes fill a heptagon in a concentrated wedge

All choices of two first-class, one middle-class and one last-class
observer form a four-cap. They join the same positive triple of the
remaining sixteen flank vertices. Eleven observers force the quotas.
-/
namespace E107WedgeTen
open Finset E107OldChainCriterion
open E107MutationSaturation (Point orient convex_of_order)
open scoped Classical

def first (i : Fin 4) : I := ⟨19+i.val,by omega⟩
def middle (i : Fin 3) : I := ⟨23+i.val,by omega⟩
def last (i : Fin 6) : I := ⟨26+i.val,by omega⟩

def firstClass : Finset I := univ.image first
def middleClass : Finset I := univ.image middle
def lastClass : Finset I := univ.image last
def allOld := firstClass ∪ middleClass ∪ lastClass
def seedLabels : Finset I := univ.filter fun i=>i.val<19
def Qualifies (A : Finset I) := ∃ i j : Fin 4, i < j ∧ first i∈A ∧ first j∈A ∧
  ∃ k : Fin 3, middle k∈A ∧ ∃ l : Fin 6,last l∈A

def chosen (i j : Fin 4) (k : Fin 3) (l : Fin 6) : Fin 7 → I :=
  ![2,3,5,last l,middle k,first j,first i]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem positive_data : ∀ (i j : Fin 4),i<j → ∀ (k:Fin 3) (l:Fin 6),
    ∀ a b c : Fin 7,a<b → b<c →
      0 < turn (chosen i j k l a) (chosen i j k l b) (chosen i j k l c) := by decide +kernel

theorem first_with_flanks {i j : Fin 4} (ij : i < j) (k : Fin 3) (l : Fin 6) :
    ConvexIndependent ℝ (pt ∘ chosen i j k l) := by
  apply convex_of_order
  intro a b c ab bc
  change 0<orient (pt _) (pt _) (pt _)
  rw [cast_turn]; exact_mod_cast positive_data i j ij k l a b c ab bc

/-- A witness uses exactly the four selected observers and seed labels 2,3,5. -/
theorem quota_gives_stationary {A : Finset I} (h : Qualifies A) :
    HasSeven ((seedLabels ∪ A).image pt) := by
  classical
  obtain ⟨i,j,ij,hi,hj,k,hk,l,hl⟩:=h
  let u := pt ∘ chosen i j k l
  have ind := first_with_flanks ij k l
  have inside (v : Fin 7) : chosen i j k l v∈seedLabels∪A := by
    fin_cases v
    · exact mem_union_left _ (by decide +kernel : (2 : I)∈seedLabels)
    · exact mem_union_left _ (by decide +kernel : (3 : I)∈seedLabels)
    · exact mem_union_left _ (by decide +kernel : (5 : I)∈seedLabels)
    · exact mem_union_right _ hl
    · exact mem_union_right _ hk
    · exact mem_union_right _ hj
    · exact mem_union_right _ hi
  refine ⟨univ.image u,?_,?_,?_⟩
  · intro z hz;obtain ⟨v,_,rfl⟩:=mem_image.mp hz
    exact mem_image_of_mem pt (inside v)
  · rw [card_image_of_injective _ (show Function.Injective u from ind.injective),card_univ,Fintype.card_fin]
  · have range : Set.range u = (univ.image u : Finset Point) := by simp
    exact range ▸ ind.range

private theorem class_sizes : firstClass.card=4 ∧ middleClass.card=3 ∧ lastClass.card=6 ∧
    allOld.card=13 := by decide +kernel

theorem eleven_meet {A : Finset I} (ground : A⊆allOld) (size : 11≤A.card) : Qualifies A := by
  classical
  have cap (B : Finset I) (within : B⊆allOld) :
      A.card ≤ (A∩B).card + (13-B.card) := by
    have h := card_inter_add_card_sdiff A B
    have rest := card_le_card (sdiff_subset_sdiff ground (Subset.refl B))
    rw [card_sdiff_of_subset within,class_sizes.2.2.2] at rest
    omega
  have f := cap firstClass ((subset_union_left : firstClass ⊆ firstClass∪middleClass).trans subset_union_left)
  have m := cap middleClass ((subset_union_right : middleClass ⊆ firstClass∪middleClass).trans subset_union_left)
  have l := cap lastClass subset_union_right
  rw [class_sizes.1] at f
  rw [class_sizes.2.1] at m
  rw [class_sizes.2.2.1] at l
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (A∩firstClass).card by omega)
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hu).2
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hv).2
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A∩middleClass).card by omega)
  obtain ⟨k,_,hk⟩ := mem_image.mp (mem_inter.mp hb).2
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (A∩lastClass).card by omega)
  obtain ⟨t,_,ht⟩ := mem_image.mp (mem_inter.mp hc).2
  have neq : i≠j := by rintro rfl;exact ne (hi.symm.trans hj)
  rcases lt_or_gt_of_ne neq with ij|ji
  · exact ⟨i,j,ij,hi.symm ▸ (mem_inter.mp hu).1,hj.symm ▸ (mem_inter.mp hv).1,
      k,hk.symm ▸ (mem_inter.mp hb).1,t,ht.symm ▸ (mem_inter.mp hc).1⟩
  · exact ⟨j,i,ji,hj.symm ▸ (mem_inter.mp hv).1,hi.symm ▸ (mem_inter.mp hu).1,
      k,hk.symm ▸ (mem_inter.mp hb).1,t,ht.symm ▸ (mem_inter.mp hc).1⟩

theorem eleven_force {A : Finset I} (ground : A⊆allOld) (size : 11≤A.card) :
    HasSeven ((seedLabels ∪ A).image pt) := quota_gives_stationary (eleven_meet ground size)

#print axioms first_with_flanks
#print axioms quota_gives_stationary
#print axioms eleven_force
end E107WedgeTen
