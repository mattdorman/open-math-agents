import WedgeTenExhaustion
import WedgeTenChains

/-! # The exact old-subset criterion, before and after the losing wall

On the full integer drawing the three class quotas classify every one of
the 8,192 old subsets. A chosen ten omitting the middle class already
loses every heptagon when the middle label crosses the anchor chord.
The same holds for a specified five in that wedge, with all flanks kept.
-/
namespace E107WedgeTen
open Finset E107OldChainCriterion
open E107MutationSaturation (Point orient)
open scoped Classical
noncomputable section

def drawingLabels (A : Finset I) := insert (32:I) (seedLabels ∪ A)

private theorem old_membership {A T : Finset I} (inside : T ⊆ drawingLabels A)
    {z : I} (mem : z∈T) (lo : 19≤z.val) (hi : z.val<32) : z∈A := by
  rcases mem_insert.mp (inside mem) with eq|s
  · subst z; omega
  · rcases mem_union.mp s with seed|old
    · have small: z.val<19 := (mem_filter.mp seed).2
      omega
    · exact old

theorem post_iff (A : Finset I) : HasSeven ((drawingLabels A).image pt) ↔ Qualifies A := by
  classical
  constructor
  · rintro ⟨H,cover,size,ind⟩
    let T := (drawingLabels A).filter fun i => pt i∈H
    have eq : T.image pt=H := by
      ext z
      constructor
      · intro hz;obtain ⟨i,hi,rfl⟩:=mem_image.mp hz;exact (mem_filter.mp hi).2
      · intro hz;obtain ⟨i,hi,rfl⟩:=mem_image.mp (cover hz)
        exact mem_image_of_mem pt (mem_filter.mpr ⟨hi,hz⟩)
    have t7 : T.card=7 := by rw [←card_image_of_injective T points_injective,eq,size]
    obtain ⟨i,im,j,jm,k,km,l,lm,ij,jk,kl,h⟩ := required_quartet T t7 (eq.symm ▸ ind)
    obtain ⟨ilo,jhi,klo,khi,llo,lhi⟩:=h
    have hIJ : i.val < j.val := ij
    have hJK : j.val < k.val := jk
    have hKL : k.val < l.val := kl
    let a : Fin 4 := ⟨i.val-19,by omega⟩
    let b : Fin 4 := ⟨j.val-19,by omega⟩
    let c : Fin 3 := ⟨k.val-23,by omega⟩
    let d : Fin 6 := ⟨l.val-26,by omega⟩
    have eqI : first a=i := Fin.ext (by dsimp [first,a];omega)
    have eqJ : first b=j := Fin.ext (by dsimp [first,b];omega)
    have eqK : middle c=k := Fin.ext (by dsimp [middle,c];omega)
    have eqL : last d=l := Fin.ext (by dsimp [last,d];omega)
    have sub : T⊆drawingLabels A := filter_subset _ _
    refine ⟨a,b,show i.val-19 < j.val-19 by omega,eqI.symm ▸ old_membership sub im ilo (by omega),
      eqJ.symm ▸ old_membership sub jm (by omega) (by omega),c,
      eqK.symm ▸ old_membership sub km (by omega) (by omega),d,
      eqL.symm ▸ old_membership sub lm (by omega) lhi⟩
  · intro good
    obtain ⟨H,sub,seven,ind⟩:=quota_gives_stationary good
    exact ⟨H,sub.trans (image_subset_image (subset_insert ..)),seven,ind⟩

theorem stationary_iff (A : Finset I) : HasSeven ((seedLabels ∪ A).image pt) ↔ Qualifies A := by
  constructor
  · rintro ⟨H,sub,seven,ind⟩
    exact (post_iff A).1 ⟨H,sub.trans (image_subset_image (subset_insert ..)),seven,ind⟩
  · exact quota_gives_stationary

def ten : Finset I := firstClass ∪ lastClass
def five : Finset I := insert (last 0) firstClass

private theorem short_data : ten.card=10 ∧ five.card=5 ∧ ten⊆allOld ∧ five⊆ten ∧
    firstClass⊆five ∧ ¬Qualifies ten ∧ ¬Qualifies five := by
  unfold Qualifies
  decide +kernel

private theorem prior_on {A : Finset I} (all : firstClass⊆A) :
    HasSeven ((drawingLabels A).image priorPt) := by
  classical
  let v := priorPt ∘ beforeSeven
  have base (i : Fin 7) : beforeSeven i∈drawingLabels firstClass := by
    fin_cases i <;> decide +kernel
  have sub : drawingLabels firstClass ⊆ drawingLabels A :=
    insert_subset_insert _ (union_subset_union (Subset.refl _) all)
  refine ⟨univ.image v,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩:=mem_image.mp hp
    exact mem_image_of_mem priorPt (sub (base i))
  · rw [card_image_of_injective _ (show Function.Injective v from old_heptagon.injective),card_univ,Fintype.card_fin]
  · have eq : Set.range v = (univ.image v:Finset Point) := by simp
    exact eq ▸ old_heptagon.range

/-- Keeping ten actual old points in the same wedge and all seventeen
replacement vertices, the move loses its last heptagon. -/
theorem ten_lose : ten.card=10 ∧ ten⊆allOld ∧ HasSeven ((drawingLabels ten).image priorPt) ∧
    ¬HasSeven ((drawingLabels ten).image pt) :=
  ⟨short_data.1,short_data.2.2.1,prior_on subset_union_left,mt (post_iff ten).mp short_data.2.2.2.2.2.1⟩

/-- The smaller five-point restriction still has an actual old heptagon. -/
theorem five_lose : five.card=5 ∧ five⊆ten ∧ HasSeven ((drawingLabels five).image priorPt) ∧
    ¬HasSeven ((drawingLabels five).image pt) :=
  ⟨short_data.2.1,short_data.2.2.2.1,prior_on short_data.2.2.2.2.1,
    mt (post_iff five).mp short_data.2.2.2.2.2.2⟩

#print axioms post_iff
#print axioms stationary_iff
#print axioms ten_lose
#print axioms five_lose
end
end E107WedgeTen
