import WedgeFlankWitness

/-! # Exact flank and observer supports at the concentrated wedge

The strong block consists of side labels 2, 3, 5, ..., 18. Every final
heptagon uses a positive triple in this order and a quota-satisfying old
quartet. Every such pair of choices gives a convex seven. The criterion
therefore covers simultaneous deletion of arbitrary flank and old labels.
-/
namespace E107WedgeTen
open Finset Lean Elab Term E107OldChainCriterion E107OpposedTriples
open E107MutationSaturation (Point orient)
noncomputable section

private def orderedOld (i j : Fin 4) (k : Fin 3) (l : Fin 6) : Fin 4 → I :=
  ![last l,middle k,first j,first i]

set_option maxHeartbeats 0 in
private theorem old_positive (i j : Fin 4) (k : Fin 3) (l : Fin 6) (a b c : Fin 4) :
    i < j ∧ a < b ∧ b < c → 0 < turn (orderedOld i j k l a) (orderedOld i j k l b) (orderedOld i j k l c) := by
  decide +revert +kernel

set_option maxHeartbeats 0 in
private theorem mixed_left (i a b : I) :
    ((19 : ℕ) ≤ i.val ∧ i.val < 32 ∧ a < b ∧ Strong a ∧ Strong b) → 0 < turn i a b := by
  unfold Strong
  decide +revert +kernel

set_option maxHeartbeats 0 in
private theorem mixed_right (i a b : I) :
    (Strong i ∧ a < b ∧ (19 : ℕ) ≤ a.val ∧ b.val < 32) → 0 < turn i b a := by
  unfold Strong
  decide +revert +kernel

private theorem ordered_labels : ∀ i j : Fin 4,i<j → ∀ k l,
    (∀a,19≤(orderedOld i j k l a).val ∧ (orderedOld i j k l a).val<32) ∧
    StrictAnti (orderedOld i j k l) := by decide +kernel

/-- Any admitted upper triple joins any admitted old quartet. -/
theorem product_seven {S : Finset I} (upper : HasFlank S) (opposite : Qualifies S) :
    HasSeven (S.image pt) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,sa,sb,sc,positive⟩:=upper
  obtain ⟨i,j,ij,hi,hj,k,hk,l,hl⟩:=opposite
  let w : Fin 3 → I := ![a,b,c]
  let v := orderedOld i j k l
  have inc : StrictMono w := Fin.strictMono_iff_lt_succ.mpr (by intro h;fin_cases h <;> first | exact ab | exact bc)
  have strong (t : Fin 3) : Strong (w t) := by fin_cases t <;> first | exact sa | exact sb | exact sc
  have zpos : Positive (pt ∘ w) := by
    intro u t z ut tz
    have u0:u=0 := by omega
    have t1:t=1 := by omega
    have z2:z=2 := by omega
    subst u;subst t;subst z
    change 0<orient (pt a) (pt b) (pt c)
    rw [cast_turn];exact_mod_cast positive
  obtain ⟨olds,anti⟩:=ordered_labels i j ij k l
  have vpos : Positive (pt ∘ v) := by
    intro u t z ut tz
    change 0<orient (pt _) (pt _) (pt _)
    rw [cast_turn];exact_mod_cast old_positive i j k l u t z ⟨ij,ut,tz⟩
  have fromOld (u : Fin 4) : sees (pt (v u)) (pt ∘ w) := by
    intro t z tz
    change 0<orient (pt _) (pt _) (pt _)
    rw [cast_turn]
    exact_mod_cast mixed_left (v u) _ _ ⟨(olds u).1,(olds u).2,inc tz,strong t,strong z⟩
  have fromSeed (u : Fin 3) : sees (pt (w u)) (pt ∘ v) := by
    intro t z tz
    change 0<orient (pt _) (pt _) (pt _)
    rw [cast_turn]
    exact_mod_cast mixed_right (w u) _ _ ⟨strong u,anti tz,(olds z).1,(olds t).2⟩
  have ind := joined_convex (pt ∘ w) (pt ∘ v) zpos vpos fromOld fromSeed
  let points:=joined (pt ∘ w) (pt ∘ v)
  have inW (p : Fin 3) : w p∈S := by fin_cases p <;> first | exact ha | exact hb | exact hc
  have inV (p : Fin 4) : v p∈S := by fin_cases p <;> first | exact hl | exact hk | exact hj | exact hi
  refine ⟨univ.image points,?_,?_,?_⟩
  · intro z hz;obtain ⟨u,_,rfl⟩:=mem_image.mp hz
    induction u using Fin.addCases (m:=3) (n:=4) with
    | left p => simpa only [points,joined,Fin.addCases_left,Function.comp_apply] using mem_image_of_mem pt (inW p)
    | right p => simpa only [points,joined,Fin.addCases_right,Function.comp_apply] using mem_image_of_mem pt (inV p)
  · rw [card_image_of_injective _ (show Function.Injective points from ind.injective),card_univ,Fintype.card_fin]
  · have eq : Set.range points = (univ.image points : Finset Point) := by simp
    exact eq ▸ ind.range

/-- Classifies all induced restrictions of the final drawing. -/
theorem all_restrictions (S : Finset I) :
    HasSeven (S.image pt) ↔ HasFlank S ∧ Qualifies S := by
  classical
  constructor
  · rintro ⟨H,sub,seven,ind⟩
    let T:=S.filter fun t=>pt t∈H
    have eq : T.image pt=H := by
      ext z
      constructor
      · intro h;obtain ⟨i,hi,rfl⟩:=mem_image.mp h;exact (mem_filter.mp hi).2
      · intro h;obtain ⟨i,hi,rfl⟩:=mem_image.mp (sub h);exact mem_image_of_mem pt (mem_filter.mpr ⟨hi,h⟩)
    have size : T.card=7 := by rw [←card_image_of_injective T points_injective,eq,seven]
    obtain ⟨i,hi,j,hj,k,hk,rest⟩:=required_flank T size (eq.symm ▸ ind)
    have large : S ⊆ drawingLabels S := (subset_union_right : S⊆seedLabels∪S).trans (subset_insert ..)
    exact ⟨⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,k,(mem_filter.mp hk).1,rest⟩,
      (post_iff S).mp ⟨H,sub.trans (image_subset_image large),seven,ind⟩⟩
  · exact fun ⟨upper,opposite⟩=>product_seven upper opposite

#print axioms product_seven
#print axioms all_restrictions
end
end E107WedgeTen
