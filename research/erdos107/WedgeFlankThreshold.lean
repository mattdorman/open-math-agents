import WedgeFlankProduct
import WedgeTenGeometry

/-! # The two sharp selection thresholds for the concentrated-wedge drawing

Retaining any seven of the sixteen strong flank labels and any eleven old
labels forces a convex heptagon. The shared six-cap itself is a failing
selection of six strong flanks even when every old vertex is available.
-/
namespace E107WedgeTen
open Finset EuclideanGeometry E107RegisteredInsertion E107OldChainCriterion
open E107MutationSaturation (Point orient convex_of_order)
open scoped Classical
noncomputable section

private theorem regular {i j k : I} (ij : i<j) (jk : j<k) : turn i j k≠0 := by
  have h:=vertical_data.2.2.2.2.2 i j k ij jk
  split at h <;> first | exact (mul_ne_zero_iff.mp h.ne).2 | exact (mul_ne_zero_iff.mp h.ne').2

/-- Seven strong flanks cannot all belong to an ordered cap, since they
would be a stationary heptagon using no old quartet. -/
theorem seven_flanks {S : Finset I} (enough : 7 ≤ (S.filter Strong).card) : HasFlank S := by
  classical
  by_contra none
  obtain ⟨T,inside,size⟩:=(S.filter Strong).exists_subset_card_eq enough
  let f:=T.orderEmbOfFin size
  have present (u : Fin 7) := mem_filter.mp (inside (T.orderEmbOfFin_mem size u))
  have negative (i j k : Fin 7) (ij : i<j) (jk : j<k) : turn (f i) (f j) (f k)<0 := by
    apply lt_of_le_of_ne _ (regular (f.strictMono ij) (f.strictMono jk))
    exact le_of_not_gt (fun pos=>none ⟨_,(present i).1,_,(present j).1,_,(present k).1,
      f.strictMono ij,f.strictMono jk,(present i).2,(present j).2,(present k).2,pos⟩)
  let v : Fin 7 → Point := fun i=>pt (f i.rev)
  have ind : ConvexIndependent ℝ v := by
    apply convex_of_order
    intro i j k ij jk
    have h:=negative _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
    change 0<orient (pt _) (pt _) (pt _)
    have flip : orient (pt (f i.rev)) (pt (f j.rev)) (pt (f k.rev)) =
        -orient (pt (f k.rev)) (pt (f j.rev)) (pt (f i.rev)) := by unfold orient;ring
    rw [flip,neg_pos,cast_turn]
    exact_mod_cast h
  have found : HasSeven (S.image pt) := by
    refine ⟨univ.image v,?_,?_,?_⟩
    · intro q h;obtain ⟨i,_,rfl⟩:=mem_image.mp h
      exact mem_image_of_mem pt (present i.rev).1
    · rw [card_image_of_injective _ ind.injective,card_univ,Fintype.card_fin]
    · have eq : Set.range v=(univ.image v:Finset Point) := by simp
      exact eq ▸ ind.range
  exact none ((all_restrictions S).mp found).1

theorem eleven_and_seven {S : Finset I} (wedge : 11 ≤ (S∩allOld).card)
    (flanks : 7 ≤ (S.filter Strong).card) :
    HasConvexNGon 7 (((S.image pt).map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨i,j,ij,hi,hj,k,hk,l,hl⟩:=eleven_meet (A:=S∩allOld) inter_subset_right wedge
  exact (registered_iff _).mpr (product_seven (seven_flanks flanks)
    ⟨i,j,ij,(mem_inter.mp hi).1,(mem_inter.mp hj).1,k,(mem_inter.mp hk).1,l,(mem_inter.mp hl).1⟩)

/-- Remove the ten strong points outside the shared six-cap, keeping all other labels. -/
def capRestriction : Finset I := univ.filter (fun i=>¬Strong i ∨ i∈univ.image capLabel)

set_option maxHeartbeats 0 in
private theorem six_data :
    allOld ⊆ capRestriction ∧ (capRestriction.filter Strong).card=6 ∧ ¬HasFlank capRestriction := by
  unfold HasFlank Strong capRestriction allOld firstClass middleClass lastClass
  decide +kernel

theorem six_flanks_fail : allOld ⊆ capRestriction ∧ (capRestriction.filter Strong).card=6 ∧
    ¬HasConvexNGon 7 (((capRestriction.image pt).map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) :=
  ⟨six_data.1,six_data.2.1,fun win=>six_data.2.2 ((all_restrictions _).mp ((registered_iff _).mp win)).1⟩

#print axioms seven_flanks
#print axioms eleven_and_seven
#print axioms six_flanks_fail
end
end E107WedgeTen
