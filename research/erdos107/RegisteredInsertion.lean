import UniversalCriteria
import MutationGeometry

/-! # The order-type saturation theorem in the registered plane -/

namespace E107RegisteredInsertion
open Finset EuclideanGeometry
open E107MutationSaturation E107MutationCertificate
open scoped Classical

noncomputable def coordinates : ℝ² ≃ₗ[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)

/-- The coordinate certificate yields the original HasConvexNGon predicate,
with the inserted point among the seven vertices. -/
theorem registered_insertion (p : I→ℝ²) (x : ℝ²)
    (old : MatchesUsed (coordinates ∘ p)) (off : OffSecants (coordinates ∘ p) (coordinates x)) :
    ∃H : Finset ℝ², H.card=7 ∧ H⊆insert x (univ.image p) ∧ x∈H ∧ ConvexIndep (H : Set ℝ²) := by
  classical
  obtain ⟨v,_,cert⟩:=every_insertion old off
  let q : Fin 7→ℝ² := Fin.snoc (fun i=>p (v i)) x
  have eq : coordinates ∘ q = (Fin.snoc (fun i=>coordinates (p (v i))) (coordinates x) : Fin 7→Point) := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [Function.comp_apply,q,Fin.snoc_last,Fin.snoc_castSucc]
  have mapped : ConvexIndependent ℝ (coordinates ∘ q) := eq.symm ▸ cert
  have independent : ConvexIndependent ℝ q := by
    intro t i hi
    apply mapped t i
    change coordinates (q i)∈convexHull ℝ ((coordinates ∘ q) '' t)
    have imageEq : (coordinates ∘ q) '' t = coordinates.toLinearMap '' (q '' t) := by
      rw [Set.image_image]
      rfl
    rw [imageEq]
    rw [←coordinates.toLinearMap.image_convexHull]
    exact Set.mem_image_of_mem _ hi
  let H := univ.image q
  have points : (H : Set ℝ²)=Set.range q := by simp [H]
  refine ⟨H,by simp [H,card_image_of_injective _ independent.injective],?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [q,Fin.snoc_last,mem_insert_self]
    · simp only [q,Fin.snoc_castSucc]
      exact mem_insert_of_mem (mem_image_of_mem p (mem_univ _))
  · apply mem_image.mpr
    exact ⟨Fin.last 6,mem_univ _,by simp only [q,Fin.snoc_last]⟩
  · rw [points]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp independent.range

theorem registered_seven (p : I→ℝ²) (x : ℝ²)
    (old : SameOrderType (coordinates ∘ p)) (off : OffSecants (coordinates ∘ p) (coordinates x)) :
    HasConvexNGon 7 (↑(insert x (univ.image p)) : Set ℝ²) := by
  obtain ⟨H,seven,sub,_,conv⟩:=registered_insertion p x (matches_of_order_type old) off
  exact ⟨H,seven,Finset.coe_subset.mpr sub,conv⟩

#print axioms registered_insertion
#print axioms registered_seven
end E107RegisteredInsertion
