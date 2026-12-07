import DeletedFlankCrossings

/-! # The twenty-four uncharged pairs in the historical numbering

When all 33 positions are supplied, the discarded flank may cross at
any of its thirteen old segments. Erasing that complete row and the
eleven retained rank exceptions gives exactly the compact charged count.
The two unused points need not be in general position.
-/
namespace E107DeletedFlank
open Finset
open E107ZeroCrossing (Label Extra Wing)
open scoped Classical

def deletedRow : Finset (Label × Label) := {8} ×ˢ (univ.filter Extra)
def skippedPairs : Finset (Label × Label) := deletedRow ∪ E107UnqueriedCrossingPairs.exceptionPairs
theorem skipped_counts : deletedRow.card=13 ∧ skippedPairs.card=24 := by decide +kernel

theorem row_removed {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Label → V) :
    (crossingPairs (p ∘ full)).map pairEmbedding=E107OneCrossing.crossings p \ deletedRow := by
  classical
  ext ⟨r,z⟩
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,mem,eq⟩ := mem_map.mp h
    change (full i,full j)=(r,z) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨wi,oz,cross⟩ := member.mp mem
    refine mem_sdiff.mpr ⟨E107OneCrossing.mem_crossings.mpr ⟨(full_flank i).mpr wi,(full_old j).mpr oz,cross⟩,?_⟩
    exact fun inside => (full_kept i).1 (mem_singleton.mp (mem_product.mp inside).1)
  · intro h
    obtain ⟨cross,away⟩ := mem_sdiff.mp h
    obtain ⟨wr,ez,hit⟩ := E107OneCrossing.mem_crossings.mp cross
    have nr : r≠8 := fun eq=>away (mem_product.mpr ⟨mem_singleton.mpr eq,mem_filter.mpr ⟨mem_univ _,ez⟩⟩)
    have kr : Kept r := ⟨nr,fun eq=>by subst r; exact (by decide : ¬Wing 19) wr⟩
    have kz : Kept z := by constructor <;> rintro rfl <;> exact (by decide : ¬Extra _) ez
    refine mem_map.mpr ⟨(down r,down z),member.mpr ⟨down_flank _ wr nr,down_old _ ez,?_⟩,
      Prod.ext (full_down _ kr) (full_down _ kz)⟩
    change ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p (full (down r))) (p (full (down z))))
    simpa only [full_down _ kr,full_down _ kz,E107OneCrossing.Crosses] using hit

theorem charged_count_on_restriction {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Label → V) :
    (crossingPairs (p ∘ full) \ exceptions).card=(E107OneCrossing.crossings p \ skippedPairs).card := by
  have eq : (crossingPairs (p ∘ full) \ exceptions).map pairEmbedding = E107OneCrossing.crossings p \ skippedPairs := by
    rw [Finset.map_sdiff,row_removed,exception_lift.1]
    ext u
    simp only [skippedPairs,mem_sdiff,mem_union,not_or,and_assoc]
  simpa only [card_map] using congrArg Finset.card eq

#print axioms skipped_counts
#print axioms row_removed
#print axioms charged_count_on_restriction
end E107DeletedFlank
