import SeedSplitMinor
import SplitPermutationAudit

/-! # Where a one-point or one-triple repair of the seed can occur

Two six-vertex obstructions and an independent seven-vertex obstruction
share precisely labels 0, 4, 5. Any change to just one triple that repairs
the signed split structure must reverse the triangle on those three labels.
-/
open private E107SeedSplitMinor.frameLabels E107SeedSplitMinor.same from SeedSplitMinor
namespace E107SeedMutationLocus
open Finset E107SignedSplit E107SeedSplitMinor E107SplitPermutationAudit
open E107StationaryLabels (FixedLabel Matches)
open E107MutationSaturation (Point)
open scoped Classical

def sevenLabels : Fin 7→I := ![0,2,3,4,5,6,9]
private def rows : Array ℕ :=
  #[0,124,120,112,96,64,0,0,0,25,1,9,29,61,2,96,0,3,11,25,57,6,116,112,0,97,1,33,14,100,96,6,0,9,41,30,64,66,86,70,0,1,62,0,2,22,6,30,0]
def bits (i j k : Fin 7) := (rows[7*i.val+j.val]!).testBit k.val

set_option maxHeartbeats 0 in
private theorem correct : Function.Injective sevenLabels ∧ ∀i j k : Fin 7,
    bits i j k = decide (0 < ref (sevenLabels i) (sevenLabels j) (sevenLabels k)) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem no_order : (List.finRange 7).permutations'.all (fun xs=> !(possible bits 2 xs))=true := by decide +kernel

/-- The smaller obstruction still present after deleting the second anchor.
Every permutation fails within the first two levels of the split test. -/
theorem seven_forbids (p : FixedLabel→Point) (seed : Matches p) {T : Tree} {z : ℕ} {C : Color}
    (tree : T.Consistent C z) (h : Fin 7 ↪ ℕ) (mem : ∀ i,h i∈T.span z)
    (signs : ∀ i j k, C (h i) (h j) (h k) =
      decide (0 < area (place p (sevenLabels i)) (place p (sevenLabels j)) (place p (sevenLabels k)))) : False := by
  have eq i j k := (signs i j k).trans ((E107SeedSplitMinor.same seed _ _ _).trans (correct.2 i j k).symm)
  obtain ⟨xs,hit,yes⟩:=some_order (d:=2) (by decide) tree bits h mem eq
  have fail:=List.all_eq_true.mp no_order xs hit
  simp [yes] at fail

def changed := ({0,4,5} : Finset I)
private def sevenSet := univ.image sevenLabels
private def sixSet (i j : I) := univ.image (E107SeedSplitMinor.frameLabels i j)

private theorem inside3 {i j k : I} {B : Finset I} (hi : i∈B) (hj : j∈B) (hk : k∈B) :
    ({i,j,k} : Finset I) ⊆ B := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))

private theorem force_six {p : FixedLabel→Point} (seed : Matches p) {T : Tree} {z : ℕ} {C : Color}
    (tree : T.Consistent C z) (h : I ↪ ℕ) (mem : ∀i,h i∈T.span z)
    (D : Finset I) (agree : ∀i j k, ¬D ⊆ {i,j,k} → C (h i) (h j) (h k) =
      decide (0 < area (place p i) (place p j) (place p k))) (i j : I) (bad : conflict i j) :
    D ⊆ sixSet i j := by
  by_contra escape
  have inj : Function.Injective (E107SeedSplitMinor.frameLabels i j) := by
    have all : ∀ i j : I,conflict i j → Function.Injective (E107SeedSplitMinor.frameLabels i j) := by decide +kernel
    exact all _ _ bad
  let f : Fin 6 ↪ ℕ := ⟨fun k=>h (E107SeedSplitMinor.frameLabels i j k),h.injective.comp inj⟩
  apply conflict_forbids seed bad
  apply E107SplitInheritance.six_inherits T C z tree _ f (fun _=>mem _)
  intro a b c
  apply agree
  intro keep
  exact escape (keep.trans (inside3 (mem_image_of_mem _ (mem_univ a)) (mem_image_of_mem _ (mem_univ b))
    (mem_image_of_mem _ (mem_univ c))))

/-- If an ambient split coloring agrees with every seed triangle except
possibly the one 3-set D, then D is forced by the three obstructions. -/
theorem one_triangle {p : FixedLabel→Point} (seed : Matches p) {T : Tree} {z : ℕ} {C : Color}
    (tree : T.Consistent C z) (h : I ↪ ℕ) (mem : ∀i,h i∈T.span z)
    (D : Finset I) (size : D.card=3)
    (agree : ∀i j k, ¬D ⊆ {i,j,k} → C (h i) (h j) (h k) = decide (0 < area (place p i) (place p j) (place p k))) :
    D=changed := by
  have one := force_six seed tree h mem D agree 2 6 (by decide +kernel)
  have two := force_six seed tree h mem D agree 3 7 (by decide +kernel)
  have three : D ⊆ sevenSet := by
    by_contra escape
    let f : Fin 7 ↪ ℕ := ⟨fun k=>h (sevenLabels k), h.injective.comp correct.1⟩
    apply seven_forbids p seed tree f (fun _=>mem _)
    intro a b c
    apply agree
    intro keep
    exact escape (keep.trans (inside3 (mem_image_of_mem _ (mem_univ a)) (mem_image_of_mem _ (mem_univ b))
      (mem_image_of_mem _ (mem_univ c))))
  have intersection : (sixSet 2 6 ∩ sixSet 3 7) ∩ sevenSet=changed := by decide +kernel
  exact eq_of_subset_of_card_le (intersection ▸ subset_inter (subset_inter one two) three)
    (by rw [size];decide +kernel)

#print axioms seven_forbids
#print axioms one_triangle
end E107SeedMutationLocus
