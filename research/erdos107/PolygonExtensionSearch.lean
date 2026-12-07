import TwoPointPolygon
import PolygonWindowFrontier

/-! # A uniform bound on the rectangle tests for two-point extensions

For a fixed chord take any family of positive anchored polygons, each
using k+1 of the m flanks in their common angular order. Every pair of
opposite points can be tested against the same set of at most m−k
rectangles. A successful test gives an actual polygon of size k+5.
-/
namespace E107PolygonExtensionSearch
open Finset
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)
open E107PentagonRectangle (A B)
open E107TwoPointPolygon (seed insertPair)
open E107PolygonWindow (Threshold frontier windows holds)
open scoped Classical

abbrev Chain (k m : ℕ) := Fin (k+1) ↪o Fin m

noncomputable def tests {k m : ℕ} (point : Fin m → Point) (chains : Finset (Chain k m)) : Finset Threshold :=
  frontier (windows chains (fun f => point (f 0)) (fun f => point (f (Fin.last k))))

private theorem last_index {k m : ℕ} (f : Chain k m) : k ≤ (f (Fin.last k)).val := by
  have lower (i : Fin (k+1)) : i.val ≤ (f i).val := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (f.strictMono i.castSucc_lt_succ))
  exact lower (Fin.last k)

/-- The earliest k flank positions cannot end a chain with k+1 members. -/
theorem test_count {k m : ℕ} (point : Fin m → Point) (chains : Finset (Chain k m)) :
    (tests point chains).card ≤ m-k := by
  let eligible : Finset (Fin m) := univ.filter fun j => k ≤ j.val
  have small : (tests point chains).card ≤ eligible.card :=
    E107PolygonWindow.card_le_flanks chains eligible point (fun f => point (f 0))
      (fun f => f (Fin.last k)) (fun f _ => mem_filter.mpr ⟨mem_univ _,last_index f⟩)
  by_cases fits : k < m
  · let j : Fin m := ⟨k,fits⟩
    have eq : eligible = Ici j := by ext i; simp [eligible,j,Fin.le_def]
    simpa only [eq,Fin.card_Ici,j] using small
  · have empty : eligible = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact fits ((mem_filter.mp hi).2.trans_lt i.isLt)
    simpa [empty,Nat.sub_eq_zero_of_le (le_of_not_gt fits)] using small

/-- For every regular pair sorted at A, the bounded set of maximal
rectangles gives an exact test for convex independence of a full polygon. -/
theorem convex_extension_iff {k m : ℕ} (point : Fin m → Point) (chains : Finset (Chain k m))
    (positive : ∀ f∈chains, Positive (seed A B (point ∘ f)))
    {x y : Point} (hx : x.2<0) (hy : y.2<0) (atA : 0 < orient A x y)
    (gp : ∀ f∈chains, ∀ i j l, i<j → j<l →
      orient (insertPair A B x y (point ∘ f) i) (insertPair A B x y (point ∘ f) j)
        (insertPair A B x y (point ∘ f) l) ≠ 0) :
    (∃ f∈chains, ConvexIndependent ℝ (insertPair A B x y (point ∘ f))) ↔
      ∃ q∈tests point chains, holds q x y :=
  E107PolygonWindow.family_iff chains (fun f => point (f 0)) (fun f => point (f (Fin.last k)))
    (fun f => ConvexIndependent ℝ (insertPair A B x y (point ∘ f)))
    (fun f hf => E107TwoPointPolygon.convex_iff_rectangle (positive f hf) hx hy atA (gp f hf))

#print axioms test_count
#print axioms convex_extension_iff
end E107PolygonExtensionSearch
