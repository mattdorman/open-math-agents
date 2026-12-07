import WedgeCapArc
import QuartetNecessity

/-! # Recovering the cyclic order of a convex polygon from neighboring rays

At a vertex of a convex polygon the positive orientation of successive
rays is transitive. The affine area identity and convexity of each
quartet rule out a turn through a full half-plane.
-/
namespace E107ConvexRayNeighbors
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)
open E107QuartetNecessity (four)

private theorem trans_at_vertex {o a b c : Point}
    (ab : 0 < orient o a b) (bc : 0 < orient o b c) (regular : orient o a c ≠ 0)
    (quartet : 0 ≤ four o a b c) : 0 < orient o a c := by
  by_contra! nonpos
  have neg := lt_of_le_of_ne nonpos regular
  have area : orient a b c = orient o a b + orient o b c - orient o a c := by
    unfold orient
    ring
  have positive : 0 < orient a b c := by rw [area]; linarith
  exact (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ab neg) bc) positive).not_ge quartet

/-- In general position, an independent set written in a candidate boundary
order has all increasing triple turns positive as soon as successive rays
from its first point turn positively. -/
theorem positive_of_convex {n : ℕ} (p : Fin (n+1) → Point)
    (regular : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (convex : ConvexIndependent ℝ p)
    (near : ∀ i j : Fin n, j.val = i.val+1 → 0 < orient (p 0) (p i.succ) (p j.succ)) :
    Positive p := by
  have quartet (i j k l : Fin (n+1)) : 0 ≤ four (p i) (p j) (p k) (p l) :=
    E107QuartetNecessity.nonnegative convex.range (Set.mem_range_self i) (Set.mem_range_self j)
      (Set.mem_range_self k) (Set.mem_range_self l)
  have view (i j : Fin n) (ij : i < j) : 0 < orient (p 0) (p i.succ) (p j.succ) := by
    suffices ∀ d, ∀ j : Fin n, j.val-i.val = d → i < j → 0 < orient (p 0) (p i.succ) (p j.succ)
      from this _ j rfl ij
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k gap ik
      by_cases next : k.val = i.val+1
      · exact near i k next
      let j' : Fin n := ⟨k.val-1, by omega⟩
      have ij' : i < j' := by change i.val < k.val-1; omega
      have step : k.val = j'.val+1 := by dsimp [j']; omega
      exact trans_at_vertex (ih _ (by dsimp [j']; omega) j' rfl ij') (near j' k step)
        (regular 0 i.succ k.succ (Fin.succ_pos _) (Fin.succ_lt_succ_iff.mpr ik))
        (quartet 0 i.succ j'.succ k.succ)
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    (try simp only [Fin.succ_lt_succ_iff] at *) <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim | exact view _ _ jk | skip
  rename_i i j k
  have front := mul_pos (mul_pos (view i j ij) (view i k (ij.trans jk))) (view j k jk)
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left front).mp (quartet 0 i.succ j.succ k.succ))
    (regular _ _ _ (Fin.succ_lt_succ_iff.mpr ij) (Fin.succ_lt_succ_iff.mpr jk)).symm

#print axioms positive_of_convex
end E107ConvexRayNeighbors
