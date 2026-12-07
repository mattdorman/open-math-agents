import PentagonRectangle
import WedgeCapArc
import ConvexRayNeighbors

/-! # Two-point extension across an edge of an arbitrary convex polygon

A and B are consecutive vertices of the original polygon. Only its first
and last other vertices enter the four strict tests for inserting two
points between A and B. The same opposite-point rectangle therefore
works for every original polygon size of at least three.
-/
namespace E107TwoPointPolygon
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive sees)
open E107PentagonRectangle (A B InRect Increases)

noncomputable def seed {k : ℕ} (a b : Point) (p : Fin (k+1) → Point) : Fin (k+3) → Point :=
  Fin.cons a (Fin.cons b p)

noncomputable def insertPair {k : ℕ} (a b x y : Point) (p : Fin (k+1) → Point) : Fin (k+5) → Point :=
  Fin.cons a (Fin.cons x (Fin.cons y (Fin.cons b p)))

private theorem sees_cons {n : ℕ} (o a : Point) (p : Fin n → Point) :
    sees o (Fin.cons a p) ↔ (∀ i, 0 < orient o a (p i)) ∧ sees o p := by
  constructor
  · intro v
    exact ⟨fun i => v 0 i.succ (Fin.succ_pos _),fun i j ij => v i.succ j.succ (Fin.succ_lt_succ_iff.mpr ij)⟩
  · rintro ⟨first,rest⟩ i j ij
    cases j using Fin.cases
    · exact (Fin.not_lt_zero _ ij).elim
    · rename_i j
      cases i using Fin.cases
      · exact first j
      · exact rest _ _ (Fin.succ_lt_succ_iff.mp ij)

private theorem positive_cons {n : ℕ} (a : Point) (p : Fin n → Point) :
    Positive (Fin.cons a p) ↔ sees a p ∧ Positive p := by
  constructor
  · intro all
    exact ⟨fun i j ij => all 0 i.succ j.succ (Fin.succ_pos _) (Fin.succ_lt_succ_iff.mpr ij),
      fun i j k ij jk => all i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr ij) (Fin.succ_lt_succ_iff.mpr jk)⟩
  · rintro ⟨view,rest⟩ i j k ij jk
    cases k using Fin.cases
    · exact (Fin.not_lt_zero _ jk).elim
    · rename_i k
      cases j using Fin.cases
      · exact (Fin.not_lt_zero _ ij).elim
      · rename_i j
        cases i using Fin.cases
        · exact view _ _ (Fin.succ_lt_succ_iff.mp jk)
        · exact rest _ _ _ (Fin.succ_lt_succ_iff.mp ij) (Fin.succ_lt_succ_iff.mp jk)

private theorem prepend {n : ℕ} (o a : Point) (p : Fin (n+2) → Point)
    (view : sees o (Fin.cons a p)) (tail : Positive p) (first : 0 < orient a (p 0) (p 1)) :
    Positive (Fin.cons a p) := by
  apply E107HeptagonFan.positive_chain o _ view
  intro i j k one two
  cases i using Fin.cases with
  | zero =>
    have hj : j=1 := Fin.ext (by simpa using one)
    have hk : k=2 := Fin.ext (by
      change k.val = 2 % (n+3)
      rw [Nat.mod_eq_of_lt (by omega)]
      rw [hj] at two
      simpa using two)
    subst j; subst k
    exact first
  | succ i =>
    cases j using Fin.cases with
    | zero => have := one; simp at this
    | succ j =>
      cases k using Fin.cases with
      | zero => have := two; simp at this
      | succ k =>
        exact tail i j k (by change i.val<j.val; simp only [Fin.val_succ] at one; omega)
          (by change j.val<k.val; simp only [Fin.val_succ] at two; omega)

/-- An exact four-determinant test, independent of the number of vertices. -/
theorem positive_iff {k : ℕ} {a b x y : Point} {p : Fin (k+1) → Point}
    (base : Positive (seed a b p)) (xAcross : 0 < orient a x b) (yAcross : 0 < orient a y b) :
    Positive (insertPair a b x y p) ↔
      0 < orient a x y ∧ 0 < orient x y b ∧ 0 < orient a x (p (Fin.last k)) ∧ 0 < orient y b (p 0) := by
  constructor
  · intro all
    have xy := (positive_cons a _).mp all
    have xs := (sees_cons a x _).mp xy.1
    have ys := (positive_cons x _).mp xy.2
    have bs := (positive_cons y _).mp ys.2
    exact ⟨xs.1 0,ys.1 0 (0 : Fin (k+2)).succ (Fin.succ_pos _),
      xs.1 (Fin.last k).succ.succ,bs.1 0 (0 : Fin (k+1)).succ (Fin.succ_pos _)⟩
  · rintro ⟨atA,atB,near,far⟩
    let bp : Fin (k+2) → Point := Fin.cons b p
    let ybp : Fin (k+3) → Point := Fin.cons y bp
    have original := (positive_cons a bp).mp base
    obtain ⟨side,order⟩ := (sees_cons a b p).mp original.1
    have xFlank (i : Fin (k+1)) : 0 < orient a x (p i) := by
      apply E107OppositePentagonPair.earlier_near (side (Fin.last k)) (side i) _ xAcross near
      rcases (Fin.le_last i).eq_or_lt with eq|lt
      · exact Or.inl (congrArg p eq)
      · exact Or.inr (order _ _ lt)
    have yFlank (i : Fin (k+1)) : 0 < orient a y (p i) := by
      have det : orient a x b * orient a y (p i) =
          orient a x y * orient a b (p i) + orient a x (p i) * orient a y b := by
        unfold orient
        ring
      exact (mul_pos_iff_of_pos_left xAcross).mp (det.trans_gt (add_pos (mul_pos atA (side i)) (mul_pos (xFlank i) yAcross)))
    have yView : sees a ybp := (sees_cons a y bp).mpr
      ⟨Fin.cases yAcross yFlank,original.1⟩
    have xView : sees a (Fin.cons x ybp) := (sees_cons a x ybp).mpr
      ⟨Fin.cases atA (Fin.cases xAcross xFlank),yView⟩
    have chainY : Positive ybp := prepend a y bp yView original.2 far
    exact (positive_cons a _).mpr ⟨xView,prepend a x ybp xView chainY atB⟩

/-- The selected vertices are in ordinary real convex position. -/
theorem convex_of_tests {k : ℕ} {a b x y : Point} {p : Fin (k+1) → Point}
    (base : Positive (seed a b p)) (xAcross : 0 < orient a x b) (yAcross : 0 < orient a y b)
    (atA : 0 < orient a x y) (atB : 0 < orient x y b)
    (near : 0 < orient a x (p (Fin.last k))) (far : 0 < orient y b (p 0)) :
    ConvexIndependent ℝ (insertPair a b x y p) :=
  E107WedgeCapArc.convex_positive (show 3 ≤ k+5 by omega)
    ((positive_iff base xAcross yAcross).mpr ⟨atA,atB,near,far⟩)

/-- In the normalized anchor chart, the same rectangle works for any polygon size. -/
theorem positive_iff_rectangle {k : ℕ} {x y : Point} {p : Fin (k+1) → Point}
    (base : Positive (seed A B p)) (hx : x.2<0) (hy : y.2<0) :
    Positive (insertPair A B x y p) ↔ InRect (p 0) (p (Fin.last k)) x ∧
      InRect (p 0) (p (Fin.last k)) y ∧ Increases x y := by
  have height (i : Fin (k+1)) : 0 < (p i).2 := by
    have side := ((sees_cons A B p).mp ((positive_cons A _).mp base).1).1 i
    simpa [A,B,orient] using side
  have across (z : Point) (hz : z.2<0) : 0 < orient A z B := by simpa [A,B,orient] using hz
  exact (positive_iff base (across x hx) (across y hy)).trans
    (E107PentagonRectangle.tests_iff_rectangle (height 0) (height (Fin.last k)) hx hy)

private def Adjacent {n : ℕ} (o : Point) (p : Fin n → Point) : Prop :=
  ∀ i j, j.val = i.val+1 → 0 < orient o (p i) (p j)

private theorem prepend_adjacent {n : ℕ} {o a : Point} {p : Fin (n+1) → Point}
    (first : 0 < orient o a (p 0)) (tail : Adjacent o p) : Adjacent o (Fin.cons a p) := by
  intro i j step
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp at step
    | succ j =>
      have z : j = 0 := Fin.ext (by change j.val+1 = 1 at step; change j.val=0; omega)
      subst j
      exact first
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at step
    | succ j => exact tail i j (by simp only [Fin.val_succ] at step; omega)

/-- For a pair named in its increasing angular order at A, the rectangle
test characterizes ordinary convex independence without any prescribed
cyclic order in the conclusion. -/
theorem convex_iff_rectangle {k : ℕ} {x y : Point} {p : Fin (k+1) → Point}
    (base : Positive (seed A B p)) (hx : x.2<0) (hy : y.2<0) (atA : 0 < orient A x y)
    (gp : ∀ i j l, i<j → j<l → orient (insertPair A B x y p i) (insertPair A B x y p j)
      (insertPair A B x y p l) ≠ 0) :
    ConvexIndependent ℝ (insertPair A B x y p) ↔ InRect (p 0) (p (Fin.last k)) x ∧
      InRect (p 0) (p (Fin.last k)) y ∧ Increases x y := by
  rw [←positive_iff_rectangle base hx hy]
  constructor
  · intro ind
    let bp : Fin (k+2) → Point := Fin.cons B p
    let ybp : Fin (k+3) → Point := Fin.cons y bp
    have rays := ((positive_cons A bp).mp base).1
    have near : Adjacent A bp := fun i j gap => rays i j (by change i.val<j.val; omega)
    have next : Adjacent A ybp := prepend_adjacent (show 0<orient A y B by simpa [A,B,orient] using hy) near
    exact E107ConvexRayNeighbors.positive_of_convex (n := k+4) _ gp ind (prepend_adjacent atA next)
  · exact E107WedgeCapArc.convex_positive (show 3 ≤ k+5 by omega)

#print axioms positive_iff
#print axioms convex_of_tests
#print axioms positive_iff_rectangle
#print axioms convex_iff_rectangle
end E107TwoPointPolygon
