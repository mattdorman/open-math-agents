import ResidualPentagonPairs
import PentagonRectangle

/-! # The four rectangles in coordinates adapted to an arbitrary anchor chord

Translate, rotate and scale to put the first anchor at the origin and
the second at (1,0). Each of the four flank triples defines an open
rectangle in the two intercept coordinates of an opposite point.
An increasing pair in one rectangle produces a stationary convex seven.
-/
namespace E107ResidualRectangles
open E107MutationSaturation (Point orient)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)
open E107SeedGuardCensus (encode)
open E107ChordCensus (noHexCodes)
open E107ResidualPentagons (front passes FlankTriple HasPentagonPair PairRegular)
open E107PentagonRectangle (InRect Increases)

private def lengthSq (a b : Point) : ℝ :=
  (b.1-a.1)^2 + (b.2-a.2)^2

/-- An orientation-preserving similarity sending the two anchors to the
unit horizontal chord. -/
noncomputable def chart (a b q : Point) : Point :=
  (((q.1-a.1)*(b.1-a.1)+(q.2-a.2)*(b.2-a.2))/lengthSq a b,
    orient a b q / lengthSq a b)

private theorem length_pos {a b : Point} (diff : a ≠ b) : 0 < lengthSq a b := by
  obtain x | y := (not_and_or.mp (show ¬(a.1=b.1 ∧ a.2=b.2) from fun h => diff (Prod.ext h.1 h.2)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm x))) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm y)))

private theorem first (a b : Point) : chart a b a = E107PentagonRectangle.A := by
  apply Prod.ext <;> simp [chart,orient,E107PentagonRectangle.A]

private theorem second {a b : Point} (diff : a ≠ b) : chart a b b = E107PentagonRectangle.B := by
  have pos := length_pos diff
  apply Prod.ext
  · change ((b.1-a.1)*(b.1-a.1)+(b.2-a.2)*(b.2-a.2))/lengthSq a b = 1
    simp only [←sq]
    exact div_self pos.ne'
  · simp [chart,orient,E107PentagonRectangle.B,mul_comm]

private theorem orient_chart {a b : Point} (diff : a ≠ b) (r s t : Point) :
    orient (chart a b r) (chart a b s) (chart a b t) = orient r s t / lengthSq a b := by
  have nz := (length_pos diff).ne'
  dsimp [chart,orient]
  field_simp
  unfold lengthSq
  ring

private theorem positive_chart {a b : Point} (diff : a ≠ b) (r s t : Point) :
    0 < orient (chart a b r) (chart a b s) (chart a b t) ↔ 0 < orient r s t := by
  rw [orient_chart diff]
  exact div_pos_iff_of_pos_right (length_pos diff)

noncomputable def coordinates (p : I → Point) : Point → Point := chart (p 0) (p 1)

def InWindow (p : I → Point) (i : Fin 4) (x : Point) : Prop :=
  InRect (coordinates p (p (front i).1)) (coordinates p (p (front i).2.2)) (coordinates p x)

def Increasing (p : I → Point) (x y : Point) : Prop :=
  Increases (coordinates p x) (coordinates p y)

private theorem window {p : I → Point} {s : Word} (fit : Fits p s)
    {x y : Point} (hx : 0 < orient (p 0) x (p 1)) (hy : 0 < orient (p 0) y (p 1)) (i : Fin 4) :
    passes p x y (front i) ↔ InWindow p i x ∧ InWindow p i y ∧ Increasing p x y := by
  let a := p 0
  let b := p 1
  have diff : a ≠ b := by
    intro e
    change 0 < orient a x b at hx
    rw [e] at hx
    simp [orient] at hx
  have transport (q r v : Point) := positive_chart diff q r v
  have isFirst : coordinates p a = E107PentagonRectangle.A := first a b
  have isSecond : coordinates p b = E107PentagonRectangle.B := second diff
  have below (z : Point) (hz : 0 < orient a z b) : (coordinates p z).2 < 0 := by
    have h : orient a b z = -orient a z b := by unfold orient; ring
    exact div_neg_of_neg_of_pos (h.trans_lt (neg_lt_zero.mpr hz)) (length_pos diff)
  have valid := E107ResidualPentagons.front_triple i
  have high (j : I) (hj : 2 ≤ j.val) : 0 < (coordinates p (p j)).2 :=
    div_pos (E107ResidualPentagons.above fit j hj) (length_pos diff)
  let u := p (front i).1
  let w := p (front i).2.2
  have tests := E107PentagonRectangle.tests_iff_rectangle
    (high _ valid.1) (high _ (valid.1.trans (Nat.le_of_lt (valid.2.1.trans valid.2.2)))) (below x hx) (below y hy)
  change (0<orient a x y ∧ 0<orient x y b ∧ 0<orient a x w ∧ 0<orient y b u) ↔ _
  rw [←transport a x y,←transport x y b,←transport a x w,←transport y b u]
  change (0<orient (coordinates p a) (coordinates p x) (coordinates p y) ∧
    0<orient (coordinates p x) (coordinates p y) (coordinates p b) ∧
    0<orient (coordinates p a) (coordinates p x) (coordinates p w) ∧
    0<orient (coordinates p y) (coordinates p b) (coordinates p u)) ↔ _
  rw [isFirst,isSecond]
  exact tests

/-- The two arbitrary opposite points extend an anchored pentagon if and
only if they lie in one of four rectangles and are strictly comparable
in the product order of the two intercept coordinates. -/
theorem pair_iff {p : I → Point} {s : Word} (fit : Fits p s) (res : encode s ∈ noHexCodes)
    {x y : Point} (gp : PairRegular p x y) (hx : 0 < orient (p 0) x (p 1))
    (hy : 0 < orient (p 0) y (p 1)) :
    HasPentagonPair p x y ↔ ∃ i : Fin 4, InWindow p i x ∧ InWindow p i y ∧
      (Increasing p x y ∨ Increasing p y x) := by
  rw [E107ResidualPentagons.unordered_iff fit res gp hx hy]
  constructor
  · rintro ⟨i,hit|hit⟩
    · obtain ⟨one,two,inc⟩ := (window fit hx hy i).mp hit
      exact ⟨i,one,two,Or.inl inc⟩
    · obtain ⟨two,one,inc⟩ := (window fit hy hx i).mp hit
      exact ⟨i,one,two,Or.inr inc⟩
  · rintro ⟨i,one,two,forward|backward⟩
    · exact ⟨i,Or.inl ((window fit hx hy i).mpr ⟨one,two,forward⟩)⟩
    · exact ⟨i,Or.inr ((window fit hy hx i).mpr ⟨two,one,backward⟩)⟩

/-- For any number of opposite points, avoiding this kind of convex
seven is exactly the condition that the points in each rectangle form an
antichain. This includes every placement of the thirteen opposite points. -/
theorem avoiding_iff_antichains {n : ℕ} {p : I → Point} {s : Word} (fit : Fits p s)
    (res : encode s ∈ noHexCodes) (old : Fin n → Point)
    (gp : ∀ i j, i ≠ j → PairRegular p (old i) (old j))
    (opposite : ∀ i, 0 < orient (p 0) (old i) (p 1)) :
    (¬∃ i j, i ≠ j ∧ HasPentagonPair p (old i) (old j)) ↔
    ∀ k : Fin 4, ∀ i j, i ≠ j → InWindow p k (old i) → InWindow p k (old j) →
      ¬Increasing p (old i) (old j) := by
  constructor
  · intro avoid k i j ij one two inc
    exact avoid ⟨i,j,ij,(pair_iff fit res (gp i j ij) (opposite i) (opposite j)).mpr
      ⟨k,one,two,Or.inl inc⟩⟩
  · rintro avoid ⟨i,j,ij,hit⟩
    obtain ⟨k,one,two,forward|backward⟩ := (pair_iff fit res (gp i j ij) (opposite i) (opposite j)).mp hit
    · exact avoid k i j ij one two forward
    · exact avoid k j i ij.symm two one backward

#print axioms pair_iff
#print axioms avoiding_iff_antichains
end E107ResidualRectangles
