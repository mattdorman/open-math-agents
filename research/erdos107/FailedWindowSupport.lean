import FailedWindowRectangle

/-! # An opposite-edge hexagon from a central turn and one flanking turn

A positive central turn need only be continued on one side to give four
rays in convex position with both anchors. This is a different outcome
from the two stationary sevens supplied by three successful windows.
-/
namespace E107FailedWindowSupport
open E107SignedSplit E107FailedWindow

/-- The two anchors and four labels form a convex six. The strict height
condition for all four labels makes the line through the anchors a
supporting line of this hexagon. -/
def SupportedSix {n} (a c : Point) (p : Fin n → Point) : Prop :=
  ∃ f : Fin 4 → Fin n, StrictMono f ∧ (∀ i, 0 < area a c (p (f i))) ∧
    ConvexIndependent ℝ (Fin.cons a (Fin.cons c (p ∘ f)))

private def Turns {n} (p : Fin n → Point) : Prop :=
  ∀ i j k, i<j → j<k → 0 < area (p i) (p j) (p k)

private theorem prepend {n} {p : Fin n → Point} {a : Point}
    (angular : ∀ i j, i<j → 0 < area a (p i) (p j)) (inner : Turns p) : Turns (Fin.cons a p) := by
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
      exact angular _ _ jk | exact inner _ _ _ ij jk

private def cyc (i j k : Fin 6) : Prop := (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
private instance (i j k : Fin 6) : Decidable (cyc i j k) := by unfold cyc;infer_instance
private def prev : Fin 6 → Fin 6 := ![5,0,1,2,3,4]
private def next : Fin 6 → Fin 6 := ![1,2,3,4,5,0]

private theorem diagonal_pattern : ∀ i, cyc (prev i) i (next i) ∧
    ∀ j, j ≠ i → j=prev i ∨ j=next i ∨ cyc (prev i) (next i) j := by decide +kernel

private theorem convex_six {p : Fin 6 → Point} (turn : Turns p) : ConvexIndependent ℝ p := by
  have cycle (a b c : Point) : area a b c = area b c a := by unfold area;ring
  have pos {i j k : Fin 6} (h : cyc i j k) : 0 < area (p i) (p j) (p k) := by
    rcases h with ⟨ij,jk⟩ | ⟨jk,ki⟩ | ⟨ki,ij⟩
    · exact turn _ _ _ ij jk
    · rw [cycle];exact turn _ _ _ jk ki
    · rw [←cycle (p k) (p i) (p j)];exact turn _ _ _ ki ij
  intro S i inside
  by_contra outside
  let a := p (prev i)
  let b := p (next i)
  have negative : area a b (p i) < 0 := by
    have id : area a b (p i) = -(area a (p i) b) := by unfold area;ring
    rw [id]; exact neg_neg_of_pos (pos (diagonal_pattern i).1)
  let H : Set Point := {z | 0 ≤ area a b z}
  have convex : Convex ℝ H := by
    intro x hx y hy s t hs ht sum
    have affine : area a b (s • x + t • y) = s * area a b x + t * area a b y := by
      change (b.1-a.1)*(s*x.2+t*y.2-a.2)-(b.2-a.2)*(s*x.1+t*y.1-a.1) = _
      unfold area; rw [show t=1-s by linarith];ring
    change 0 ≤ area a b (s • x + t • y)
    rw [affine]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  have subset : p '' S ⊆ H := by
    rintro _ ⟨j,hj,rfl⟩
    change 0 ≤ area a b (p j)
    rcases (diagonal_pattern i).2 j (fun eq => outside (eq ▸ hj)) with left|right|order
    · simp [left,a,b,area]
    · simp [right,a,b,area,mul_comm]
    · exact (pos order).le
  exact negative.not_ge (convexHull_min subset convex inside)

private theorem two_turns {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (f : Fin 4 → Fin n) (inc : StrictMono f) (away : (∀ i, f i ≠ u) ∨ (∀ i, f i ≠ v))
    (one : 0 < area (p (f 0)) (p (f 1)) (p (f 2)))
    (two : 0 < area (p (f 1)) (p (f 2)) (p (f 3))) : SupportedSix a c p := by
  let y := p ∘ f
  have atA (i j : Fin 4) (ij : i < j) : 0 < area a (y i) (y j) := h.first _ _ (inc ij)
  have atC (i j : Fin 4) (ij : i < j) : 0 < area c (y i) (y j) := by
    apply h.second _ _ (inc ij)
    exact away.imp (fun a => a i) (fun a => a j)
  obtain ⟨mid₁,mid₂⟩ := E107WindowCriterion.interpolate_four a (y 0) (y 1) (y 2) (y 3)
    (atA 1 2 (by decide)) (atA 1 3 (by decide)) (atA 0 1 (by decide)) (atA 2 3 (by decide))
    (atA 0 2 (by decide)) one two
  have turns : Turns y := by
    intro i j k ij jk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact one | exact two | exact mid₁ | exact mid₂ | (exfalso;revert ij jk;decide)
  let tail : Fin 5 → Point := Fin.cons c y
  have rays (i j : Fin 5) (ij : i<j) : 0 < area a (tail i) (tail j) := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [tail,Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
      first | exact (Fin.not_lt_zero _ ij).elim | exact h.height _ | exact atA _ _ ij
  exact ⟨f,inc,fun i => h.height _,convex_six (prepend rays (prepend atC turns))⟩

private theorem avoids {n} {u v twin : Fin n} (uv : u < v) (h : twin=u ∨ twin=v)
    (f : Fin 4 → Fin n) (types : ∀ i, f i < u ∨ f i = twin ∨ v < f i) :
    (∀ i, f i ≠ u) ∨ (∀ i, f i ≠ v) := by
  rcases h with rfl | rfl
  · right; intro i
    rcases types i with left|eq|right
    · exact (left.trans uv).ne
    · exact eq ▸ uv.ne
    · exact right.ne'
  · left; intro i
    rcases types i with left|eq|right
    · exact left.ne
    · exact eq ▸ uv.ne'
    · exact (uv.trans right).ne'

/-- This criterion allows either swapped point and only one available
flanking turn. The other flank may have no eligible labels. -/
theorem supported_if_continued {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) {k twin r : Fin n} (ku : k < u) (vr : v < r) (name : twin=u ∨ twin=v)
    (middle : 0 < area (p k) (p twin) (p r))
    (extend : (∃ l, l < k ∧ 0 < area (p l) (p k) (p twin)) ∨
      (∃ t, r < t ∧ 0 < area (p twin) (p r) (p t))) : SupportedSix a c p := by
  obtain ⟨low,high⟩ : k < twin ∧ twin < r := by
    rcases name with rfl|rfl; exacts [⟨ku,uv.trans vr⟩,⟨ku.trans uv,vr⟩]
  rcases extend with ⟨l,lk,one⟩ | ⟨t,rt,two⟩
  · let f : Fin 4 → Fin n := ![l,k,twin,r]
    have inc : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i <;> first | exact lk | exact low | exact high
    refine two_turns h f inc (avoids uv name f ?_) one middle
    intro i; fin_cases i
    exacts [Or.inl (lk.trans ku),Or.inl ku,Or.inr (Or.inl rfl),Or.inr (Or.inr vr)]
  · let f : Fin 4 → Fin n := ![k,twin,r,t]
    have inc : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i <;> first | exact low | exact high | exact rt
    refine two_turns h f inc (avoids uv name f ?_) middle two
    intro i; fin_cases i
    exacts [Or.inl ku,Or.inr (Or.inl rfl),Or.inr (Or.inr vr),Or.inr (Or.inr (vr.trans rt))]

/-- Absence of the opposite-edge hexagon excludes whole rows and columns
of central positive turns, separately for each twin. -/
theorem no_support_central {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) (none : ¬SupportedSix a c p) {k twin r : Fin n} (ku : k < u) (vr : v < r)
    (name : twin=u ∨ twin=v)
    (extend : (∃ l, l < k ∧ 0 < area (p l) (p k) (p twin)) ∨
      (∃ t, r < t ∧ 0 < area (p twin) (p r) (p t))) : area (p k) (p twin) (p r) < 0 := by
  apply lt_of_le_of_ne (le_of_not_gt (fun pos => none (supported_if_continued h uv ku vr name pos extend)))
  rcases name with rfl|rfl; exacts [h.regular _ _ _ ku (uv.trans vr),h.regular _ _ _ (ku.trans uv) vr]

#print axioms supported_if_continued
#print axioms no_support_central
end E107FailedWindowSupport
