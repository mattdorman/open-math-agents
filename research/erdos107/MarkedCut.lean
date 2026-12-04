import SignedSplitCapacity

/-! # Geometric soundness of a marked homogeneous cut

An order edge requires every occurrence of its first color to precede every
occurrence of its second color. A positive prescribed triple with its third
color across a homogeneous cut forces an order between the two colors in
the same child. These necessary child orders can be computed on seven
colors, including colors with multiple occurrences.
-/
namespace E107MarkedCut
open Finset E107SignedSplit

abbrev Mark := Fin 7
abbrev Counts := Mark → ℕ
abbrev OrderRel := Mark → Mark → Bool
abbrev PosTriples := Mark → Mark → Mark → Bool

def freq (S : Finset ℕ) (tag : ℕ → Mark) : Counts :=
  fun i => (S.filter (fun x => tag x = i)).card

structure Coloring {F : Type*} [CommRing F] [LinearOrder F] (p : ℕ → F × F)
    (S : Finset ℕ) (tag : ℕ → Mark) (pos : PosTriples) (rel : OrderRel) (n : Counts) : Prop where
  counts : ∀ i, freq S tag i = n i
  order : ∀ x ∈ S, ∀ y ∈ S, rel (tag x) (tag y) = true → x < y
  turns : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, pos (tag x) (tag y) (tag z) = true →
    0 < area (p x) (p y) (p z)

def childRel (pos : PosTriples) (rel : OrderRel) (here other : Counts) (b : Bool) : OrderRel :=
  fun i j => decide (0 < here i ∧ 0 < here j ∧
    (rel i j = true ∨ ∃ k : Mark, 0 < other k ∧ (if b then pos i j k else pos j i k) = true))

/-- A pre-existing edge runs from a right label to a left label. -/
def backEdge (rel : OrderRel) (left right : Counts) : Bool :=
  decide (∃ i j : Mark, 0 < right i ∧ 0 < left j ∧ rel i j = true)

/-- Both directions of an edge between present colors occur, including loops. -/
def mutualEdge (rel : OrderRel) (n : Counts) : Bool :=
  decide (∃ i j : Mark, 0 < n i ∧ 0 < n j ∧ rel i j = true ∧ rel j i = true)

theorem freq_pos {S : Finset ℕ} {tag : ℕ → Mark} {i : Mark} :
    0 < freq S tag i ↔ ∃ x ∈ S, tag x = i := by
  simp only [freq,card_pos,Finset.Nonempty,mem_filter]

theorem sum_freq (S : Finset ℕ) (tag : ℕ → Mark) : ∑ i, freq S tag i = S.card := by
  exact (card_eq_sum_card_fiberwise (f := tag) (s := S) (t := univ) (fun _ _ => mem_univ _)).symm

theorem freq_union {A B : Finset ℕ} (tag : ℕ → Mark) (sep : Disjoint A B) (i : Mark) :
    freq (A ∪ B) tag i = freq A tag i + freq B tag i := by
  unfold freq
  rw [filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))]

section
variable {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
variable {p : ℕ → F × F} {tag : ℕ → Mark} {pos : PosTriples} {rel : OrderRel}

omit [IsStrictOrderedRing F] in
theorem Coloring.no_mutual {S : Finset ℕ} {n : Counts} (ok : Coloring p S tag pos rel n) :
    mutualEdge rel n = false := by
  apply decide_eq_false
  rintro ⟨i,j,hi,hj,ij,ji⟩
  obtain ⟨x,hx,tx⟩ := freq_pos.mp ((ok.counts i).symm ▸ hi)
  obtain ⟨y,hy,ty⟩ := freq_pos.mp ((ok.counts j).symm ▸ hj)
  exact (ok.order x hx y hy (by simpa [tx,ty] using ij)).asymm
    (ok.order y hy x hx (by simpa [tx,ty] using ji))

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem swap (u v w : F × F) : area v u w = -area u v w := by unfold area; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem cycle (u v w : F × F) : area w u v = area u v w := by unfold area; ring

/-- The same positive cyclic triple gives the within-child order whether
the exterior point lies to the left or to the right. -/
private theorem infer_order {S : Finset ℕ} {x y z : ℕ} {b : Bool}
    (hx : x ∈ S) (hy : y ∈ S)
    (sign : ∀ i ∈ S, ∀ j ∈ S, i < j → decide (0 < area (p i) (p j) (p z)) = b)
    (positive : if b then 0 < area (p x) (p y) (p z) else 0 < area (p y) (p x) (p z)) :
    x < y := by
  rcases lt_trichotomy x y with h | eq | h
  · exact h
  · subst y
    cases b <;> simp [area] at positive
  · cases b
    · exact ((of_decide_eq_false (sign y hy x hx h)) positive).elim
    · have rev := of_decide_eq_true (sign y hy x hx h)
      rw [swap] at rev
      exact (positive.not_gt (neg_pos.mp rev)).elim

private theorem child_coloring {A B S : Finset ℕ} {n : Counts} {b : Bool}
    (ok : Coloring p S tag pos rel n) (subA : A ⊆ S) (subB : B ⊆ S)
    (sign : ∀ k ∈ B, ∀ i ∈ A, ∀ j ∈ A, i < j → decide (0 < area (p i) (p j) (p k)) = b) :
    Coloring p A tag pos (childRel pos rel (freq A tag) (freq B tag) b) (freq A tag) := by
  refine ⟨fun _ => rfl,?_,fun x hx y hy z hz => ok.turns x (subA hx) y (subA hy) z (subA hz)⟩
  intro x hx y hy edge
  rcases (of_decide_eq_true edge).2.2 with prior | ⟨k,hk,need⟩
  · exact ok.order x (subA hx) y (subA hy) prior
  obtain ⟨z,hz,tz⟩ := freq_pos.mp hk
  apply infer_order hx hy (sign z hz)
  cases b
  · exact ok.turns y (subA hy) x (subA hx) z (subB hz) (by simpa [tz] using need)
  · exact ok.turns x (subA hx) y (subA hy) z (subB hz) (by simpa [tz] using need)

theorem Coloring.cut {s t : Bool} {L R : Tree} {start : ℕ} {n : Counts}
    (ok : Coloring p ((Tree.cut s t L R).span start) tag pos rel n)
    (signs : (Tree.cut s t L R).Consistent (turnColor p) start) :
    let A := L.span start
    let B := R.span (start + L.size)
    let lc := freq A tag
    let rc := freq B tag
    (∀ i, lc i + rc i = n i) ∧ (∑ i, lc i) = L.size ∧ (∑ i, rc i) = R.size ∧
    backEdge rel lc rc = false ∧
    Coloring p A tag pos (childRel pos rel lc rc s) lc ∧
    Coloring p B tag pos (childRel pos rel rc lc t) rc := by
  let A := L.span start
  let B := R.span (start + L.size)
  have ordered : ∀ x ∈ A, ∀ y ∈ B, x < y := by
    intro x hx y hy
    exact (mem_Ico.mp hx).2.trans_le (mem_Ico.mp hy).1
  have dis : Disjoint A B := disjoint_left.mpr (fun _ a b => (ordered _ a _ b).false)
  rw [Tree.span_cut] at ok
  obtain ⟨mixed,_,_⟩ := signs
  refine ⟨fun i => (freq_union tag dis i).symm.trans (ok.counts i),?_,?_,?_,?_,?_⟩
  · simp [sum_freq,Tree.span]
  · simp [sum_freq,Tree.span]
  · apply decide_eq_false
    rintro ⟨i,j,hi,hj,edge⟩
    obtain ⟨y,hy,ty⟩ := freq_pos.mp hi
    obtain ⟨x,hx,tx⟩ := freq_pos.mp hj
    exact (ordered _ hx _ hy).asymm
      (ok.order y (mem_union_right _ hy) x (mem_union_left _ hx) (by simpa [tx,ty] using edge))
  · exact child_coloring ok subset_union_left subset_union_right (fun k hk i hi j hj ij => mixed.1 i hi j hj k hk ij)
  · apply child_coloring ok subset_union_right subset_union_left
    intro k hk i hi j hj ij
    simpa only [turnColor,cycle (p i) (p j) (p k)] using mixed.2 k hk i hi j hj ij

end

#print axioms Coloring.cut
#print axioms Coloring.no_mutual
#print axioms sum_freq
end E107MarkedCut
