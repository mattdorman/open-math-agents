import LocalSwapSurvivor

/-! # A single turn decides a six-point exchange window

The two endpoints see four points on the same side of their line. If their
linear angular orders differ by one adjacent exchange, one oriented area
decides whether the six labels admit a recursive homogeneous split.
-/
namespace E107WindowCriterion
open E107SixPointSplit E107SignedSplit

private def pair : Tree := .cut true true .leaf .leaf

private def witness (s : Fin 3) : Tree :=
  .cut true true .leaf
    ((![Tree.cut true true (.cut true false .leaf pair) pair,
       Tree.cut true true (.cut true false pair pair) .leaf,
       Tree.cut true false (.cut true true .leaf pair) pair] : Fin 3 → Tree) s)

/-- The positive turn convention uses the leaf order of the two endpoints
followed by the four rays at the first endpoint. -/
private def model (s : Fin 3) (i j k : ℕ) : Bool :=
  if i == 0 then true
  else if i == 1 then !(j == s.val + 2 && k == s.val + 3)
  else if s == 0 then true
  else if s == 1 then !(i == 2 && j == 3 && k == 4)
  else !(j == 4 && k == 5)

private theorem tree_size : ∀ s, (witness s).size = 6 := by decide +kernel

private instance instMixed (C : Color) (A B : Finset ℕ) (u v : Bool) : Decidable (Mixed C A B u v) := by
  unfold Mixed
  infer_instance

private def decTree (C : Color) : (T : Tree) → (start : ℕ) → Decidable (T.Consistent C start)
  | .leaf, _ => isTrue trivial
  | .cut s t l r, start =>
    letI := decTree C l start
    letI := decTree C r (start+l.size)
    inferInstanceAs (Decidable (Mixed C (l.span start) (r.span (start+l.size)) s t ∧
      l.Consistent C start ∧ r.Consistent C (start+l.size)))

private instance instWitness (s : Fin 3) : Decidable ((witness s).Consistent (model s) 0) :=
  decTree (model s) (witness s) 0

private theorem tree_ok : ∀ s : Fin 3, (witness s).Consistent (model s) 0 := by decide +kernel

private theorem agrees_on_tree {C D : Color} (T : Tree) (n : ℕ)
    (eq : ∀ i j k, n ≤ i → i < j → j < k → k < n + T.size → C i j k = D i j k)
    (valid : T.Consistent D n) : T.Consistent C n := by
  induction T generalizing n with
  | leaf => trivial
  | cut s t l r ihl ihr =>
    obtain ⟨mixed, left, right⟩ := valid
    refine ⟨⟨?_,?_⟩,ihl n ?_ left,ihr (n+l.size) ?_ right⟩
    · intro i hi j hj k hk ij
      obtain ⟨ni,_⟩ := Finset.mem_Ico.mp hi
      obtain ⟨_,jl⟩ := Finset.mem_Ico.mp hj
      obtain ⟨lk,kr⟩ := Finset.mem_Ico.mp hk
      exact (eq i j k ni ij (jl.trans_le lk) (by simp only [Tree.size]; omega)).trans
        (mixed.1 i hi j hj k hk ij)
    · intro i hi j hj k hk jk
      obtain ⟨ni,il⟩ := Finset.mem_Ico.mp hi
      obtain ⟨lj,_⟩ := Finset.mem_Ico.mp hj
      obtain ⟨_,kr⟩ := Finset.mem_Ico.mp hk
      exact (eq i j k ni (il.trans_le lj) jk (by simp only [Tree.size]; omega)).trans
        (mixed.2 i hi j hj k hk jk)
    · intro i j k ni ij jk kl
      exact eq i j k ni ij jk (by simp only [Tree.size]; omega)
    · intro i j k ni ij jk kr
      exact eq i j k (by omega) ij jk (by simp only [Tree.size]; omega)

private theorem has_cut {F : Type*} [CommRing F] [LinearOrder F] (q : Role → F × F) (s : Fin 3)
    (agrees : ∀ i j k : Role, i < j → j < k →
      decide (0 < area (q i) (q j) (q k)) = model s i j k) : Separated q := by
  refine ⟨witness s, Equiv.refl Role, tree_size s, ?_⟩
  apply agrees_on_tree _ _ _ (tree_ok s)
  intro i j k _ ij jk bound
  rw [tree_size] at bound
  have hi : i < 6 := by omega
  have hj : j < 6 := by omega
  have hk : k < 6 := by omega
  change decide (0 < area (q ⟨i%6,_⟩) (q ⟨j%6,_⟩) (q ⟨k%6,_⟩)) = _
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
    using agrees ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ij jk

private theorem swap_last {F} [CommRing F] (a b c : F×F) : area a c b = -area a b c := by unfold area;ring

/-- The line through the exchanged rays separates the earlier rays from
the later ones, in the order at the first endpoint. -/
theorem outer_turn {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {a c u v x : F × F} (height : 0 < area a c u) (positive : 0 < area a u v)
    (negative : area c u v < 0) (first : 0 < area a u x) (second : 0 < area c u x) :
    0 < area u v x := by
  have id : area a c u * area u v x =
      area a u v * area c u x - area c u v * area a u x := by unfold area; ring
  exact (mul_pos_iff_of_pos_left height).mp (id.trans_gt
    (sub_pos.mpr ((mul_neg_of_neg_of_pos negative first).trans (mul_pos positive second))))

theorem inner_turn {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {a c u v x : F × F} (height : 0 < area a c u) (positive : 0 < area a u v)
    (negative : area c u v < 0) (first : 0 < area a x u) (second : 0 < area c x u) :
    area x u v < 0 := by
  have id : area a c u * area x u v =
      area c u v * area a x u - area a u v * area c x u := by unfold area; ring
  by_contra h
  have nn := mul_nonneg height.le (le_of_not_gt h)
  rw [id] at nn
  exact (sub_neg.mpr ((mul_neg_of_neg_of_pos negative first).trans (mul_pos positive second))).not_ge nn

/-- In increasing angular order from h, a positive final turn forces the
other two turns when the first turn is positive. -/
theorem interpolate_four (h a b c d : ℝ×ℝ) (bc : 0 < area h b c) (bd : 0 < area h b d)
    (ab : 0 < area h a b) (cd : 0 < area h c d) (ac : 0 < area h a c)
    (fst : 0 < area a b c) (last : 0 < area b c d) :
    0 < area a b d ∧ 0 < area a c d := by
  have one : area h b c * area a b d = area h b d * area a b c + area h a b * area b c d := by unfold area; ring
  have two : area h b c * area a c d = area h c d * area a b c + area h a c * area b c d := by unfold area; ring
  exact ⟨(mul_pos_iff_of_pos_left bc).mp (one.trans_gt (add_pos (mul_pos bd fst) (mul_pos ab last))),
    (mul_pos_iff_of_pos_left bc).mp (two.trans_gt (add_pos (mul_pos cd fst) (mul_pos ac last)))⟩

private theorem fill_mid (h a b c d : ℝ×ℝ) (ab : 0 < area h a b) (ac : 0 < area h a c)
    (ad : 0 < area h a d) (fst : area a b c < 0) (mid : 0 < area a b d) : 0 < area a c d := by
  have id : area h a b * area a c d = area h a c * area a b d - area h a d * area a b c := by unfold area; ring
  exact (mul_pos_iff_of_pos_left ab).mp (id.trans_gt
    (sub_pos.mpr ((mul_neg_of_pos_of_neg ad fst).trans (mul_pos ac mid))))

private theorem fill_start (h a b c d : ℝ×ℝ) (bd : 0 < area h b d) (bc : 0 < area h b c)
    (ab : 0 < area h a b) (mid : 0 < area a b d) (last : area b c d < 0) : 0 < area a b c := by
  have id : area h b d * area a b c = area h b c * area a b d - area h a b * area b c d := by unfold area; ring
  exact (mul_pos_iff_of_pos_left bd).mp (id.trans_gt
    (sub_pos.mpr ((mul_neg_of_pos_of_neg ab last).trans (mul_pos bc mid))))

structure Frame (q : Role → ℝ×ℝ) (s : Fin 3) : Prop where
  height : ∀ i, 0 < area (q 0) (q 1) (q (ray i))
  first : ∀ i j, i < j → 0 < area (q 0) (q (ray i)) (q (ray j))
  second : ∀ i j, i < j → 0 < area (q 1) (q (ray (exchange s i))) (q (ray (exchange s j)))

/-- For the first pair choose the last three rays. At the other two swap
positions choose the first, second, and fourth ray. -/
def determining (q : Role → ℝ×ℝ) (s : Fin 3) : ℝ :=
  (![area (q 3) (q 4) (q 5),area (q 2) (q 3) (q 5),area (q 2) (q 3) (q 5)] : Fin 3 → ℝ) s

private theorem perm_rules :
    (∀ (s : Fin 3) (i : Fin 4), exchange s (exchange s i) = i) ∧
    (∀ s : Fin 3, exchange s s.succ < exchange s s.castSucc) ∧
    (∀ (s : Fin 3) (i : Fin 4), i < s.castSucc → exchange s i < exchange s s.castSucc) ∧
    (∀ (s : Fin 3) (i : Fin 4), s.succ < i → exchange s s.castSucc < exchange s i) ∧
    (∀ (s : Fin 3) (i j : Fin 4), i < j →
      decide (exchange s i < exchange s j) = model s 1 (ray i) (ray j)) := by decide +kernel

private theorem second_pos {q s} (h : Frame q s) {i j : Fin 4} (order : exchange s i < exchange s j) :
    0 < area (q 1) (q (ray i)) (q (ray j)) := by
  simpa only [perm_rules.1] using h.second (exchange s i) (exchange s j) order

private theorem second_negative {q s} (h : Frame q s) :
    area (q 1) (q (ray s.castSucc)) (q (ray s.succ)) < 0 := by
  rw [swap_last]
  exact neg_neg_of_pos (second_pos h (perm_rules.2.1 s))

private theorem before {q s} (h : Frame q s) {i : Fin 4} (hi : i < s.castSucc) :
    area (q (ray i)) (q (ray s.castSucc)) (q (ray s.succ)) < 0 :=
  inner_turn (h.height _) (h.first _ _ (by exact s.castSucc_lt_succ)) (second_negative h)
    (h.first _ _ hi) (second_pos h (perm_rules.2.2.1 _ _ hi))

private theorem after {q s} (h : Frame q s) {i : Fin 4} (hi : s.succ < i) :
    0 < area (q (ray s.castSucc)) (q (ray s.succ)) (q (ray i)) :=
  outer_turn (h.height _) (h.first _ _ (by exact s.castSucc_lt_succ)) (second_negative h)
    (h.first _ _ (s.castSucc_lt_succ.trans hi)) (second_pos h (perm_rules.2.2.2.1 _ _ hi))

private structure SideSigns (q : Role → ℝ×ℝ) (s : Fin 3) : Prop where
  s012 : decide (0 < area (q 2) (q 3) (q 4)) = model s 2 3 4
  s013 : decide (0 < area (q 2) (q 3) (q 5)) = model s 2 3 5
  s023 : decide (0 < area (q 2) (q 4) (q 5)) = model s 2 4 5
  s123 : decide (0 < area (q 3) (q 4) (q 5)) = model s 3 4 5

private theorem sign_word {q s} (h : Frame q s) (good : 0 < determining q s) : SideSigns q s := by
  fin_cases s
  · have fst := after h (i:=2) (by decide)
    have last : 0 < area (q 3) (q 4) (q 5) := good
    have inner := interpolate_four (q 0) (q 2) (q 3) (q 4) (q 5) (h.first 1 2 (by decide))
      (h.first 1 3 (by decide)) (h.first 0 1 (by decide)) (h.first 2 3 (by decide))
      (h.first 0 2 (by decide)) fst last
    exact ⟨decide_eq_true fst,decide_eq_true inner.1,decide_eq_true inner.2,decide_eq_true last⟩
  · have fst := before h (i:=0) (by decide)
    have middle : 0 < area (q 2) (q 3) (q 5) := good
    have last := after h (i:=3) (by decide)
    have mid₂ := fill_mid (q 0) (q 2) (q 3) (q 4) (q 5) (h.first 0 1 (by decide))
      (h.first 0 2 (by decide)) (h.first 0 3 (by decide)) fst middle
    exact ⟨decide_eq_false fst.not_gt,decide_eq_true middle,decide_eq_true mid₂,decide_eq_true last⟩
  · have mid₂ := before h (i:=0) (by decide)
    have last := before h (i:=1) (by decide)
    have middle : 0 < area (q 2) (q 3) (q 5) := good
    have fst := fill_start (q 0) (q 2) (q 3) (q 4) (q 5) (h.first 1 3 (by decide))
      (h.first 1 2 (by decide)) (h.first 0 1 (by decide)) middle last
    exact ⟨decide_eq_true fst,decide_eq_true middle,decide_eq_false mid₂.not_gt,decide_eq_false last.not_gt⟩

private theorem side_agrees {q s} (h : SideSigns q s) (i j k : Fin 4) (ij : i < j) (jk : j < k) :
    decide (0 < area (q (ray i)) (q (ray j)) (q (ray k))) = model s (ray i) (ray j) (ray k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact h.s012 | exact h.s013 | exact h.s023 | exact h.s123 | (exfalso; revert ij jk; decide)

private theorem at_second {q s} (h : Frame q s) (i j : Fin 4) (ij : i < j) :
    decide (0 < area (q 1) (q (ray i)) (q (ray j))) = model s 1 (ray i) (ray j) := by
  rw [←perm_rules.2.2.2.2 s i j ij]
  rcases lt_or_gt_of_ne ((exchange s).injective.ne ij.ne) with f|g
  · rw [decide_eq_true f,decide_eq_true (second_pos h f)]
  · have neg : area (q 1) (q (ray i)) (q (ray j)) < 0 := by
      rw [swap_last];exact neg_neg_of_pos (second_pos h g)
    rw [decide_eq_false g.not_gt,decide_eq_false neg.not_gt]

private def project (i : Role) (h : 2 ≤ i.val) : Fin 4 := ⟨i.val-2, by omega⟩

private theorem restore (i : Role) (h : 2 ≤ i.val) : ray (project i h) = i := by
  apply Fin.ext; simp only [ray,project];omega

private theorem project_lt (i j : Role) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (ij : i < j) :
    project i hi < project j hj := by
  change i.val < j.val at ij
  change i.val-2 < j.val-2
  omega

private theorem frame_agrees {q s} (h : Frame q s) (words : SideSigns q s)
    (i j k : Role) (ij : i < j) (jk : j < k) :
    decide (0 < area (q i) (q j) (q k)) = model s i j k := by
  have ijv : i.val < j.val := ij
  have jkv : j.val < k.val := jk
  have hk : 2 ≤ k.val := by omega
  by_cases z : i.val = 0
  · have zi : i = 0 := Fin.ext z
    subst i
    by_cases o : j.val = 1
    · have oj : j = 1 := Fin.ext o
      subst j
      have hh := h.height (project k hk)
      rw [restore] at hh
      exact decide_eq_true hh
    · have hj : 2 ≤ j.val := by omega
      have hh := h.first _ _ (project_lt _ _ hj hk jk)
      rw [restore,restore] at hh
      exact decide_eq_true hh
  · by_cases o : i.val = 1
    · have oi : i = 1 := Fin.ext o
      subst i
      have hj : 2 ≤ j.val := by omega
      have hh := at_second h _ _ (project_lt _ _ hj hk jk)
      rwa [restore,restore] at hh
    · have hi : 2 ≤ i.val := by omega
      have hj : 2 ≤ j.val := by omega
      have hh := side_agrees words _ _ _ (project_lt _ _ hi hj ij) (project_lt _ _ hj hk jk)
      rwa [restore,restore,restore] at hh

/-- A single nonzero turn determines the complete cut test for this window.
Its positive case has a cut tree in the original order of the six labels. -/
theorem cut_iff {q s} (h : Frame q s) (nz : determining q s ≠ 0) :
    Separated q ↔ 0 < determining q s := by
  constructor
  · intro cut
    apply lt_of_le_of_ne _ nz.symm
    fin_cases s
    · exact turn_after_deleting_outer q cut 0 h.height h.first h.second
    · exact turn_after_deleting_inner q cut 1 h.height h.first h.second
    · exact turn_after_deleting_outer q cut 2 h.height h.first h.second
  · intro good
    exact has_cut q s (frame_agrees h (sign_word h good))

#print axioms cut_iff
#print axioms outer_turn
#print axioms inner_turn
end E107WindowCriterion
