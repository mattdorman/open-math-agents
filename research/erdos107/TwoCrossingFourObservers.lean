import TwoCrossingCones

/-! One or two crossing segments force a stationary heptagon when four
specified old observers and the published seed coordinates are retained. -/
namespace E107TwoCrossingCones
open Finset
open E107MutationSaturation (Point orient)
open E107WedgeTen (I pt plane turn afterPoint wingLabel)
open scoped Classical

private def slope (r : I) (i : Fin 17) : ℚ :=
  ((afterPoint (wingLabel i)).1-(afterPoint r).1 : ℤ) / ((afterPoint (wingLabel i)).2 : ℚ)
private def head3 : Finset (Fin 17) := {0,1,2}
private def tail3 : Finset (Fin 17) := {14,15,16}

set_option maxHeartbeats 0 in
private theorem numeric :
    (afterPoint 0).2=0 ∧ (afterPoint 1).2=0 ∧ (afterPoint 1).1 < (afterPoint 0).1 ∧
    (∀ i, (afterPoint (wingLabel i)).2<0 ∧ 2<slope 0 i ∧ slope 1 i<2 ∧
      slope 0 i ≤ slope 0 0 ∧ slope 1 16 ≤ slope 1 i) ∧
    (∀ i∈head3, slope 0 2 ≤ slope 0 i) ∧ (∀ i∈tail3, slope 1 i ≤ slope 1 14) := by decide +kernel

private noncomputable def proj (r : I) (z : Point) : ℝ := (z.1 - (pt r).1) / z.2

private theorem turn_formula (r : I) (hr : (afterPoint r).2=0) (i : Fin 17) (z : Point) (up : 0<z.2) :
    orient (pt r) (pt (wingLabel i)) z =
    (pt (wingLabel i)).2 * z.2 * ((slope r i : ℝ) - proj r z) := by
  have nonzero : ((afterPoint (wingLabel i)).2 : ℝ) ≠ 0 := by
    exact_mod_cast (numeric.2.2.2.1 i).1.ne
  simp only [orient,pt,plane,slope,proj,Rat.cast_div,Rat.cast_intCast,Rat.cast_sub,Int.cast_sub,hr,Int.cast_zero,sub_zero]
  field_simp [nonzero, up.ne']

private theorem side_signs (r : I) (hr : (afterPoint r).2=0) (i : Fin 17) (z : Point) (up : 0<z.2) :
    (orient (pt r) (pt (wingLabel i)) z < 0 ↔ proj r z < (slope r i : ℝ)) ∧
    (0 < orient (pt r) (pt (wingLabel i)) z ↔ (slope r i : ℝ) < proj r z) := by
  have vertical : (pt (wingLabel i)).2 < 0 := by simp only [pt,plane]; exact_mod_cast (numeric.2.2.2.1 i).1
  rw [turn_formula r hr i z up]
  have neg := mul_neg_of_neg_of_pos vertical up
  simp [mul_neg_iff,mul_pos_iff,neg,neg.not_gt,sub_neg,sub_pos]

/-- Replacement indices whose segments to the inserted point meet the open chord. -/
noncomputable def crossingFlanks (z : Point) : Finset (Fin 17) := by
  classical
  exact univ.filter fun i => orient (pt 0) (pt (wingLabel i)) z < 0 ∧ 0 < orient (pt 1) (pt (wingLabel i)) z

private theorem mem_crossing (i : Fin 17) (z : Point) (up : 0<z.2) :
    i∈crossingFlanks z ↔ proj 0 z < (slope 0 i : ℝ) ∧ (slope 1 i : ℝ) < proj 1 z := by
  classical
  simp only [crossingFlanks,mem_filter,mem_univ,true_and,(side_signs 0 numeric.1 i z up).1,
    (side_signs 1 numeric.2.1 i z up).2]

private theorem chart_order (z : Point) (up : 0<z.2) : proj 0 z < proj 1 z := by
  have order : (pt 1).1 < (pt 0).1 := by simp only [pt,plane]; exact_mod_cast numeric.2.2.1
  apply (div_lt_div_iff_of_pos_right up).mpr
  linarith

private theorem cones_of_count (z : Point) (up : 0<z.2)
    (offLeft : orient (pt 0) (pt 4) z ≠ 0) (offRight : orient (pt 1) (pt 16) z ≠ 0)
    (someHit : 0 < (crossingFlanks z).card) (few : (crossingFlanks z).card ≤ 2) :
    (orient (pt 0) (pt 2) z < 0 ∧ 0 < orient (pt 0) (pt 4) z) ∨
    (orient (pt 1) (pt 16) z < 0 ∧ 0 < orient (pt 1) (pt 18) z) := by
  obtain ⟨i,hi⟩ := card_pos.mp someHit
  obtain ⟨ltC,ltA⟩ := (mem_crossing i z up).mp hi
  have thirdC := side_signs 0 numeric.1 2 z up
  have thirdA := side_signs 1 numeric.2.1 14 z up
  have leading := fun j => (numeric.2.2.2.1 j)
  by_cases high : (2:ℝ) ≤ proj 0 z
  · left
    have allA (j : Fin 17) : (slope 1 j : ℝ) < proj 1 z :=
      lt_trans (by exact_mod_cast (leading j).2.2.1 : (slope 1 j : ℝ)<2) (lt_of_le_of_lt high (chart_order z up))
    refine ⟨(side_signs 0 numeric.1 0 z up).1.mpr (lt_of_lt_of_le ltC ?_),?_⟩
    · exact_mod_cast (leading i).2.2.2.1
    apply lt_of_le_of_ne ?_ (Ne.symm offLeft)
    by_contra! neg
    have inc : head3 ⊆ crossingFlanks z := by
      intro j hj
      exact (mem_crossing j z up).mpr ⟨lt_of_lt_of_le (thirdC.1.mp neg)
        (by exact_mod_cast numeric.2.2.2.2.1 j hj),allA j⟩
    have size : head3.card=3 := by decide
    have := card_le_card inc
    omega
  · right
    have allC (j : Fin 17) : proj 0 z < (slope 0 j : ℝ) :=
      lt_trans (lt_of_not_ge high) (by exact_mod_cast (leading j).2.1)
    refine ⟨?_,(side_signs 1 numeric.2.1 16 z up).2.mpr (lt_of_le_of_lt ?_ ltA)⟩
    · apply lt_of_le_of_ne ?_ offRight
      by_contra! pos
      have inc : tail3 ⊆ crossingFlanks z := by
        intro j hj
        exact (mem_crossing j z up).mpr ⟨allC j,lt_of_le_of_lt
          (by exact_mod_cast numeric.2.2.2.2.2 j hj) (thirdA.2.mp pos)⟩
      have size : tail3.card=3 := by decide
      have := card_le_card inc
      omega
    · exact_mod_cast (leading i).2.2.2.2

/-- Both possible heptagons use the new point and stationary labels. Across
the two witnesses the only old labels are 19, 26, 27 and 28. -/
theorem stationary_from_one_or_two (z : Point) (below : orient (pt 0) (pt 1) z < 0)
    (offLeft : orient (pt 0) (pt 4) z ≠ 0) (offRight : orient (pt 1) (pt 16) z ≠ 0)
    (someHit : 0 < (crossingFlanks z).card) (few : (crossingFlanks z).card ≤ 2) :
    ∃ b : Bool, ConvexIndependent ℝ (Fin.snoc (pt ∘ hexagon b) z : Fin 7 → Point) := by
  have yC : (pt 0).2=0 := by simp only [pt,plane]; exact_mod_cast numeric.1
  have yA : (pt 1).2=0 := by simp only [pt,plane]; exact_mod_cast numeric.2.1
  have ord : (pt 1).1 < (pt 0).1 := by simp only [pt,plane]; exact_mod_cast numeric.2.2.1
  have up : 0<z.2 := by
    simp only [orient,yC,yA,sub_zero,sub_self,zero_mul] at below
    exact (mul_neg_iff.mp below).resolve_left (fun h => (sub_neg.mpr ord).not_gt h.1) |>.2
  rcases cones_of_count z up offLeft offRight someHit few with h|h
  · exact ⟨true,cone_heptagon true z h.1 h.2⟩
  · exact ⟨false,cone_heptagon false z h.1 h.2⟩

#print axioms stationary_from_one_or_two
end E107TwoCrossingCones
