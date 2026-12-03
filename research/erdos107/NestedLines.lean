import PairExtensions

/-! # Lines through points in nested triangles

For a convex quadruple with two vertices above a common base, the base
endpoints lie on one side of the line through the other two vertices.
Positive barycentric weights then determine the side of a containing
apex or of a point inside the triangle. -/

namespace E107NestedLines

open E107AdjacentHull

/-- Strict interior of the positively oriented triangle with vertices `a,c,w`. -/
def Inside (a c w x : Point) : Prop :=
  0 < area a c x ∧ 0 < area c w x ∧ 0 < area w a x

theorem Inside.apex_pos {a c w x : Point} (h : Inside a c w x) : 0 < area a c w := by
  have split : area a c w = area a c x + area c w x + area w a x := by unfold area; ring
  exact split ▸ add_pos (add_pos h.1 h.2.1) h.2.2

/-- The numerator identity for the affine line value `z ↦ area z i j`. -/
theorem line_barycentric (a c w x i j : Point) :
    area a c w * area x i j =
      area c w x * area a i j + area w a x * area c i j + area a c x * area w i j := by
  unfold area
  ring

/-- Positivity of the four-area product places both base endpoints on the same side. -/
theorem base_same_side {a c i j : Point}
    (hi : 0 < area a c i) (hj : 0 < area a c j) (convex : 0 < four a c i j) :
    0 < area a i j * area c i j := by
  apply (mul_pos_iff_of_pos_left (mul_pos hi hj)).mp
  simpa only [four, mul_assoc] using convex

/-- If `i` is inside the triangle with apex `w`, the line `ij` separates `a` and `w`. -/
theorem apex_opposite_side {a c w i j : Point}
    (inside : Inside a c w i) (hj : 0 < area a c j) (convex : 0 < four a c i j) :
    area a i j * area w i j < 0 := by
  have same := base_same_side inside.1 hj convex
  have sum := line_barycentric a c w i i j
  rw [show area i i j = 0 by simp [area], mul_zero] at sum
  have scaled := congrArg (fun t : ℚ => area a i j * t) sum
  by_contra! bad
  nlinarith only [scaled, mul_nonneg inside.2.1.le (sq_nonneg (area a i j)),
    mul_pos inside.2.2 same, mul_nonneg inside.1.le bad]

/-- If `x` is inside the triangle with apex `i`, then `a` and `x` are on the same side of `ij`. -/
theorem interior_same_side {a c i j x : Point}
    (inside : Inside a c i x) (hj : 0 < area a c j) (convex : 0 < four a c i j) :
    0 < area a i j * area x i j := by
  have same := base_same_side inside.apex_pos hj convex
  have sum := line_barycentric a c i x i j
  rw [show area i i j = 0 by simp [area], mul_zero, add_zero] at sum
  have scaled := congrArg (fun t : ℚ => area a i j * t) sum
  by_contra! bad
  nlinarith only [scaled, mul_nonneg inside.2.1.le (sq_nonneg (area a i j)),
    mul_pos inside.2.2 same, mul_nonpos_of_nonneg_of_nonpos inside.apex_pos.le bad]

#print axioms Inside.apex_pos
#print axioms line_barycentric
#print axioms base_same_side
#print axioms apex_opposite_side
#print axioms interior_same_side

end E107NestedLines
