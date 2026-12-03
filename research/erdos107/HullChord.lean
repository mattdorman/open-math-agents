import PairExtensions

/-! # Convex quadruples across a chord between supported vertices

An incident supporting edge at each endpoint suffices. Any two points on
opposite sides of their chord complete a strictly convex quadruple.
-/

namespace E107HullChord

open Finset E107AdjacentHull

/-- A vertex incident to an oriented supporting edge in either direction. -/
def Supported (M : Finset Point) (a : Point) : Prop :=
  ∃ d, Edge M a d ∨ Edge M d a

theorem supported_mem {M : Finset Point} {a : Point} (sa : Supported M a) : a∈M := by
  rcases sa with ⟨d,h|h⟩
  · exact h.1
  · exact h.2.1

/-- The supporting line at a fixes the orientation of the triangle a,x,y
when the chord ac separates x below from y above. -/
private theorem endpoint_turn {M : Finset Point} {a c x y : Point}
    (ac : a≠c) (sa : Supported M a) (cm : c∈M) (xm : x∈M) (ym : y∈M)
    (below : area a c x<0) (above : 0<area a c y) : 0<area a x y := by
  obtain ⟨d,f,fd,strict,identity⟩ :
      ∃d : Point, ∃f : Point→ℚ, f d=0 ∧ (∀z∈M, z≠a → z≠d → 0<f z) ∧
        f c * area a x y = f x * area a c y + f y * (-area a c x) := by
    rcases sa with ⟨d,h|h⟩
    · exact ⟨d,area a d,by simp [area,mul_comm],h.2.2.2,by unfold area; ring⟩
    · exact ⟨d,area d a,by simp [area],fun z hz za zd => h.2.2.2 z hz zd za,by unfold area; ring⟩
  have nonneg {z : Point} (hz : z∈M) (za : z≠a) : 0≤f z := by
    by_cases zd : z=d
    · simp [zd,fd]
    exact (strict z hz za zd).le
  have xa : x≠a := by rintro rfl; simp [area] at below
  have ya : y≠a := by rintro rfl; simp [area] at above
  have xy : x≠y := by rintro rfl; exact above.not_gt below
  have pos : 0<f c * area a x y := by
    rw [identity]
    by_cases xd : x=d
    · have yd : y≠d := fun eq => xy (xd.trans eq.symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (nonneg xm xa) above.le)
        (mul_pos (strict y ym ya yd) (neg_pos.mpr below))
    · exact add_pos_of_pos_of_nonneg (mul_pos (strict x xm xa xd) above)
        (mul_nonneg (nonneg ym ya) (neg_pos.mpr below).le)
  exact ((mul_pos_iff.mp pos).resolve_right (fun neg => (nonneg cm ac.symm).not_gt neg.1)).2

private theorem ordered_quad {M : Finset Point} {a c x y : Point}
    (ac : a≠c) (sa : Supported M a) (sc : Supported M c) (xm : x∈M) (ym : y∈M)
    (below : area a c x<0) (above : 0<area a c y) : 0<four a c x y := by
  have start := endpoint_turn ac sa (supported_mem sc) xm ym below above
  have swapped (z : Point) : area c a z = -area a c z := by unfold area; ring
  have finish := endpoint_turn ac.symm sc (supported_mem sa) ym xm
    (show area c a y<0 by rw [swapped]; exact neg_lt_zero.mpr above)
    (show 0<area c a x by rw [swapped]; exact neg_pos.mpr below)
  have rev : area c x y = -area c y x := by unfold area; ring
  unfold four
  rw [rev]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos below above) start)
    (neg_lt_zero.mpr finish)

/-- Points on opposite sides of a chord between supported vertices complete
a strictly convex quadruple. The ambient set may have collinear triples. -/
theorem opposite_quad {M : Finset Point} {a c x y : Point}
    (ac : a≠c) (sa : Supported M a) (sc : Supported M c) (xm : x∈M) (ym : y∈M)
    (opposite : area a c x * area a c y<0) : 0<four a c x y := by
  rcases mul_neg_iff.mp opposite with ⟨above,below⟩|⟨below,above⟩
  · rw [←quad_swap34 a c x y]
    exact ordered_quad ac sa sc ym xm below above
  · exact ordered_quad ac sa sc xm ym below above

#print axioms opposite_quad
end E107HullChord
