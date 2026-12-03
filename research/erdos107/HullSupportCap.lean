import HullChord

/-! # Supporting triangles and chords

When three vertices are pairwise joined by supporting edges, they are the
only supported vertices of the set. A chord between supported vertices with
points on both sides therefore precludes such a triple.
-/

namespace E107HullSupportCap

open Finset E107AdjacentHull E107HullChord

private theorem cycle (u v w : Point) : area u v w=area v w u := by unfold area; ring
private theorem swap (u v w : Point) : area v u w= -area u v w := by unfold area; ring

private theorem same_side {M : Finset Point} {u v x y : Point}
    (uv : Edge M u v ∨ Edge M v u) (xm : x∈M) (ym : y∈M)
    (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) :
    0<area u v x*area u v y := by
  rcases uv with edge|edge
  · exact mul_pos (edge.2.2.2 x xm xu xv) (edge.2.2.2 y ym yu yv)
  · rw [swap v u x,swap v u y,neg_mul_neg]
    exact mul_pos (edge.2.2.2 x xm xv xu) (edge.2.2.2 y ym yv yu)

/-- A supported point outside a supporting triangle would make a convex
quadruple across its chord to i, in conflict with the supporting edge jk. -/
private theorem belongs_to_triangle {M : Finset Point} {i j k w : Point}
    (im : i∈M) (jm : j∈M) (km : k∈M) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (eij : Edge M i j ∨ Edge M j i) (ejk : Edge M j k ∨ Edge M k j)
    (eki : Edge M k i ∨ Edge M i k) (sw : Supported M w) : w=i ∨ w=j ∨ w=k := by
  by_contra! outside
  obtain ⟨wi,wj,wk⟩ := outside
  have wm := supported_mem sw
  have front := same_side eij wm km wi wj ik.symm jk.symm
  have back := same_side eki wm jm wk wi jk ij.symm
  rw [cycle k i j] at back
  have pos : 0<(area i j w*area k i w)*(area i j k)^2 := by
    nlinarith only [mul_pos front back]
  have product := ((mul_pos_iff.mp pos).resolve_right (fun neg => (sq_nonneg _).not_gt neg.2)).1
  have reverse : area i w j = -area i j w := by unfold area; ring
  have cross : area i w j*area i w k<0 := by
    rw [reverse,←cycle k i w,neg_mul]
    exact neg_lt_zero.mpr product
  have convex := opposite_quad wi.symm (show Supported M i from ⟨j,eij⟩) sw jm km cross
  have face := same_side ejk im wm ij ik wj wk
  rw [←cycle i j k,←cycle w j k] at face
  have negative := mul_neg_of_neg_of_pos cross face
  exact negative.not_gt (by simpa only [four,mul_assoc] using convex)

/-- A chord with supported endpoints and ambient points on opposite sides
bounds every pairwise supporting set by two vertices. -/
theorem card_le_two_of_split {M X : Finset Point} {a c p q : Point}
    (sa : Supported M a) (sc : Supported M c) (pm : p∈M) (qm : q∈M)
    (split : area a c p*area a c q<0) (inside : X⊆M)
    (pairs : ∀u∈X, ∀v∈X, u≠v → Edge M u v ∨ Edge M v u) : X.card≤2 := by
  classical
  by_contra! many
  obtain ⟨T,sub,size⟩ := X.exists_subset_card_eq (show 3≤X.card by omega)
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp size
  have ix := sub (show i∈({i,j,k} : Finset Point) by simp)
  have jx := sub (show j∈({i,j,k} : Finset Point) by simp)
  have kx := sub (show k∈({i,j,k} : Finset Point) by simp)
  have member {w : Point} (sup : Supported M w) : w∈X := by
    rcases belongs_to_triangle (inside ix) (inside jx) (inside kx) ij ik jk
      (pairs i ix j jx ij) (pairs j jx k kx jk) (pairs k kx i ix ik.symm) sup with rfl|rfl|rfl
    exacts [ix,jx,kx]
  have ac : a≠c := by rintro rfl; simp [area] at split
  have pa : p≠a := by rintro rfl; simp [area] at split
  have pc : p≠c := by rintro rfl; simp [area,mul_comm] at split
  have qa : q≠a := by rintro rfl; simp [area] at split
  have qc : q≠c := by rintro rfl; simp [area,mul_comm] at split
  exact (same_side (pairs a (member sa) c (member sc) ac) pm qm pa pc qa qc).not_gt split

/-- Two consecutive oriented supporting edges and a witness beyond their
chord give the same two-vertex bound in the nontriangular hull configuration. -/
theorem pairwise_support_card_le_two {M X : Finset Point} {a b c : Point}
    (ac : a≠c) (ab : Edge M a b) (bc : Edge M b c)
    (outside : ∃z∈M, area c a z<0) (inside : X⊆M)
    (pairs : ∀u∈X, ∀v∈X, u≠v → Edge M u v ∨ Edge M v u) : X.card≤2 := by
  obtain ⟨z,zm,negative⟩ := outside
  have positive : 0<area c a b := by
    rw [cycle c a b]
    exact ab.2.2.2 c bc.2.1 ac.symm bc.2.2.1.symm
  exact card_le_two_of_split (show Supported M c from ⟨b,Or.inr bc⟩)
    (show Supported M a from ⟨b,Or.inl ab⟩) ab.2.1 zm
    (mul_neg_of_pos_of_neg positive negative) inside pairs

#print axioms card_le_two_of_split
#print axioms pairwise_support_card_le_two
end E107HullSupportCap
