import ExposedWindowFlanks

/-! # Opposite-side points separated by the twin line

Two points from the closed half-plane opposite the seventeen rays have a
simple relation to the exchanged pair. Whenever their segment crosses the
twin line, their triangle with the outer twin strictly contains the inner
one. Every line exposing the inner twin from the outer twin therefore
puts a whole class of old points strictly on the other side.
-/
namespace E107OldFlankTriangles
open E107SignedSplit E107FailedWindow E107ExposedWindow

private theorem reversed {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v) :
    area c (p u) (p v) < 0 := by
  have id : area c (p u) (p v) = -(area c (p v) (p u)) := by unfold area;ring
  rw [id];exact neg_neg_of_pos h.flip

private theorem chord_height (a c u z : Point) :
    value (a.2-c.2) (c.1-a.1) u z = area a c z - area a c u := by unfold value area;ring

/-- For an old point on each flank, the inner twin is on the positive
side of each directed edge of their triangle with the outer twin. -/
theorem strict_triangle {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) {k r : Point} (oldK : area a c k ≤ 0) (oldR : area a c r ≤ 0)
    (left : area (p u) (p v) k < 0) (right : 0 < area (p u) (p v) r) :
    0 < area k (p v) (p u) ∧ 0 < area (p v) r (p u) ∧ 0 < area r k (p u) := by
  have slope : area a c (p v) - area a c (p u) = area a (p u) (p v) - area c (p u) (p v) := by
    unfold area; ring
  let f := value (a.2-c.2) (c.1-a.1) (p u)
  have higher : 0 < f (p v) := by
    rw [show f (p v) = _ from chord_height a c _ _,slope]
    exact sub_pos.mpr ((reversed h).trans (h.first _ _ uv))
  have lower {z : Point} (old : area a c z ≤ 0) : f z < 0 := by
    rw [show f z = _ from chord_height a c _ _]
    exact sub_neg.mpr (old.trans_lt (h.height u))
  have id := value_turn (a.2-c.2) (c.1-a.1) (p u) (p v) k r
  have pos : 0 < area k (p u) r := (mul_pos_iff_of_pos_left higher).mp
    (id.trans_gt (sub_pos.mpr ((mul_neg_of_neg_of_pos (lower oldK) right).trans
      (mul_pos_of_neg_of_neg left (lower oldR)))))
  have eq₁ : area k (p v) (p u) = -(area (p u) (p v) k) := by unfold area;ring
  have eq₂ : area (p v) r (p u) = area (p u) (p v) r := by unfold area;ring
  have eq₃ : area r k (p u) = area k (p u) r := by unfold area;ring
  exact ⟨eq₁ ▸ neg_pos.mpr left,eq₂ ▸ right,eq₃ ▸ pos⟩

private theorem mem_triangle {a b c z : Point} (one : 0 < area a b z) (two : 0 < area b c z)
    (three : 0 < area c a z) : z ∈ convexHull ℝ ({a,b,c} : Set Point) := by
  have split : area a b c = area a b z + area b c z + area c a z := by unfold area;ring
  have pos : 0 < area a b c := split.trans_gt (add_pos (add_pos one two) three)
  let w : Fin 3 → ℝ := ![area b c z/area a b c,area c a z/area a b c,area a b z/area a b c]
  let v : Fin 3 → Point := ![a,b,c]
  apply mem_convexHull_of_exists_fintype w v
  · intro i
    fin_cases i
    exacts [div_nonneg two.le pos.le,div_nonneg three.le pos.le,div_nonneg one.le pos.le]
  · rw [Fin.sum_univ_three]
    change area b c z/area a b c + area c a z/area a b c + area a b z/area a b c = 1
    field_simp [pos.ne']
    linarith only [split]
  · intro i; fin_cases i <;> simp [v]
  · rw [Fin.sum_univ_three]
    apply Prod.ext
    · change area b c z/area a b c*a.1 + area c a z/area a b c*b.1 + area a b z/area a b c*c.1 = z.1
      field_simp [pos.ne']; unfold area; ring
    · change area b c z/area a b c*a.2 + area c a z/area a b c*b.2 + area a b z/area a b c*c.2 = z.2
      field_simp [pos.ne']; unfold area; ring

theorem old_pair_contains_inner {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) {k r : Point} (oldK : area a c k ≤ 0) (oldR : area a c r ≤ 0)
    (left : area (p u) (p v) k < 0) (right : 0 < area (p u) (p v) r) :
    p u ∈ convexHull ℝ ({k,p v,r} : Set Point) := by
  obtain ⟨one,two,three⟩ := strict_triangle h uv oldK oldR left right
  exact mem_triangle one two three

/-- No convex family containing both twins can use old vertices from both flanks. -/
theorem no_mixed_convex_family {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) {k r : Point} (oldK : area a c k ≤ 0) (oldR : area a c r ≤ 0)
    (left : area (p u) (p v) k < 0) (right : 0 < area (p u) (p v) r)
    {ι : Type*} {f : ι → Point} {i j x y : ι}
    (iu : f i = p u) (jv : f j = p v) (xk : f x = k) (yr : f y = r) : ¬ConvexIndependent ℝ f := by
  intro convex
  have hull := old_pair_contains_inner h uv oldK oldR left right
  rw [←iu,←jv,←xk,←yr] at hull
  have member : f i ∈ convexHull ℝ (f '' ({x,j,y} : Set ι)) := by
    simpa only [Set.image_insert_eq,Set.image_singleton] using hull
  have index := (convex.mem_convexHull_iff ({x,j,y} : Set ι) i).mp member
  rcases (show i=x ∨ i=j ∨ i=y by simpa using index) with eq|eq|eq
  · have same := iu.symm.trans ((congrArg f eq).trans xk)
    exact (h.height u).not_ge (same.symm ▸ oldK)
  · have same := iu.symm.trans ((congrArg f eq).trans jv)
    have distinct := h.first _ _ uv
    rw [same] at distinct
    simp [area,mul_comm] at distinct
  · have same := iu.symm.trans ((congrArg f eq).trans yr)
    exact (h.height u).not_ge (same.symm ▸ oldR)

/-- Any functional positive at the outer twin is strictly negative on
every left old point or on every right old point. The conclusion also
allows points on the anchor line, including the anchors themselves. -/
theorem excluded_old_flank {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) {O : Set Point} (old : ∀ z ∈ O, area a c z ≤ 0)
    (A B : ℝ) (pos : 0 < value A B (p u) (p v)) :
    (∀ k ∈ O, area (p u) (p v) k < 0 → value A B (p u) k < 0) ∨
    (∀ r ∈ O, 0 < area (p u) (p v) r → value A B (p u) r < 0) := by
  classical
  by_cases allLeft : ∀ k ∈ O, area (p u) (p v) k < 0 → value A B (p u) k < 0
  · exact Or.inl allLeft
  right
  push Not at allLeft
  obtain ⟨k,hk,side,nonneg⟩ := allLeft
  intro r hr side'
  by_contra! nonneg'
  obtain ⟨_,_,cross⟩ := strict_triangle h uv (old _ hk) (old _ hr) side side'
  have cyc : area r k (p u) = area k (p u) r := by unfold area;ring
  rw [cyc] at cross
  have positive := mul_pos pos cross
  rw [value_turn] at positive
  exact positive.not_ge (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg side.le nonneg').trans
    (mul_nonneg nonneg side'.le)))

/-- A global failure produces one separating line for every eligible flank
and excludes one entire class of opposite-side points strictly. -/
theorem failed_with_old_flank {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) (failed : ∀ l k r t, l < k → k < u → v < r → r < t → ¬AllPass a c p l k u v r t)
    {O : Set Point} (old : ∀ z ∈ O, area a c z ≤ 0) :
    ∃ A B : ℝ, 0 < value A B (p u) (p v) ∧
      (∀ k ∈ eligibleLeft p u v, 0 < value A B (p u) k) ∧
      (∀ r ∈ eligibleRight p v, 0 < value A B (p u) r) ∧
      ((∀ k ∈ O, area (p u) (p v) k < 0 → value A B (p u) k < 0) ∨
       (∀ r ∈ O, 0 < area (p u) (p v) r → value A B (p u) r < 0)) := by
  obtain ⟨A,B,pos,left,right⟩ := (failed_iff_exposed h uv).mp failed
  exact ⟨A,B,pos,left,right,excluded_old_flank h uv old A B pos⟩

#print axioms old_pair_contains_inner
#print axioms no_mixed_convex_family
#print axioms failed_with_old_flank
end E107OldFlankTriangles
