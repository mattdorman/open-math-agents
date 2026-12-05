import FailedWindowRectangle

/-! # Separating the inner swapped point from all eligible flanks

All choices fail a window exactly when a line through the inner swapped
point strictly separates it from the outer swapped point and all eligible
flanking points. The test below also applies to additional points on
either side of the twin line.
-/
namespace E107ExposedWindow
open E107SignedSplit E107FailedWindow

/-- Value of a linear functional measured from the chosen origin. -/
def value (A B : ℝ) (origin z : Point) : ℝ :=
  A * (z.1-origin.1) + B * (z.2-origin.2)

/-- A line through `u` puts the entire indexed set and `v` strictly on one side. -/
def Exposed (u v : Point) (L R : Finset Point) : Prop :=
  ∃ A B : ℝ, 0 < value A B u v ∧ (∀ k ∈ L, 0 < value A B u k) ∧ ∀ r ∈ R, 0 < value A B u r

/-- Relate a separating linear functional to the orientation of a pair of rays. -/
theorem value_turn (A B : ℝ) (u v k r : Point) :
    value A B u v * area k u r =
    area u v k * value A B u r - value A B u k * area u v r := by
  unfold value area; ring

private theorem positive_at_twin {u v : Point} (different : u ≠ v) :
    0 < value (v.1-u.1) (v.2-u.2) u v := by
  unfold value
  by_cases x : v.1 = u.1
  · have y : v.2 ≠ u.2 := fun y => different (Prod.ext x.symm y.symm)
    rw [sub_eq_zero.mpr x,zero_mul,zero_add]
    exact mul_self_pos.mpr (sub_ne_zero.mpr y)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr x)) (mul_self_nonneg _)

/-- Eliminate all pairs of test points in favor of one common separating
line. Empty left or right sets are allowed. -/
theorem exposed_iff {u v : Point} (different : u ≠ v) (L R : Finset Point)
    (left : ∀ k ∈ L, area u v k < 0) (right : ∀ r ∈ R, 0 < area u v r) :
    Exposed u v L R ↔ ∀ k ∈ L, ∀ r ∈ R, area k u r < 0 := by
  constructor
  · rintro ⟨A,B,pos,lo,hi⟩ k hk r hr
    have neg := sub_neg.mpr ((mul_neg_of_neg_of_pos (left _ hk) (hi _ hr)).trans
      (mul_pos (lo _ hk) (right _ hr)))
    rw [←value_turn] at neg
    by_contra! ge
    exact neg.not_ge (mul_nonneg pos.le ge)
  · intro sign
    classical
    let A := v.1-u.1
    let B := v.2-u.2
    let X := value A B u
    let Y := area u v
    let bound := fun z => -X z / Y z
    have pos : 0 < X v := positive_at_twin different
    have pair {k r} (hk : k ∈ L) (hr : r ∈ R) : bound r < bound k := by
      have yk : Y k < 0 := left _ hk
      have yr : 0 < Y r := right _ hr
      have id : X v * area k u r = Y k * X r - X k * Y r := value_turn _ _ _ _ _ _
      have neg := mul_neg_of_pos_of_neg pos (sign _ hk _ hr)
      rw [id] at neg
      apply (lt_div_iff_of_neg yk).mpr
      apply (mul_lt_mul_iff_left₀ yr).mp
      change -X k * Y r < (-X r / Y r * Y k) * Y r
      rw [mul_right_comm (-X r / Y r) (Y k) (Y r),div_mul_cancel₀ _ yr.ne']
      linarith only [neg]
    obtain ⟨t,lower,upper⟩ := Order.exists_between_finsets (R.image bound) (L.image bound) (by
      intro x hx y hy
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      exact pair hk hr)
    have plus (z : Point) : value (A-t*B) (B+t*A) u z = X z + t*Y z := by
      dsimp [X,Y,A,B,value,area];ring
    refine ⟨A-t*B,B+t*A,?_,?_,?_⟩
    · rw [plus]
      have zero : Y v = 0 := by dsimp [Y,area];ring
      simpa only [zero,mul_zero,add_zero] using pos
    · intro k hk
      have lt := upper (bound k) (Finset.mem_image_of_mem _ hk)
      have neg := (lt_div_iff_of_neg (left _ hk)).mp lt
      rw [plus]
      linarith only [neg]
    · intro r hr
      have lt := lower (bound r) (Finset.mem_image_of_mem _ hr)
      have pos := (div_lt_iff₀ (right _ hr)).mp lt
      rw [plus]
      linarith only [pos]

noncomputable def eligibleLeft {n} (p : Fin n → Point) (u v : Fin n) : Finset Point := by
  classical exact (Finset.univ.filter (LeftReady p u v)).image p

noncomputable def eligibleRight {n} (p : Fin n → Point) (v : Fin n) : Finset Point := by
  classical exact (Finset.univ.filter (RightReady p v)).image p

private theorem eligible_left {n} {p : Fin n → Point} {u v : Fin n} {q : Point} :
    q ∈ eligibleLeft p u v ↔ ∃ k, LeftReady p u v k ∧ p k = q := by classical simp [eligibleLeft]

private theorem eligible_right {n} {p : Fin n → Point} {v : Fin n} {q : Point} :
    q ∈ eligibleRight p v ↔ ∃ r, RightReady p v r ∧ p r = q := by classical simp [eligibleRight]

private theorem reversed {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v) :
    area c (p u) (p v) < 0 := by
  have id : area c (p u) (p v) = -(area c (p v) (p u)) := by unfold area;ring
  rw [id];exact neg_neg_of_pos h.flip

/-- In a valid exchange window, the line through both swapped points
separates all earlier labels from all later ones. -/
theorem twin_sides {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) : (∀ k, k < u → area (p u) (p v) (p k) < 0) ∧
      ∀ r, v < r → 0 < area (p u) (p v) (p r) := by
  constructor
  · intro k ku
    have id : area (p u) (p v) (p k) = area (p k) (p u) (p v) := by unfold area;ring
    rw [id]
    exact E107WindowCriterion.inner_turn (h.height u) (h.first _ _ uv) (reversed h)
      (h.first _ _ ku) (h.second _ _ ku (Or.inl ku.ne))
  · intro r vr
    exact E107WindowCriterion.outer_turn (h.height u) (h.first _ _ uv) (reversed h)
      (h.first _ _ (uv.trans vr)) (h.second _ _ (uv.trans vr) (Or.inr vr.ne'))

theorem failed_iff_exposed {n} {a c : Point} {p : Fin n → Point} {u v}
    (h : AngularOrders a c p u v) (uv : u < v) :
    (∀ l k r t, l < k → k < u → v < r → r < t → ¬AllPass a c p l k u v r t) ↔
    Exposed (p u) (p v) (eligibleLeft p u v) (eligibleRight p v) := by
  have different : p u ≠ p v := by
    intro same
    have pos := h.first u v uv
    rw [same] at pos
    simp [area,mul_comm] at pos
  obtain ⟨left,right⟩ := twin_sides h uv
  rw [failed_rectangle h uv,exposed_iff different _ _
    (fun _ hk => by obtain ⟨k,active,rfl⟩ := eligible_left.mp hk;exact left k active.1)
    (fun _ hr => by obtain ⟨r,active,rfl⟩ := eligible_right.mp hr;exact right r active.1)]
  constructor
  · rintro neg k hk r hr
    obtain ⟨i,hi,rfl⟩ := eligible_left.mp hk
    obtain ⟨j,hj,rfl⟩ := eligible_right.mp hr
    exact neg i j hi hj
  · intro neg k r hk hr
    exact neg _ (eligible_left.mpr ⟨k,hk,rfl⟩) _ (eligible_right.mpr ⟨r,hr,rfl⟩)

#print axioms exposed_iff
#print axioms twin_sides
#print axioms failed_iff_exposed
end E107ExposedWindow
