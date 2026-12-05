import OldFlankTriangles

/-! # Testing all opposite points against one failed-window supporting line

A failed-window drawing exposes its inner twin from all eligible flanks.
To put all old vertices on the opposite side of the same line, one only
needs comparisons of one old point and one eligible point on the same
side of the twin line. All comparisons between two old points across
that line follow from their position beyond the original anchor line.
-/
namespace E107OldRaySeparator
open E107SignedSplit E107FailedWindow E107ExposedWindow E107OldFlankTriangles

def SeparatesOld (u v : Point) (L R O : Finset Point) : Prop :=
  ∃ A B : ℝ, 0 < value A B u v ∧ (∀ k ∈ L, 0 < value A B u k) ∧
    (∀ r ∈ R, 0 < value A B u r) ∧ ∀ z ∈ O, value A B u z < 0

private def reflectAt (u z : Point) : Point := (2*u.1-z.1,2*u.2-z.2)

private theorem flip_value (A B : ℝ) (u z : Point) :
    value A B u (reflectAt u z) = -value A B u z := by unfold value reflectAt;ring

private theorem flip_side (u v z : Point) :
    area u v (reflectAt u z) = -area u v z := by unfold area reflectAt;ring

private theorem flip_left (u z r : Point) :
    area (reflectAt u z) u r = -area z u r := by unfold area reflectAt;ring

private theorem flip_right (u k z : Point) :
    area k u (reflectAt u z) = -area k u z := by unfold area reflectAt;ring

/-- A joint separator for both eligible flank sets and every opposite-side
point is equivalent to these two sets of ray comparisons at the inner twin. -/
theorem common_separator_iff {n} {a c : Point} {p : Fin n → Point} {u v} (h : AngularOrders a c p u v)
    (uv : u < v) (failed : ∀ l k r t, l < k → k < u → v < r → r < t → ¬AllPass a c p l k u v r t)
    (O : Finset Point) (old : ∀ z ∈ O, area a c z ≤ 0) (off : ∀ z ∈ O, area (p u) (p v) z ≠ 0) :
    SeparatesOld (p u) (p v) (eligibleLeft p u v) (eligibleRight p v) O ↔
      (∀ k ∈ eligibleLeft p u v, ∀ z ∈ O, area (p u) (p v) z < 0 → 0 < area k (p u) z) ∧
      (∀ r ∈ eligibleRight p v, ∀ z ∈ O, 0 < area (p u) (p v) z → 0 < area z (p u) r) := by
  classical
  let L := eligibleLeft p u v
  let R := eligibleRight p v
  let OL := O.filter (fun z => area (p u) (p v) z < 0)
  let OR := O.filter (fun z => 0 < area (p u) (p v) z)
  let ref := reflectAt (p u)
  obtain ⟨before,after⟩ := twin_sides h uv
  have left (k) (hk : k ∈ L) : area (p u) (p v) k < 0 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact before i (Finset.mem_filter.mp hi).2.1
  have right (r) (hr : r ∈ R) : 0 < area (p u) (p v) r := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact after i (Finset.mem_filter.mp hi).2.1
  have distinct : p u ≠ p v := by
    intro eq
    have pos := h.first _ _ uv
    simp [eq,area,mul_comm] at pos
  have across := (exposed_iff distinct L R left right).mp ((failed_iff_exposed h uv).mp failed)
  constructor
  · rintro ⟨A,B,pos,l,r,neg⟩
    constructor
    · intro k hk z hz side
      apply (mul_pos_iff_of_pos_left pos).mp
      rw [value_turn]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (l _ hk) side).trans
        (mul_pos_of_neg_of_neg (left _ hk) (neg _ hz)))
    · intro k hk z hz side
      apply (mul_pos_iff_of_pos_left pos).mp
      rw [value_turn]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos (neg _ hz) (right _ hk)).trans
        (mul_pos side (r _ hk)))
  · rintro ⟨one,two⟩
    have augL (k) (hk : k ∈ L ∪ OR.image ref) : area (p u) (p v) k < 0 := by
      rcases Finset.mem_union.mp hk with hk|hk
      · exact left _ hk
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
        exact (flip_side _ _ _).trans_lt (neg_neg_of_pos (Finset.mem_filter.mp hz).2)
    have augR (r) (hr : r ∈ R ∪ OL.image ref) : 0 < area (p u) (p v) r := by
      rcases Finset.mem_union.mp hr with hr|hr
      · exact right _ hr
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
        exact (flip_side _ _ _).trans_gt (neg_pos.mpr (Finset.mem_filter.mp hz).2)
    obtain ⟨A,B,pos,l,r⟩ := (exposed_iff distinct _ _ augL augR).mpr (by
      intro k hk r hr
      rcases Finset.mem_union.mp hk with hk|hk <;> rcases Finset.mem_union.mp hr with hr|hr
      · exact across _ hk _ hr
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨zm,zl⟩ := Finset.mem_filter.mp hz
        exact (flip_right _ _ _).trans_lt (neg_neg_of_pos (one _ hk _ zm zl))
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨zm,zr⟩ := Finset.mem_filter.mp hz
        exact (flip_left _ _ _).trans_lt (neg_neg_of_pos (two _ hr _ zm zr))
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨zm,zr⟩ := Finset.mem_filter.mp hz
        obtain ⟨ym,yl⟩ := Finset.mem_filter.mp hy
        obtain ⟨_,_,triangle⟩ := strict_triangle h uv (old y ym) (old z zm) yl zr
        have id : area (ref z) (p u) (ref y) = -(area z y (p u)) := by unfold ref reflectAt area;ring
        exact id.trans_lt (neg_neg_of_pos triangle))
    refine ⟨A,B,pos,fun k hk => l k (Finset.mem_union_left _ hk),fun k hk => r k (Finset.mem_union_left _ hk),?_⟩
    intro z hz
    rcases lt_or_gt_of_ne (off z hz) with zl|zr
    · have mem : z ∈ OL := Finset.mem_filter.mpr ⟨hz,zl⟩
      have found := r (ref z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))
      exact neg_pos.mp ((flip_value A B (p u) z).symm ▸ found)
    · have mem : z ∈ OR := Finset.mem_filter.mpr ⟨hz,zr⟩
      have found := l (ref z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))
      exact neg_pos.mp ((flip_value A B (p u) z).symm ▸ found)

#print axioms common_separator_iff
end E107OldRaySeparator
