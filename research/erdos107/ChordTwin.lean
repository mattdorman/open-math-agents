import MutationGeometry

/-! # Splitting an exposed vertex along a chord

Take a convex hexagon starting at `q` in cyclic order. Another point `x`
has the same signs as `q` on pairs of the other five vertices. If those
vertices all lie on one strict side of the line through the two points,
they form a convex seven with both points. When that line crosses an open
chord, two weak half-plane tests at the ends of the chord suffice. -/

namespace E107ChordTwin
open E107MutationSaturation

def Turns {n : Nat} (p : Fin n → Point) : Prop :=
  ∀ i j k, i<j → j<k → 0<orient (p i) (p j) (p k)

private theorem prepend {n : Nat} (q : Point) (p : Fin n → Point)
    (tail : Turns p) (head : ∀ i j, i<j → 0<orient q (p i) (p j)) :
    Turns (Fin.cons q p) := by
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
      exact head _ _ jk | exact tail _ _ _ ij jk

private theorem turnWithHead {n : Nat} {q x : Point} {p : Fin n → Point}
    (pair : ∀ i j, i<j → 0<orient q (p i) (p j))
    (side : ∀ i, 0<orient q x (p i)) :
    ∀ i j : Fin (n+1), i<j → 0<orient q ((Fin.cons x p : Fin (n+1) → Point) i) ((Fin.cons x p : Fin (n+1) → Point) j) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ h).elim | exact side _ | exact pair _ _ h

/-- Either cyclic order of the two distinguished vertices gives the same set of seven. -/
theorem exposed_split {q x : Point} {p : Fin 5 → Point}
    (tail : Turns p) (base : ∀ i j, i<j → 0<orient q (p i) (p j))
    (copy : ∀ i j, i<j → 0<orient x (p i) (p j))
    (exposed : (∀ i, 0<orient q x (p i)) ∨ (∀ i, orient q x (p i)<0)) :
    ConvexIndependent ℝ (Fin.cons q (Fin.cons x p)) ∨
    ConvexIndependent ℝ (Fin.cons x (Fin.cons q p)) := by
  rcases exposed with h|h
  · exact Or.inl (convex_of_order (prepend q _ (prepend x p tail copy) (turnWithHead base h)))
  · have side (i) : 0<orient x q (p i) := by
      rw [show orient x q (p i)= -orient q x (p i) by unfold orient;ring]
      exact neg_pos.mpr (h i)
    exact Or.inr (convex_of_order (prepend x _ (prepend q p tail base) (turnWithHead copy side)))

/-- For distinct vertices with matching signs against the pair `y,z`, the
quartet test after a split is exactly a same-side test on the split line. -/
theorem twin_quartet {q x y z : Point} (copy : 0 < orient q y z * orient x y z) :
    0 ≤ orient q x y * orient q x z * orient q y z * orient x y z ↔
      0 ≤ orient q x y * orient q x z := by
  rw [mul_assoc (orient q x y * orient q x z)]
  exact mul_nonneg_iff_of_pos_right copy

/-- The two weak tests allow one zero, so a chord endpoint may itself
be one of the five vertices. -/
def InSector (q a c z : Point) : Prop :=
  0 ≤ orient q a z ∧ 0 ≤ orient q c z ∧
    (0 < orient q a z ∨ 0 < orient q c z)

private theorem side_of_sector {q x a c z : Point}
    (base : 0<orient q a c) (first : orient q x a<0) (second : 0<orient q x c)
    (sector : InSector q a c z) : 0<orient q x z := by
  have det : orient q a c * orient q x z =
      orient q x c * orient q a z + (-orient q x a) * orient q c z := by unfold orient;ring
  obtain ⟨ha,hc,ha'|hc'⟩:=sector
  · exact (mul_pos_iff_of_pos_left base).mp (det.trans_gt (add_pos_of_pos_of_nonneg
      (mul_pos second ha') (mul_nonneg (neg_pos.mpr first).le hc)))
  · exact (mul_pos_iff_of_pos_left base).mp (det.trans_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg second.le ha) (mul_pos (neg_pos.mpr first) hc')))

private theorem reversed_side {q x a c z : Point}
    (base : 0<orient q a c) (first : 0<orient q x a) (second : orient q x c<0)
    (sector : InSector q a c z) : orient q x z<0 := by
  have det : orient q a c * (-orient q x z) =
      (-orient q x c) * orient q a z + orient q x a * orient q c z := by unfold orient;ring
  obtain ⟨ha,hc,ha'|hc'⟩:=sector
  · exact neg_pos.mp ((mul_pos_iff_of_pos_left base).mp (det.trans_gt (add_pos_of_pos_of_nonneg
      (mul_pos (neg_pos.mpr second) ha') (mul_nonneg first.le hc))))
  · exact neg_pos.mp ((mul_pos_iff_of_pos_left base).mp (det.trans_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (neg_pos.mpr second).le ha) (mul_pos first hc'))))

private def reflected (q z : Point) : Point := (2*q.1-z.1,2*q.2-z.2)
private theorem reflect_area (q v z : Point) : orient q v (reflected q z)= -orient q v z := by
  unfold reflected orient; ring

/-- A strict crossing of the chord and a uniform sector for the other five
vertices imply exposure for either orientation of the splitting line. -/
theorem chord_exposes {n : Nat} {q x a c : Point} {p : Fin n → Point}
    (base : 0<orient q a c) (cross : orient q x a * orient q x c < 0)
    (sector : (∀ i,InSector q a c (p i)) ∨
       (∀ i,orient q a (p i)≤0 ∧ orient q c (p i)≤0 ∧
          (orient q a (p i)<0 ∨ orient q c (p i)<0))) :
    (∀ i,0<orient q x (p i)) ∨ (∀ i,orient q x (p i)<0) := by
  rcases sector with h|h
  · rcases mul_neg_iff.mp cross with ⟨ha,hc⟩|⟨ha,hc⟩
    · exact Or.inr fun i=> reversed_side base ha hc (h i)
    · exact Or.inl fun i=> side_of_sector base ha hc (h i)
  · have opposite (i) : InSector q a c (reflected q (p i)) := by
      simpa only [InSector,reflect_area,Left.nonneg_neg_iff,Left.neg_pos_iff] using h i
    rcases mul_neg_iff.mp cross with ⟨ha,hc⟩|⟨ha,hc⟩
    · left; intro i; simpa only [reflect_area,neg_lt_zero] using reversed_side base ha hc (opposite i)
    · right; intro i; simpa only [reflect_area,Left.neg_pos_iff] using side_of_sector base ha hc (opposite i)

#print axioms exposed_split
#print axioms twin_quartet
#print axioms chord_exposes
end E107ChordTwin
