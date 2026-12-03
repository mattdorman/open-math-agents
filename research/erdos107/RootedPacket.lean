import PairExtensions

/-! # Rooted four-point orientation packets

Order four points by their rays about a root, with all six pairwise
determinants positive. The four rooted nonconvexity bits change at most
once in lexicographic triple order. In general position, the nonconvexity
bit of the unrooted quartet is their exclusive or.
-/

namespace E107RootedPacket

open E107AdjacentHull

abbrev Word := Bool × Bool × Bool × Bool

/-- A true bit means the determinant product of the quartet is negative. -/
def defect (a b c d : Point) : Bool := decide (four a b c d < 0)

/-- The rooted word in the triple order pqr, pqs, prs, qrs. -/
def word (h p q r s : Point) : Word :=
  (defect h p q r, defect h p q s, defect h p r s, defect h q r s)

/-- All four-bit words with at most one change. -/
def allowed : List Word :=
  [(false,false,false,false), (false,false,false,true), (false,false,true,true),
    (false,true,true,true), (true,true,true,true), (true,true,true,false),
    (true,true,false,false), (true,false,false,false)]

def parity (b : Word) : Bool := ((b.1.xor b.2.1).xor b.2.2.1).xor b.2.2.2

private theorem scale_neg {x y : ℚ} (xp : 0 < x) : x*y<0 ↔ y<0 := by
  simpa only [not_le] using (show 0≤x*y ↔ 0≤y from mul_nonneg_iff_of_pos_left xp).not

private theorem rooted_tri {h p q r : Point} (pq : 0 < area h p q)
    (pr : 0 < area h p r) (qr : 0 < area h q r) :
    defect h p q r = decide (area p q r < 0) := by
  unfold defect four
  exact decide_eq_decide.mpr (scale_neg (mul_pos (mul_pos pq pr) qr))

private theorem interpolates {a b x u v w : ℚ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (eq : u*x=v*a+w*b) (same : decide (a<0)=decide (b<0)) :
    decide (x<0)=decide (a<0) := by
  by_cases ha : a<0
  · have hb : b<0 := by simpa [ha] using same.symm
    have hx : x<0 := (scale_neg hu).mp (eq ▸
      add_neg (mul_neg_of_pos_of_neg hv ha) (mul_neg_of_pos_of_neg hw hb))
    simp [ha,hx]
  · have hb : ¬b<0 := by simpa [ha] using same.symm
    have hx : 0≤x := (mul_nonneg_iff_of_pos_left hu).mp (eq ▸
      add_nonneg (mul_nonneg hv.le (le_of_not_gt ha)) (mul_nonneg hw.le (le_of_not_gt hb)))
    simp [ha,hx.not_gt]

private theorem word_of_interpolations (a b c d : Bool)
    (left : a=d → b=a) (right : a=d → c=a) (middle : a=c → b=a) :
    (a,b,c,d) ∈ allowed := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [allowed]

/-- The sign-change restriction uses only positive angular comparisons at h.
It continues to hold when an interior triple is collinear. -/
theorem word_mem {h p q r s : Point} (pq : 0 < area h p q) (pr : 0 < area h p r)
    (ps : 0 < area h p s) (qr : 0 < area h q r) (qs : 0 < area h q s) (rs : 0 < area h r s) :
    word h p q r s ∈ allowed := by
  unfold word
  rw [rooted_tri pq pr qr,rooted_tri pq ps qs,rooted_tri pr ps rs,rooted_tri qr qs rs]
  apply word_of_interpolations
  · apply interpolates qr qs pq
    unfold area
    ring
  · apply interpolates qr rs pr
    unfold area
    ring
  · apply interpolates pr ps pq
    unfold area
    ring

private theorem product_bit {x y : ℚ} (hx : x≠0) (hy : y≠0) :
    decide (x*y<0) = (decide (x<0)).xor (decide (y<0)) := by
  rcases lt_or_gt_of_ne hx with xn|xp <;> rcases lt_or_gt_of_ne hy with yn|yp
  · rw [decide_eq_false (not_lt.mpr (mul_pos_of_neg_of_neg xn yn).le),decide_eq_true xn,decide_eq_true yn]
    rfl
  · rw [decide_eq_true (mul_neg_of_neg_of_pos xn yp),decide_eq_true xn,decide_eq_false (not_lt.mpr yp.le)]
    rfl
  · rw [decide_eq_true (mul_neg_of_pos_of_neg xp yn),decide_eq_false (not_lt.mpr xp.le),decide_eq_true yn]
    rfl
  · rw [decide_eq_false (not_lt.mpr (mul_pos xp yp).le),decide_eq_false (not_lt.mpr xp.le),
      decide_eq_false (not_lt.mpr yp.le)]
    rfl

/-- The unrooted bit is the parity of the four rooted bits whenever the
unrooted quartet has nonzero determinant product. -/
theorem fifth_xor {h p q r s : Point} (pq : 0 < area h p q) (pr : 0 < area h p r)
    (ps : 0 < area h p s) (qr : 0 < area h q r) (qs : 0 < area h q s) (rs : 0 < area h r s)
    (nonzero : four p q r s ≠ 0) : defect p q r s = parity (word h p q r s) := by
  obtain ⟨abc,d⟩ := mul_ne_zero_iff.mp nonzero
  obtain ⟨ab,c⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ab
  rw [word,rooted_tri pq pr qr,rooted_tri pq ps qs,rooted_tri pr ps rs,rooted_tri qr qs rs]
  unfold defect four
  rw [product_bit abc d,product_bit ab c,product_bit a b]
  rfl

/-- Both restrictions on the five defect bits for four ambient points in
general position with rays ordered about h. -/
theorem rooted_constraints {M : Finset Point} {h p q r s : Point} (gp : GP M)
    (hp : p∈M) (hq : q∈M) (hr : r∈M) (hs : s∈M)
    (pq : 0 < area h p q) (pr : 0 < area h p r) (ps : 0 < area h p s)
    (qr : 0 < area h q r) (qs : 0 < area h q s) (rs : 0 < area h r s) :
    word h p q r s ∈ allowed ∧ defect p q r s = parity (word h p q r s) := by
  have diff {x y : Point} (xy : 0 < area h x y) : x≠y := by
    rintro rfl
    simp [area,mul_comm] at xy
  have a := gp p hp q hq r hr (diff pq) (diff pr) (diff qr)
  have b := gp p hp q hq s hs (diff pq) (diff ps) (diff qs)
  have c := gp p hp r hr s hs (diff pr) (diff ps) (diff rs)
  have d := gp q hq r hr s hs (diff qr) (diff qs) (diff rs)
  exact ⟨word_mem pq pr ps qr qs rs,fifth_xor pq pr ps qr qs rs
    (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d)⟩

#print axioms word_mem
#print axioms fifth_xor
#print axioms rooted_constraints

end E107RootedPacket
