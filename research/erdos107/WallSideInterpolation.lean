import RealWallGeometry

/-! # Transferring a stationary secant across a vertical wall

At the crossing position the moving vertex lies strictly between the two
fixed anchors. If a stationary secant gives both anchors the same weak
sign and at least one anchor a strict sign, that strict sign holds at
the moving vertex after any legal crossing. The crossing position along
the anchor segment need not be specified.
-/
namespace E107WallInterpolation

open Finset E107RealWallEdge E107RationalWall E107RealWallGeometry
open E107MutationSaturation (Point orient Signed)
open scoped Classical

def place {m} (x y : Fin m → ℝ) (i : Fin m) : Point := (x i,y i)

theorem old_turn {m} (b : Fin m) (x y : Fin m → ℝ) (v : ℝ) (i j k) :
    turn b false (x,y,v) i j k = orient (place x y i) (place x y j) (place x y k) := by
  simp [turn,height,orient,place]

theorem new_turn {m} (b : Fin m) (x y : Fin m → ℝ) (v : ℝ) (i j k) :
    turn b true (x,y,v) i j k =
      orient (place x (height b true (x,y,v)) i) (place x (height b true (x,y,v)) j)
        (place x (height b true (x,y,v)) k) := rfl

theorem fixed {m} {b i : Fin m} (x y : Fin m → ℝ) (v : ℝ) (other : i ≠ b) :
    place x (height b true (x,y,v)) i = place x y i := by simp [place,height,other]

private def weight (s : Bool) : ℝ := if s then 1 else -1
private theorem signed_weight (s : Bool) (r : ℝ) : Signed s r ↔ 0 < weight s * r := by
  cases s <;> simp [Signed,weight]

/-- The interpolation identity remains usable when one of the anchors is on
the secant, as occurs for every secant through a single anchor. -/
theorem halfplane_after {a b c d u v : Point} {s : ℝ}
    (left : a.1 < b.1) (right : b.1 < c.1) (sameX : d.1=b.1) (up : b.2<d.2)
    (pre : 0<orient a b c) (post : orient a d c<0)
    (stable : 0<orient u v b * orient u v d) (nonzero : s≠0)
    (first : 0 ≤ s * orient u v a) (last : 0 ≤ s * orient u v c)
    (strict : 0 < s * orient u v a ∨ 0 < s * orient u v c) : 0 < s * orient u v d := by
  have equation :
      (d.2-b.2)*((c.1-b.1)*(s * orient u v a)+(b.1-a.1)*(s * orient u v c)) =
        orient a b c * (s * orient u v d) - orient a d c * (s * orient u v b) := by
    unfold orient
    rw [sameX]
    ring
  have blend : 0 < (c.1-b.1)*(s * orient u v a)+(b.1-a.1)*(s * orient u v c) := by
    rcases strict with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr right) h) (mul_nonneg (sub_nonneg.mpr left.le) last)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr right.le) first) (mul_pos (sub_pos.mpr left) h)
  have same : 0 < (s * orient u v b)*(s * orient u v d) := by
    calc
      0 < s^2 * (orient u v b*orient u v d) := mul_pos (sq_pos_of_ne_zero nonzero) stable
      _ = _ := by ring
  rcases mul_pos_iff.mp same with h|h
  · exact h.2
  · exact ((sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos pre.le h.2.le).trans
      (mul_nonneg_of_nonpos_of_nonpos post.le h.1.le))).not_gt
      (equation ▸ mul_pos (sub_pos.mpr up) blend)).elim

theorem post_negative {m} {a b c : Fin m} {x y : Fin m→ℝ} {v : ℝ} (ab : a<b) (bc : b<c)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c}) :
    turn b true (x,y,v) a b c < 0 := by
  have h:=single a b c ab.ne (ab.trans bc).ne bc.ne
  rw [if_pos rfl] at h
  exact neg_of_mul_neg_right h positive.le

/-- Signs at the ends of any stationary pair line determine its sign at the
moving label. A repeated anchor contributes a vanishing determinant. -/
theorem anchor_side {m} {a b c i j : Fin m} {x y : Fin m→ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (ij : i≠j) (ib : i≠b) (jb : j≠b)
    (other : ¬((i=a ∧ j=c) ∨ (i=c ∧ j=a))) (s : Bool)
    (atA : i≠a → j≠a → Signed s (turn b false (x,y,v) i j a))
    (atC : i≠c → j≠c → Signed s (turn b false (x,y,v) i j c)) :
    Signed s (turn b true (x,y,v) i j b) := by
  let p := place x y
  let q := place x (height b true (x,y,v))
  have ac := (ab.trans bc).ne
  have outside : (i≠a ∧ j≠a) ∨ (i≠c ∧ j≠c) := by grind
  have different : ({i,j,b} : Finset (Fin m)) ≠ {a,b,c} := by
    intro eq
    rcases outside with h|h
    · have : a∈({i,j,b} : Finset (Fin m)) := eq ▸ (by simp)
      simp only [mem_insert,mem_singleton,Ne.symm h.1,Ne.symm h.2,ab.ne,or_self] at this
    · have : c∈({i,j,b} : Finset (Fin m)) := eq ▸ (by simp)
      simp only [mem_insert,mem_singleton,Ne.symm h.1,Ne.symm h.2,bc.ne',or_self] at this
  have stable := single i j b ij ib jb
  rw [if_neg different,old_turn,new_turn,fixed x y v ib,fixed x y v jb] at stable
  have take (k : Fin m) (h : i≠k→j≠k→Signed s (turn b false (x,y,v) i j k)) :
      0 ≤ weight s * orient (p i) (p j) (p k) := by
    by_cases one : i=k
    · subst k;simp [orient,mul_comm]
    by_cases two : j=k
    · subst k;simp [orient,mul_comm]
    exact ((signed_weight ..).mp ((old_turn ..) ▸ h one two)).le
  have strict : 0 < weight s * orient (p i) (p j) (p a) ∨
      0 < weight s * orient (p i) (p j) (p c) := by
    rcases outside with ha|hc
    · exact Or.inl ((signed_weight ..).mp ((old_turn ..) ▸ atA ha.1 ha.2))
    · exact Or.inr ((signed_weight ..).mp ((old_turn ..) ▸ atC hc.1 hc.2))
  have neg := post_negative ab bc positive single
  rw [new_turn,fixed x y v ab.ne,fixed x y v bc.ne'] at neg
  have nz : weight s ≠ 0 := by cases s <;> norm_num [weight]
  have h := halfplane_after (a:=p a) (b:=p b) (c:=p c) (d:=q b) (u:=p i) (v:=p j)
    (order ab) (order bc) rfl (by simpa [p,q,place,height] using rise)
    ((old_turn ..) ▸ positive) neg stable nz (take _ atA) (take _ atC) strict
  rw [new_turn,fixed x y v ib,fixed x y v jb]
  exact (signed_weight ..).mpr h

/-- All new convex sevens containing an opposite-side insertion already
existed at the first endpoint of the wall. -/
theorem survives_with_old {m} {a b c e : Fin m} {x y : Fin m→ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (eb : e≠b) (below : turn b false (x,y,v) c a e < 0) {S : Finset (Fin m)}
    (member : e∈S) (conv : Polygon b (x,height b true (x,y,v),v) S) :
    Polygon b (x,y,v) S := by
  let pre := turn b false (x,y,v)
  let post := turn b true (x,y,v)
  have around (w : Bool) (i j k : Fin m) :
      turn b w (x,y,v) i j k = turn b w (x,y,v) j k i := by unfold turn;ring
  have opp : (0:ℝ)<pre a c e := by
    rw [show pre a c e= -pre c a e by dsimp [pre,turn];ring]
    exact neg_pos.mpr below
  have ae : a≠e := by rintro rfl; simp [pre,turn] at opp
  have ce : c≠e := by rintro rfl; simp [pre,turn,mul_comm] at opp
  have left : 0 < post e a b := by
    apply anchor_side (s:=true) order ab bc rise positive single ae.symm eb ab.ne (by grind)
    · intro _ h; exact (h rfl).elim
    · intro _ _;change 0<pre e a c;rw [show pre e a c=pre a c e from around ..]; exact opp
  have right : 0 < post c e b := by
    apply anchor_side (s:=true) order ab bc rise positive single ce bc.ne' eb (by grind)
    · intro _ _;change 0<pre c e a;rw [←show pre a c e=pre c e a from around ..];exact opp
    · intro h _;exact (h rfl).elim
  have untouched : post a c e=pre a c e := by simp [post,pre,turn,height,ab.ne,bc.ne',eb]
  have away : ¬({a,b,c}:Finset (Fin m)) ⊆ S := by
    intro inc
    have h1 : 0<post a b e := by
      change 0 < turn b true (x,y,v) a b e
      rw [←around true e a b]
      exact left
    have h2 : 0<post b c e := by
      change 0 < turn b true (x,y,v) b c e
      rw [around true b c e]
      exact right
    have h3 : 0<post a c e := untouched.symm ▸ opp
    have negative : post a b c<0 := post_negative ab bc positive single
    have bad := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos negative h1) h3) h2
    have nonneg := conv a (inc (by simp)) b (inc (by simp)) c (inc (by simp)) e member
    change 0 ≤ post a b c * post a b e * post a c e * post b c e at nonneg
    exact nonneg.not_gt bad
  obtain ⟨p,q,wall,_,old,new⟩:=rational_model order ab bc rise positive single
  exact (old _).mpr ((E107MutationWall.convex_unchanged wall.single (subset_univ S) away).mpr
    ((new _).mp conv))

#print axioms halfplane_after
#print axioms anchor_side
#print axioms survives_with_old
end E107WallInterpolation
