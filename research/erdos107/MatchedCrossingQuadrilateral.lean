import TwoCrossingPattern
import WedgeCapArc

/-! # Two isolated crossings with different flank endpoints

Suppose two segments cross the open anchor chord, while exchanging their
old endpoints gives two segments that miss it. If the flanks have the
same order at both anchors, the four endpoints form a convex quadrilateral
whose diagonals are precisely the two crossing segments. Both anchors and
every intervening flank see the old endpoints in the same order.

If both segments come from flank 4, their relative orders can differ.
For each of their endpoints the ambiguous sign at flank 5 has a direct
geometric meaning: it is the sign of the line of the swapped twins.
-/
namespace E107MatchedCrossings
open Finset E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)

private theorem rotate (o a b : Point) : orient o a b = orient a b o := by unfold orient;ring
private theorem swap (o a b : Point) : orient o a b = -orient o b a := by unfold orient;ring
private theorem reverse (o a b : Point) : orient o a b = -orient b a o := by unfold orient;ring

private theorem swapFirst (o a b : Point) : orient o a b = -orient a o b := by unfold orient;ring

private theorem height_identity (c a o x t y : Point) :
    (orient c a t - orient c a o)*orient o x y =
    (orient c a y - orient c a o)*orient o x t + (orient c a x - orient c a o)*orient o t y := by
  unfold orient;ring

private theorem fan {c a o x t y : Point}
    (ordered : (orient c a o < orient c a x ∧ orient c a o < orient c a t ∧ orient c a o < orient c a y) ∨
               (orient c a x < orient c a o ∧ orient c a t < orient c a o ∧ orient c a y < orient c a o))
    (front : 0<orient o x t) (back : 0<orient o t y) : 0<orient o x y := by
  have id := height_identity c a o x t y
  rcases ordered with ⟨hx,ht,hy⟩ | ⟨hx,ht,hy⟩
  · exact (mul_pos_iff_of_pos_left (sub_pos.mpr ht)).mp (id.trans_gt
      (add_pos (mul_pos (sub_pos.mpr hy) front) (mul_pos (sub_pos.mpr hx) back)))
  · apply lt_of_not_ge
    intro nonpos
    exact (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.le) nonpos).not_gt (id.trans_lt
      (add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hy) front) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) back)))

private theorem old_order {c a o t z w : Point} (flat : orient c a o=0) (above : 0<orient c a t)
    (left : orient c a z<0) (right : orient c a w<0)
    (tz : 0<orient o t z) (tw : orient o t w<0) : 0<orient o z w := by
  have id := height_identity c a o z t w
  rw [flat,sub_zero,sub_zero,sub_zero,swap o z t] at id
  exact (mul_pos_iff_of_pos_left above).mp (id.trans_gt
    (add_pos (mul_pos_of_neg_of_neg right (neg_neg_of_pos tz)) (mul_pos_of_neg_of_neg left tw)))

/-- All four positive three-point turns in the displayed order. -/
structure Quad (r s z w : Point) : Prop where
  firstOld : 0<orient r s z
  secondOld : 0<orient r s w
  firstFlank : 0<orient r z w
  secondFlank : 0<orient s z w

theorem Quad.convex {r s z w : Point} (q : Quad r s z w) :
    ConvexIndependent ℝ (![r,s,z,w] : Fin 4 → Point) := by
  apply E107WedgeCapArc.convex_positive (by decide : 3≤4)
  intro i j k ij jk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact q.firstOld | exact q.secondOld | exact q.firstFlank | exact q.secondFlank |
      (exfalso; revert ij jk;decide)

/-- The original two segments intersect one another in their interiors. -/
theorem Quad.diagonals {r s z w : Point} (q : Quad r s z w) :
    ¬Disjoint (openSegment ℝ r z) (openSegment ℝ s w) := by
  have below : orient r z s<0 := (swap r z s).trans_lt (neg_neg_of_pos q.firstOld)
  rw [openSegment_symm ℝ s w]
  apply (segments_meet_iff q.firstFlank below).mpr
  exact ⟨(swap r w s).trans_lt (neg_neg_of_pos q.secondOld), (rotate s z w) ▸ q.secondFlank⟩

private theorem mixed_signs {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (orders : FlankOrders p) {r s z w : Label} (wr : Wing r) (ws : Wing s) (ez : Extra z) (ew : Extra w)
    (leftOrder : r<s) (rightOrder : otherRank r<otherRank s)
    (rz : Crosses p r z) (sw : Crosses p s w) (rw : ¬Crosses p r w) (sz : ¬Crosses p s z) :
    0<orient (p 0) (p s) (p z) ∧ orient (p 1) (p r) (p w)<0 := by
  obtain ⟨_,az⟩ := (segments_meet_iff (hi r wr) (lo z ez)).mp rz
  obtain ⟨cw,_⟩ := (segments_meet_iff (hi s ws) (lo w ew)).mp sw
  have far := later_positive (hi r wr) (hi s ws) (lo z ez) ((orders r s wr ws).2 rightOrder) az
  have near := earlier_negative (hi s ws) (hi r wr) (lo w ew) ((orders r s wr ws).1 leftOrder) cw
  have apart : orient (p 1) (p r) (p w)≠0 := gp 1 r w (by rintro rfl; exact (by decide : ¬Wing 1) wr)
    (by rintro rfl;exact (by decide : ¬Extra 1) ew) (by rintro rfl;have := wr.2;unfold Extra at ew;omega)
  exact ⟨(agrees_away gp hi lo ws ez sz).mpr far,
    lt_of_le_of_ne (le_of_not_gt (fun h=>near.not_gt ((agrees_away gp hi lo wr ew rw).mpr h))) apart⟩

/-- Only the two selected crossings and the two misses on their endpoints
are needed. Other vertices may have any crossing incidences. -/
theorem matched {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (orders : FlankOrders p) {r s z w : Label} (wr : Wing r) (ws : Wing s) (ez : Extra z) (ew : Extra w)
    (leftOrder : r<s) (rightOrder : otherRank r<otherRank s)
    (rz : Crosses p r z) (sw : Crosses p s w) (rw : ¬Crosses p r w) (sz : ¬Crosses p s z) :
    0<orient (p 0) (p z) (p w) ∧ 0<orient (p 1) (p z) (p w) ∧ Quad (p r) (p s) (p z) (p w) := by
  have x:=hi r wr
  have y:=hi s ws
  have l:=lo z ez
  have h:=lo w ew
  obtain ⟨cz,az⟩:=(segments_meet_iff x l).mp rz
  obtain ⟨cw,aw⟩:=(segments_meet_iff y h).mp sw
  obtain ⟨positive,negative⟩:=mixed_signs gp hi lo orders wr ws ez ew leftOrder rightOrder rz sw rw sz
  have c : orient (p 0) (p 1) (p 0)=0 := by unfold orient;ring
  have a : orient (p 0) (p 1) (p 1)=0 := by unfold orient;ring
  refine ⟨old_order c y l h positive cw,old_order a x l h az negative,?_⟩
  constructor
  · rw [←rotate (p z) (p r) (p s)]
    apply fan (c:=p 0) (a:=p 1) (t:=p 0) (Or.inl ⟨l.trans x,c ▸ l,l.trans y⟩)
    · exact (reverse ..).trans_gt (neg_pos.mpr cz)
    · exact (rotate ..).trans_gt positive
  · rw [←rotate (p w) (p r) (p s)]
    apply fan (c:=p 0) (a:=p 1) (t:=p 1) (Or.inl ⟨h.trans x,a ▸ h,h.trans y⟩)
    · exact (reverse ..).trans_gt (neg_pos.mpr negative)
    · exact (rotate ..).trans_gt aw
  · apply fan (c:=p 0) (a:=p 1) (t:=p 1) (Or.inr ⟨l.trans x,a ▸ x,h.trans x⟩)
    · exact (rotate (p 1) (p r) (p z)) ▸ az
    · exact (swapFirst ..).trans_gt (neg_pos.mpr negative)
  · apply fan (c:=p 0) (a:=p 1) (t:=p 0) (Or.inr ⟨l.trans y,c ▸ y,h.trans y⟩)
    · exact (rotate (p 0) (p s) (p z)) ▸ positive
    · exact (swapFirst ..).trans_gt (neg_pos.mpr cw)

/-- Every intervening flank lies strictly on the same side of the old secant
as the two anchors whenever its segment to the first old point is clear. -/
theorem between {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    {r t s z w : Label} (wr : Wing r) (wt : Wing t) (ws : Wing s) (ez : Extra z) (ew : Extra w)
    (right : otherRank r<otherRank t) (left : t<s)
    (rz : Crosses p r z) (sw : Crosses p s w) (tz : ¬Crosses p t z) : 0<orient (p t) (p z) (p w) := by
  have x:=hi t wt
  have l:=lo z ez
  have h:=lo w ew
  have one := (segments_meet_iff (hi r wr) l).mp rz
  have two := (segments_meet_iff (hi s ws) h).mp sw
  have pos := (agrees_away gp hi lo wt ez tz).mpr
    (later_positive (hi r wr) x l ((orders r t wr wt).2 right) one.2)
  have neg := earlier_negative (hi s ws) x h ((orders t s wt ws).1 left) two.1
  have c : orient (p 0) (p 1) (p 0)=0 := by unfold orient;ring
  apply fan (c:=p 0) (a:=p 1) (t:=p 0) (Or.inr ⟨l.trans x,c ▸ x,h.trans x⟩)
  · exact (rotate (p 0) (p t) (p z)) ▸ pos
  · exact (swapFirst ..).trans_gt (neg_pos.mpr neg)

/-- The remaining unconstrained comparison for a singleton crossing at 4
is exactly the sign of the side of the twin line on which the observer lies. -/
theorem twin_line_bit {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p) {z : Label}
    (ez : Extra z) (hit : Crosses p 4 z) (clear : ¬Crosses p 5 z) :
    (0<orient (p 0) (p 5) (p z) ↔ 0<orient (p 4) (p 5) (p z)) ∧
    (0<orient (p 1) (p 5) (p z) ↔ 0<orient (p 4) (p 5) (p z)) := by
  have l:=lo z ez
  have x:=hi 4 (by decide)
  have y:=hi 5 (by decide)
  have one := (segments_meet_iff x l).mp hit
  have both := agrees_away gp hi lo (by decide : Wing 5) ez clear
  have c : orient (p 0) (p 1) (p 0)=0 := by unfold orient;ring
  have a : orient (p 0) (p 1) (p 1)=0 := by unfold orient;ring
  have eq : 0<orient (p 0) (p 5) (p z) ↔ 0<orient (p 4) (p 5) (p z) := by
    constructor
    · intro pos
      rw [←rotate (p z) (p 4) (p 5)]
      apply fan (c:=p 0) (a:=p 1) (t:=p 0) (Or.inl ⟨l.trans x,c ▸ l,l.trans y⟩)
      · exact (reverse ..).trans_gt (neg_pos.mpr one.1)
      · exact (rotate ..).trans_gt pos
    · intro t
      by_contra no
      have notA := mt both.mpr no
      have away := gp 1 5 z (by decide) (by rintro rfl;exact (by decide : ¬Extra 1) ez)
        (by rintro rfl;exact (by decide : ¬Extra 5) ez)
      have neg := lt_of_le_of_ne (le_of_not_gt notA) away
      have flipped : 0<orient (p z) (p 5) (p 4) := by
        apply fan (c:=p 0) (a:=p 1) (t:=p 1) (Or.inl ⟨l.trans y,a ▸ l,l.trans x⟩)
        · exact (reverse ..).trans_gt (neg_pos.mpr neg)
        · exact (rotate ..).trans_gt one.2
      rw [reverse (p z) (p 5) (p 4)] at flipped
      exact lt_asymm t (neg_pos.mp flipped)
  exact ⟨eq,both.symm.trans eq⟩

/-- If both active segments use the first twin but their exceptional
signs differ, the observer on the positive side of the twin line comes
first at each anchor. The second twin sees this same order. -/
theorem repeated_opposite_bits {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    {z w : Label} (ez : Extra z) (ew : Extra w) (cz : Crosses p 4 z) (cw : Crosses p 4 w)
    (clearZ : ¬Crosses p 5 z) (clearW : ¬Crosses p 5 w)
    (left : 0<orient (p 4) (p 5) (p z)) (right : orient (p 4) (p 5) (p w)<0) :
    0<orient (p 0) (p z) (p w) ∧ 0<orient (p 1) (p z) (p w) ∧ 0<orient (p 5) (p z) (p w) := by
  have zs:=twin_line_bit gp hi lo ez cz clearZ
  have ws:=twin_line_bit gp hi lo ew cw clearW
  have neg (a : Label) (neq : a≠5) (notOld : a≠w)
      (imp : 0<orient (p a) (p 5) (p w) → 0<orient (p 4) (p 5) (p w)) :
      orient (p a) (p 5) (p w)<0 :=
    lt_of_le_of_ne (le_of_not_gt (mt imp right.not_gt))
      (gp a 5 w neq notOld (by rintro rfl;exact (by decide : ¬Extra 5) ew))
  have c : orient (p 0) (p 1) (p 0)=0 := by unfold orient;ring
  have a : orient (p 0) (p 1) (p 1)=0 := by unfold orient;ring
  have negC:=neg 0 (by decide) (by rintro rfl;exact (by decide : ¬Extra 0) ew) ws.1.mp
  have negA:=neg 1 (by decide) (by rintro rfl;exact (by decide : ¬Extra 1) ew) ws.2.mp
  have x:=hi 5 (by decide)
  have l:=lo z ez
  have h:=lo w ew
  refine ⟨old_order c x l h (zs.1.mpr left) negC,old_order a x l h (zs.2.mpr left) negA,?_⟩
  apply fan (c:=p 0) (a:=p 1) (t:=p 0) (Or.inr ⟨l.trans x,c ▸ x,h.trans x⟩)
  · exact (rotate (p 0) (p 5) (p z)) ▸ (zs.1.mpr left)
  · exact (swapFirst ..).trans_gt (neg_pos.mpr negC)

#print axioms Quad.convex
#print axioms Quad.diagonals
#print axioms matched
#print axioms between
#print axioms repeated_opposite_bits
#print axioms twin_line_bit
end E107MatchedCrossings
