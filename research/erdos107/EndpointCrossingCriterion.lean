import ZeroCrossingSegments
import MandatoryCapEdges

/-! # When a single crossing must use an extreme flank

Let l and r be the extreme flanks in the two anchor ray orders. A
single affine direction comparison suffices to make their crossing
regions cover those of the intermediate flanks. It holds throughout
the twelve canonical integer drawings, even though it can change
when the stationary order type is preserved.
-/
namespace E107EndpointCrossing
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (segments_meet_iff)
open E107MandatoryCapEdges (Source coordinate plane point turn)

def Crosses (c a x z : Point) := ¬Disjoint (openSegment ℝ c a) (openSegment ℝ x z)

noncomputable def direction (c a l r : Point) : ℝ :=
  (l.1-a.1)*(r.2-c.2)-(l.2-a.2)*(r.1-c.1)

private theorem pencil_identity (c a l r z : Point) :
    orient c a r * orient a l z = orient c a l * orient c r z +
      orient c a r * orient c a l + direction c a l r * orient c a z := by
  unfold orient direction
  ring

/-- A point below the chord and on the nonnegative side of cr is
strictly on the positive side of al whenever det(l−a,r−c)≤0. -/
theorem endpoint_bridge {c a l r z : Point}
    (leftHigh : 0<orient c a l) (rightHigh : 0<orient c a r) (below : orient c a z<0)
    (angle : direction c a l r ≤ 0) (side : 0≤orient c r z) : 0<orient a l z := by
  apply (mul_pos_iff_of_pos_left rightHigh).mp
  rw [pencil_identity]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg leftHigh.le side) (mul_pos rightHigh leftHigh))
    (mul_nonneg_of_nonpos_of_nonpos angle below.le)

private theorem outside_signs {c a l r m z : Point}
    (leftHigh : 0<orient c a l) (midHigh : 0<orient c a m) (rightHigh : 0<orient c a r)
    (below : orient c a z<0) (first : 0<orient c l m) (last : 0<orient a m r)
    (hit : Crosses c a m z) : orient c l z < 0 ∧ 0 < orient a r z := by
  obtain ⟨near,far⟩:=(segments_meet_iff midHigh below).mp hit
  have leftId : orient c a m * orient c l z =
      orient c a l * orient c m z + orient c a z * orient c l m := by unfold orient; ring
  have rightId : orient c a m * orient a r z =
      orient c a r * orient a m z - orient c a z * orient a m r := by unfold orient; ring
  exact ⟨neg_of_mul_neg_right (leftId.trans_lt (add_neg (mul_neg_of_pos_of_neg leftHigh near)
    (mul_neg_of_neg_of_pos below first))) midHigh.le,
    (mul_pos_iff_of_pos_left midHigh).mp (rightId.trans_gt
      (sub_pos.mpr ((mul_neg_of_neg_of_pos below last).trans (mul_pos rightHigh far))))⟩

/-- With this direction comparison, an intermediate crossing forces a
second crossing on one of the two extreme flanks. No angular order
or position is required of any additional observers. -/
theorem extreme_covers {c a l r m z : Point}
    (leftHigh : 0<orient c a l) (midHigh : 0<orient c a m) (rightHigh : 0<orient c a r)
    (below : orient c a z<0) (first : 0<orient c l m) (last : 0<orient a m r)
    (angle : direction c a l r ≤ 0) (hit : Crosses c a m z) :
    Crosses c a l z ∨ Crosses c a r z := by
  obtain ⟨near,far⟩:=outside_signs leftHigh midHigh rightHigh below first last hit
  by_cases right : orient c r z<0
  · exact Or.inr ((segments_meet_iff rightHigh below).mpr ⟨right,far⟩)
  · exact Or.inl ((segments_meet_iff leftHigh below).mpr
      ⟨near,endpoint_bridge leftHigh rightHigh below angle (le_of_not_gt right)⟩)

/-- If the interior flank crosses alone, its observer must lie far enough
below the anchor line for the two outer crossing intervals to separate. -/
theorem isolated_crossing_depth {c a l r m z : Point}
    (leftHigh : 0<orient c a l) (midHigh : 0<orient c a m) (rightHigh : 0<orient c a r)
    (below : orient c a z<0) (first : 0<orient c l m) (last : 0<orient a m r)
    (hit : Crosses c a m z) (clearL : ¬Crosses c a l z) (clearR : ¬Crosses c a r z) :
    orient c a l * orient c a r ≤ direction c a l r * -(orient c a z) := by
  obtain ⟨near,far⟩:=outside_signs leftHigh midHigh rightHigh below first last hit
  have neg : orient a l z ≤ 0 := le_of_not_gt (fun h=>
    clearL ((segments_meet_iff leftHigh below).mpr ⟨near,h⟩))
  have pos : 0 ≤ orient c r z := le_of_not_gt (fun h=>
    clearR ((segments_meet_iff rightHigh below).mpr ⟨h,far⟩))
  nlinarith only [pencil_identity c a l r z, mul_nonpos_of_nonneg_of_nonpos rightHigh.le neg,
    mul_nonneg leftHigh.le pos]

private def directionZ (s : Source) : ℤ :=
  let q:=coordinate s
  ((q 2).1-(q 1).1)*((q 18).2-(q 0).2)-((q 2).2-(q 1).2)*((q 18).1-(q 0).1)

private theorem data : ∀ s : Source, directionZ s ≤ 0 ∧
    0 < turn (coordinate s) 0 1 2 ∧ 0 < turn (coordinate s) 0 1 18 ∧
    ∀ (i : Fin 19), 2 < i.val → i.val < 18 → 0 < turn (coordinate s) 0 1 i ∧
      0 < turn (coordinate s) 0 2 i ∧ 0 < turn (coordinate s) 1 i 18 := by decide +kernel

private theorem cast_turn (s : Source) (i j k : Fin 19) :
    orient (point s i) (point s j) (point s k)=(turn (coordinate s) i j k : ℝ) := by
  simp only [orient,point,plane,turn,Int.cast_sub,Int.cast_mul]

/-- In all twelve canonical coordinate realizations, a crossing at any
of labels 3 through 17 entails a crossing at label 2 or at label 18. -/
theorem canonical_extreme_covers (s : Source) (i : Fin 19) (lo : 2 < i.val) (hi : i.val < 18)
    (z : Point) (below : orient (point s 0) (point s 1) z<0)
    (cross : Crosses (point s 0) (point s 1) (point s i) z) :
    Crosses (point s 0) (point s 1) (point s 2) z ∨ Crosses (point s 0) (point s 1) (point s 18) z := by
  obtain ⟨angle,left,right,inside⟩ := data s
  obtain ⟨mid,first,last⟩ := inside i lo hi
  have dirCast : direction (point s 0) (point s 1) (point s 2) (point s 18)=(directionZ s:ℝ) := by
    simp only [direction,point,plane,directionZ,Int.cast_mul,Int.cast_sub]
  apply extreme_covers _ _ _ below _ _ _ cross
  · rw [cast_turn]; exact_mod_cast left
  · rw [cast_turn]; exact_mod_cast mid
  · rw [cast_turn]; exact_mod_cast right
  · rw [cast_turn]; exact_mod_cast first
  · rw [cast_turn]; exact_mod_cast last
  · rw [dirCast]; exact_mod_cast angle

#print axioms endpoint_bridge
#print axioms isolated_crossing_depth
#print axioms extreme_covers
#print axioms canonical_extreme_covers
end E107EndpointCrossing
