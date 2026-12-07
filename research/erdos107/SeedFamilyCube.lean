import SeedFamilyCoordinates

/-! # A continuous three-parameter family with eight distinct stationary order types

Move the abscissae of flanks 4 and 7 independently left by at most one unit,
and the ordinate of flank 9 down by at most 22 units. Every other stationary
coordinate stays at its rescaled integer reference value.
-/
namespace E107SeedFamily
open E107MutationSaturation (Point orient)
open E107JointInsertion (normalize)
open scoped BigOperators

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def changed (s : Corner) (i j k : I) : Bool :=
  let t := (normalize ((large i,large j,large k),true)).1
  (s.1 && t==(4,6,12)) || (s.2.1 && t==(2,7,8)) || (s.2.2 && t==(8,9,18))

/-- At each integer corner, exactly the triangles indexed by its three bits change sign. -/
theorem corner_orientations : ∀ s : Corner, ∀ i j k : I,
    if ref i j k=0 then area (integerCorner s) i j k=0
    else if changed s i j k then ref i j k * area (integerCorner s) i j k < 0
    else 0 < ref i j k * area (integerCorner s) i j k := by decide +kernel

private theorem outside_no_change : ∀ s : Corner, ∀ i j k : I,
    omitted (large i,large j,large k)=false → changed s i j k=false := by decide +kernel

theorem corner_supported (s : Corner) : Supported (integerCorner s) := by
  intro i j k outside nz
  simpa only [nz,if_false,outside_no_change s i j k outside,Bool.false_eq_true] using
    corner_orientations s i j k

private theorem reference_regular : ∀i j k : I, i≠j → i≠k → j≠k → ref i j k≠0 := by decide +kernel

theorem corner_regular (s : Corner) (i j k : I) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    area (integerCorner s) i j k ≠ 0 := by
  have h := corner_orientations s i j k
  rw [if_neg (reference_regular i j k ij ik jk)] at h
  intro equal
  simp only [equal,mul_zero,lt_self_iff_false] at h
  split at h <;> exact h

/-- The sum of the degree-square moments of the 4-edge and 5-edge graphs. -/
def momentCode (s : Corner) : ℕ :=
  256 + (if s.1 then 8 else 0) + (if s.2.1 then 20 else 0) - (if s.2.2 then 4 else 0)

theorem corner_moments : ∀ s : Corner,
    edgeMoment (integerCorner s) 4 + edgeMoment (integerCorner s) 5 = momentCode s := by decide +kernel

private theorem code_injective : Function.Injective momentCode := by
  change ∀ i j : Corner, momentCode i=momentCode j → i=j
  decide +kernel

/-- No bijection of the nineteen vertices identifies two corners, even allowing reflection. -/
theorem corners_inequivalent {s t : Corner} (ne : s≠t) : ¬SameUnlabeledOrder (integerCorner s) (integerCorner t) := by
  intro h
  apply ne (code_injective ?_)
  rw [←corner_moments,←corner_moments,edge_moment_invariant h 4,edge_moment_invariant h 5]

noncomputable def box (u v w : ℝ) (i : I) : Point :=
  ((baseSeed i).1-u*xFour i-v*xSeven i,(baseSeed i).2-w*yNine i)

private noncomputable def score (u v w : ℝ) (i j k : I) : ℝ :=
  (ref i j k : ℝ) * orient (box u v w i) (box u v w j) (box u v w k)

private theorem at_corner (a b c : Bool) (i j k : I) :
    score (unitBit a) (unitBit b) (unitBit c) i j k =
      ((ref i j k * area (integerCorner (a,b,c)) i j k : ℤ) : ℝ) := by
  simp [score,box,area,integerCorner,orient]

private theorem x_four_affine (u v w : ℝ) (i j k : I) :
    score u v w i j k = (1-u)*score 0 v w i j k+u*score 1 v w i j k := by
  simp only [score,box,orient];ring

private theorem x_seven_affine (u v w : ℝ) (i j k : I) :
    score u v w i j k = (1-v)*score u 0 w i j k+v*score u 1 w i j k := by
  simp only [score,box,orient];ring

private theorem y_nine_affine (u v w : ℝ) (i j k : I) :
    score u v w i j k = (1-w)*score u v 0 i j k+w*score u v 1 i j k := by
  simp only [score,box,orient];ring

private theorem interpolate {t a b : ℝ} (ht : t∈Set.Icc 0 1) (ha : 0<a) (hb : 0<b) :
    0 < (1-t)*a+t*b := by
  by_cases zero : t=0
  · simpa [zero] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm zero)) hb)

/-- All nonexceptional triangle signs agree throughout the entire closed parameter cube. -/
theorem cube_supported {u v w : ℝ} (hu : u∈Set.Icc 0 1) (hv : v∈Set.Icc 0 1)
    (hw : w∈Set.Icc 0 1) : Agrees (box u v w) := by
  intro i j k used nz
  have positive (a b c : Bool) : 0<score (unitBit a) (unitBit b) (unitBit c) i j k := by
    rw [at_corner]
    exact_mod_cast corner_supported (a,b,c) i j k used nz
  have hW (a b : Bool) : 0<score (unitBit a) (unitBit b) w i j k := by
    rw [y_nine_affine _ _ w]
    exact interpolate hw (by simpa [unitBit] using positive a b false) (by simpa [unitBit] using positive a b true)
  have hV (a : Bool) : 0<score (unitBit a) v w i j k := by
    rw [x_seven_affine _ v]
    exact interpolate hv (by simpa [unitBit] using hW a false) (by simpa [unitBit] using hW a true)
  change 0<score u v w i j k
  rw [x_four_affine u]
  exact interpolate hu (by simpa [unitBit] using hV false) (by simpa [unitBit] using hV true)

#print axioms corner_orientations
#print axioms corner_regular
#print axioms corner_moments
#print axioms corners_inequivalent
#print axioms cube_supported
end E107SeedFamily
