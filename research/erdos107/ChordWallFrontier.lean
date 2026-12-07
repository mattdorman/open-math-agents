import GuardedChordClassification
import ChordRepairWall

/-! # The 48 seed profiles left by the two automatic wall repairs -/
open private E107ChordRepair.stationary_seven from ChordRepairWall

namespace E107ChordCensus
open Finset E107RationalWall E107RealWallEdge E107RealWallGeometry
open E107WallInterpolation (place)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)
open E107SeedGuardCensus (encode decode_encode)

variable {m : ℕ} (f : I ↪ Fin m) (b : Fin m) {x y : Fin m → ℝ} {v : ℝ}
variable (order : StrictMono x) (ab : f 1 < b) (bc : b < f 0) (rise : y b < v)
variable (positive : 0 < turn b false (x,y,v) (f 1) b (f 0)) (single : Single b (x,y,v) {f 1,b,f 0})
variable (away : ∀ i, f i ≠ b) {w : Word} (fit : Fits (place x y ∘ f) w)
include order ab bc rise positive single away fit

/-- The opposite points may be anywhere. An avoiding post endpoint must have
one of the 48 realized seed profiles with neither automatic repair. -/
theorem post_avoider_code
    (absent : ¬ ∃ S : Finset (Fin m), S.card = 7 ∧ InConvexPosition x (height b true (x,y,v)) S) :
    encode w ∈ noHexCodes := by
  have before := E107SeedGuardCensus.avoiding_member fit (by
    rintro ⟨g, convex⟩
    exact absent (E107ChordRepair.stationary_seven f b x y v away convex))
  obtain ⟨_,h6,h8,h9⟩ := E107ChordRepair.eight_bits_off f b order ab bc rise positive single away fit absent
  exact mem_filter.mpr ⟨before, by simp [quiet,decode_encode,h6,h8,h9]⟩

/-- Every realization elsewhere in the fourteen-sign family has a heptagon
at the post endpoint of a legal wall move, without a bound on crossings. -/
theorem post_outside_48 (outside : encode w ∉ noHexCodes) :
    ∃ S : Finset (Fin m), S.card = 7 ∧ InConvexPosition x (height b true (x,y,v)) S := by
  by_contra absent
  exact outside (post_avoider_code f b order ab bc rise positive single away fit absent)

#print axioms post_avoider_code
#print axioms post_outside_48
end E107ChordCensus
