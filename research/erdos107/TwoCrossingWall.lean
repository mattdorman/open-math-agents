import TwoCrossingPattern
import FlankFourSurvival
import MarkedColumnSurvival

/-! # Remaining two-crossing patterns for the nineteen stationary labels

The protected-flank and single-active-observer theorems give two
independent restrictions on a losing wall. With at most two crossings
the exact pair must use different old endpoints and the first swapped
flank. The second swapped flank cannot occur.
-/
namespace E107TwoCrossingPattern
open Finset E107OneCrossing E107OneOldColumn E107ZeroCrossing
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open scoped Classical

def CommonSeven {m} (f : Label ↪ Fin m) (x y : Fin m → ℝ) (v : ℝ) : Prop :=
  ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
    InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S

variable {m : ℕ} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
variable (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
variable (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
variable (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
variable (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f))
include order ab bc rise positive single seed lo

private theorem blockers (absent : ¬CommonSeven f x y v) :
    (∃ z, Extra z ∧ Crosses (place x y ∘ f) 4 z) ∧ ¬OneColumn (place x y ∘ f) := by
  classical
  constructor
  · by_contra! no
    apply absent
    apply E107FlankFour.survives f order ab bc rise positive single seed lo
    intro z ez
    by_contra hit
    exact no z ez hit
  · exact fun col=>absent (E107MarkedColumnGeometry.supported_column_survives f order ab bc rise positive single seed lo col)

/-- Every avoiding wall has a crossing at the first swapped flank and
another crossing ending at a different old point. -/
theorem necessary_pair (absent : ¬CommonSeven f x y v) :
    ∃ z w r, Extra z ∧ Extra w ∧ Wing r ∧ z≠w ∧
      Crosses (place x y ∘ f) 4 z ∧ Crosses (place x y ∘ f) r w := by
  obtain ⟨hit,many⟩ := blockers f order ab bc rise positive single seed lo absent
  exact distinct_old_ends hit many

/-- If two crossings are available, only the indicated two-element
sets remain to be excluded. -/
theorem at_most_two_cases (two : (crossings (place x y ∘ f)).card≤2) :
    CommonSeven f x y v ∨ ∃ z w r, Extra z ∧ Extra w ∧ Wing r ∧ z≠w ∧ r≠5 ∧
      crossings (place x y ∘ f) = {(4,z),(r,w)} := by
  classical
  by_cases yes : CommonSeven f x y v
  · exact Or.inl yes
  obtain ⟨hit,many⟩:=blockers f order ab bc rise positive single seed lo yes
  exact Or.inr (exact_pair (E107ZeroCrossingSeed.above_of_seed seed) lo (flank_orders_of_seed seed) hit many two)

/-- A crossing at the second swapped flank settles every wall with at
most two crossing pairs. -/
theorem second_twin_survives (two : (crossings (place x y ∘ f)).card≤2)
    (hit : ∃ z, Extra z ∧ Crosses (place x y ∘ f) 5 z) : CommonSeven f x y v := by
  rcases at_most_two_cases f order ab bc rise positive single seed lo two with yes|bad
  · exact yes
  obtain ⟨z,w,r,_,_,_,_,r5,eq⟩:=bad
  obtain ⟨i,ei,meets⟩:=hit
  have mem : ((5:Label),i)∈crossings (place x y ∘ f) := mem_crossings.mpr ⟨by decide,ei,meets⟩
  rw [eq,mem_insert,mem_singleton] at mem
  rcases mem with first|second
  · exact ((by decide : (5:Label)≠4) (congrArg Prod.fst first)).elim
  · exact (r5 (congrArg Prod.fst second).symm).elim

#print axioms necessary_pair
#print axioms at_most_two_cases
#print axioms second_twin_survives
end E107TwoCrossingPattern
