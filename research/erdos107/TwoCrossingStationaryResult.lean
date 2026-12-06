import StationaryCountWall
import TwoCrossingKernelResult

/-! # A stationary heptagon under any two crossed segments

The thirteen opposite points are arbitrary. Among the 221 open segments
joining them to the seventeen fixed flanks, any two may cross the open
anchor chord. The resulting heptagon omits the moving point entirely.
-/
namespace E107StationaryTwoCross
open Finset EuclideanGeometry
open E107MutationSaturation (Point)
open E107SupportedConvexSeven (Witness)
open E107ZeroCrossing (Label Ordinary Below)
open E107ZeroCrossingSeed (MatchesSeed)
open E107OneCrossing (crossings)
open E107StationaryLabels (FixedLabel Matches General Opposite HasSeven crossingPairs Old)
open E107RegisteredInsertion (coordinates)

theorem unordered (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p)
    (two : (crossings p).card ≤ 2) : Witness 19 p :=
  E107StationaryLabels.unsort_count E107TwoCrossSources.ordered_stationary p seed gp lo two

theorem real_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (two : (crossingPairs p).card ≤ 2) : HasSeven p :=
  E107StationaryLabels.restrict_count unordered p seed gp lo two

theorem three_crossings_required (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (absent : ¬HasSeven p) : 3 ≤ (crossingPairs p).card :=
  Nat.lt_of_not_ge (fun two => absent (real_stationary_seven p seed gp lo two))

theorem registered_stationary_seven (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p)) (two : (crossingPairs p).card ≤ 2) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H :=
  E107StationaryLabels.registered_count_seven real_stationary_seven p seed gp lo two

open E107WallInterpolation (place)
open E107RealWallGeometry (InConvexPosition)
open E107RationalWall (height)
open E107RealWallEdge (Single)

/-- The seven are chosen once for all heights of any external moving label. -/
theorem wall_stationary_seven {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m) (away : ∀i, f i≠b)
    (x y : Fin m → ℝ) (seed : Matches (place x y ∘ f)) (gp : General (place x y ∘ f))
    (lo : Opposite (place x y ∘ f)) (two : (crossingPairs (place x y ∘ f)).card ≤ 2) :
    ∃ S ⊆ univ.map f, b∉S ∧ (∃i, Old i ∧ f i∈S) ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀ v : ℝ, InConvexPosition x (height b true (x,y,v)) S :=
  E107StationaryLabels.at_every_height f b away x y (real_stationary_seven _ seed gp lo two)

/-- This discharges the two-crossing alternative in the original 33-label wall formulation. -/
theorem common_seven {m : ℕ} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0}) (seed : MatchesSeed (place x y ∘ f))
    (lo : Below (place x y ∘ f)) (two : (crossings (place x y ∘ f)).card ≤ 2) :
    E107TwoCrossingPattern.CommonSeven f x y v :=
  E107StationaryLabels.common_count real_stationary_seven f v seed (E107StationaryLabels.ordinary_at_wall f single) lo two

#print axioms real_stationary_seven
#print axioms three_crossings_required
#print axioms registered_stationary_seven
#print axioms wall_stationary_seven
#print axioms common_seven
end E107StationaryTwoCross
