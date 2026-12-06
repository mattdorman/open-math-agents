import SingleCrossingResult
import OneCrossingStationary
import OneCrossingWall
import OneCrossingExample

/-! # One arbitrary crossing still forces a surviving heptagon

The seventeen stationary flanks and two anchors have the reference
order type. The thirteen freely placed old points may produce one
crossing at any of the 221 flank-to-old segments. The same seven
labels are convex at the original and displaced drawings.
-/
namespace E107OneCrossingResult
open Finset EuclideanGeometry E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107RegisteredInsertion (coordinates)
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107OneCrossSources (demandRules)

theorem sorted_post : SortedPost demandRules := fun p given gp hi lo sorted one =>
  E107SingleCrossingResult.ordered_post p given gp hi lo sorted (at_most_one_iff.mp one)

/-- A registered Euclidean heptagon uses an old vertex even if one
actual open segment meets the anchor chord. No old rank is specified. -/
theorem registered_single_crossing (p : Label → ℝ²)
    (seed : E107OneCrossingSeed.MatchesPost (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (lo : Below (coordinates ∘ p)) (one : AtMostOne p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H :=
  registered_sorted sorted_post p (E107OneCrossingSeed.rows_of_post_type seed) gp
    (E107OneCrossingSeed.above_of_post_type seed) lo one

/-- The moving point may rise across any interior part of the anchor
chord. Its position does not enter the nineteen fixed-label comparisons. -/
theorem single_crossing_survives {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f))
    (lo : Below (place x y ∘ f)) (one : AtMostOne (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  survives_under E107OneCrossingSeed.checked
    (fun p given gp hi low _ count => unordered_of_sorted sorted_post p given gp hi low count)
    count_stays f order ab bc rise positive single seed lo one

open E107OneCrossingExample (embed x y v) in
/-- The exact positive example realizes the one-crossing conclusion. -/
theorem realized_single_crossing : crossings (place x y ∘ embed)={(2,20)} ∧
    ∃ S ⊆ univ.map embed, (∃ i : Label, Extra i ∧ embed i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (embed 19) true (x,y,v)) S := by
  have pair := E107OneCrossingExample.unique_pair
  have count : AtMostOne (place x y ∘ embed) := by unfold AtMostOne; rw [pair,card_singleton]
  obtain ⟨order,ab,bc,rise,positive,single,below⟩ := E107OneCrossingExample.real_wall
  exact ⟨pair,single_crossing_survives embed order ab bc rise positive single E107OneCrossingExample.matches_seed
    below count⟩

#print axioms sorted_post
#print axioms registered_single_crossing
#print axioms single_crossing_survives
#print axioms realized_single_crossing
end E107OneCrossingResult
