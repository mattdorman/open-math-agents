import GroupedObserverResult
import GroupedObserverStationary
import GroupedObserverWall

/-! # A surviving heptagon with crossings concentrated at old endpoints

The prescribed seed forces a heptagon when the crossings use at most
the certified number of old endpoints. The bound is independent of
their input labels and of the number of flanks seen from one old point. -/
namespace E107GroupedObserverSurvival
open Finset EuclideanGeometry E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107ZeroCrossing (Label Extra Ordinary Above Below FixedRows)
open E107RegisteredInsertion (coordinates)
open E107GroupedObserverWall (endpoints SortedPost)
open E107ObserverSources (limit demandRules)

theorem certified_post : SortedPost limit demandRules :=
  fun p given gp hi lo ranked few => E107ObserverSources.ordered_post p given gp hi lo ranked few

/-- In the registered Euclidean plane a seven-subset includes an opposite point. -/
theorem registered_post (p : Label → ℝ²) (given : FixedRows demandRules (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p))
    (few : (endpoints p).card ≤ limit) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H :=
  E107GroupedObserverWall.registered_post certified_post p given gp hi lo few

/-- Matching the fixed nineteen points suffices before the legal move.
The same seven labels, including an old point, are convex at both ends. -/
theorem common_seven {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 19) (bc : f 19 < f 0) (rise : y (f 19)<v)
    (positive : 0 < turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f))
    (few : (endpoints (place x y ∘ f)).card ≤ limit) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  E107GroupedObserverWall.common_seven E107ObserverSources.checked certified_post f
    order ab bc rise positive single seed lo few

#print axioms certified_post
#print axioms registered_post
#print axioms common_seven
end E107GroupedObserverSurvival
