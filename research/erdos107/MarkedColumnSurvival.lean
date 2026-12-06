import SingleObserverResult
import MarkedColumnStationary
import OneColumnSorted
import OneOldColumnExample

/-! # A surviving heptagon when only one old point sees chord crossings

The twelve other old points have zero crossing incidences. The marked
point may occupy any angular rank; all seventeen of its segments may
cross. The integral example realizes that upper crossing count.
-/
namespace E107MarkedColumnGeometry
open Finset EuclideanGeometry E107OneOldColumn E107OneCrossing E107ZeroCrossing
open E107RegisteredInsertion (coordinates)
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107MarkedColumnSources (demandRules)

theorem column_post : SortedColumnPost demandRules := fun p given gp hi lo sorted only =>
  E107SingleObserverResult.ordered_post p given gp hi lo sorted (one_column_iff.mp only)

theorem registered_one_column (p : Label → ℝ²) (given : FixedRows demandRules (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p)) (only : OneColumn p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H :=
  registered_sorted_column column_post p given gp hi lo only

theorem supported_column_survives {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f))
    (lo : Below (place x y ∘ f)) (only : OneColumn (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  sorted_column_survives checked column_post f order ab bc rise positive single seed lo only

open E107OneOldColumnExample (embed x y v) in
theorem realized_full_column : (crossings (place x y ∘ embed)).card=17 ∧
    ∃ S ⊆ univ.map embed, (∃ i : Label, Extra i ∧ embed i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (embed 19) true (x,y,v)) S := by
  obtain ⟨count,only⟩ := E107OneOldColumnExample.one_full_column
  obtain ⟨order,ab,bc,rise,positive,single,lo⟩ := E107OneOldColumnExample.real_wall
  exact ⟨count,supported_column_survives embed order ab bc rise positive single E107OneOldColumnExample.matches_seed lo only⟩

#print axioms column_post
#print axioms registered_one_column
#print axioms supported_column_survives
#print axioms realized_full_column
end E107MarkedColumnGeometry
