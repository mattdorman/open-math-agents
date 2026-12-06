import FlankFourPost
import FlankFourStationary

/-! # A shared heptagon when flank 4 is clear of the anchor chord -/
namespace E107FlankFour
open Finset E107OneCrossing E107ZeroCrossing
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107FlankAgreement (Clear)

theorem survives {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f))
    (clear : Clear 4 (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  survives_under wall_rows post stationary_condition f order ab bc rise positive single seed lo clear
#print axioms survives
end E107FlankFour
