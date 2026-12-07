import GroupedObserverSurvival
import FullObserverColumnWalls

/-! # A fourth active observer is necessary to lose every common heptagon

On the fixed nineteen-point seed, at most three distinct active opposite-side
points suffice for a common convex seven through one of the opposite points.
Each of the three may see all seventeen flanks through the chord. -/
namespace E107ThreeObserverSurvival
open Finset EuclideanGeometry E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107ZeroCrossing (Label Extra Ordinary Above Below FixedRows)
open E107RegisteredInsertion (coordinates)
open E107GroupedObserverWall (endpoints)
open E107ObserverSources (limit demandRules)

theorem certified_limit : limit=3 := rfl

theorem registered_post (p : Label → ℝ²) (given : FixedRows demandRules (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p))
    (few : (endpoints p).card ≤ 3) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H :=
  E107GroupedObserverSurvival.registered_post p given gp hi lo (certified_limit.symm ▸ few)

def CommonSeven {m} (f : Label ↪ Fin m) (x y : Fin m → ℝ) (v : ℝ) : Prop :=
  ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
    InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S

section Wall
variable {m : ℕ} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 19) (bc : f 19 < f 0) (rise : y (f 19)<v)
    (positive : 0 < turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f))
include order ab bc rise positive single seed lo

theorem common_seven (few : (endpoints (place x y ∘ f)).card ≤ 3) : CommonSeven f x y v :=
  E107GroupedObserverSurvival.common_seven f order ab bc rise positive single seed lo (certified_limit.symm ▸ few)

theorem four_required (absent : ¬CommonSeven f x y v) :
    4 ≤ (endpoints (place x y ∘ f)).card := by
  by_contra! few
  exact absent (common_seven f order ab bc rise positive single seed lo (by omega))
end Wall

open E107FullObserverColumns (cloud)
open E107FullObserverColumnWalls (embed x y v) in
/-- Three active observers account for all 51 possible crossings at this
actual legal wall. The universal theorem supplies a common seven. -/
theorem fifty_one_crossings :
    let p := place (x true) (y true) ∘ embed true
    (E107OneCrossing.crossings p).card=51 ∧ (endpoints p).card=3 ∧
      CommonSeven (embed true) (x true) (y true) (v true) := by
  let p := place (x true) (y true) ∘ embed true
  have same (i : E107StationaryLabels.FixedLabel) : p (E107StationaryLabels.full i)=cloud true i :=
    congrFun (E107FullObserverColumnWalls.prior_points true) _
  obtain ⟨pairs,old⟩ := E107FullObserverColumns.full_counts true
  have count : (endpoints p).card=3 := by
    calc
      (endpoints p).card = (((E107StationaryLabels.crossingPairs (cloud true)).image Prod.snd).map
          E107StationaryLabels.fullEmbedding).card := by
        rw [endpoints, ←E107StationaryLabels.lift_pairs same, Finset.map_eq_image, Finset.map_eq_image,
          Finset.image_image, Finset.image_image]
        rfl
      _ = 3 := (Finset.card_map _).trans old
  obtain ⟨order,ab,bc,rise,positive,single,seed,lo,_⟩ := E107FullObserverColumnWalls.real_wall true
  exact ⟨(E107StationaryLabels.lift_count same).trans pairs, count,
    common_seven _ order ab bc rise positive single seed lo count.le⟩

#print axioms certified_limit
#print axioms registered_post
#print axioms common_seven
#print axioms four_required
#print axioms fifty_one_crossings
end E107ThreeObserverSurvival
