import ZeroCrossingSources
import ZeroCrossingStationary
import ZeroCrossingExample

/-! # Thirteen free old points force a surviving heptagon in a hard 17-flank seed

The nineteen stationary inputs are the two anchors and the seventeen
flanks. The thirteen opposite-side points have arbitrary positions in
general position, subject to disjointness of each flank-to-old segment
from the open anchor chord. A single set of seven labels is convex on
both sides of the wall and contains at least one of the old points.
-/
namespace E107ZeroCrossingSeed
open Finset EuclideanGeometry E107WallInterpolation E107RationalWall E107RealWallEdge E107RealWallGeometry
open E107ZeroCrossing (Label Wing Extra Above Below NoCross FixedRows Ordinary)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords rules)
open E107MutationSaturation (Point orient)
open E107RegisteredInsertion (coordinates)
open scoped Classical

theorem ordered_post : E107ZeroCrossing.OrderedPost rules := E107ZeroCrossingSources.post

/-- The order type of the two anchors and the seventeen flanks. -/
def MatchesSeed (p : Label → Point) : Prop :=
  ∀ i j k : Label, i.val<19 → j.val<19 → k.val<19 → referenceTurn coords i j k≠0 →
    0 < (referenceTurn coords i j k : ℝ) * orient (p i) (p j) (p k)

private theorem high_flanks : ∀ r : Label, Wing r → 0<referenceTurn coords (0:Label) 1 r := by decide +kernel

theorem above_of_seed {p : Label → Point} (matching : MatchesSeed p) : Above p := by
  intro r flank
  have high := high_flanks r flank
  have realHigh : (0:ℝ)<referenceTurn coords (0:Label) 1 r := by exact_mod_cast high
  exact (mul_pos_iff_of_pos_left realHigh).mp (matching 0 1 r (by decide) (by decide) flank.2 high.ne')

/-- Disjoint open segments can be tested in the original registered
Euclidean plane or after taking the two scalar coordinates. -/
theorem euclidean_crossings (p : Label → ℝ²) : NoCross (coordinates ∘ p) ↔
    ∀ r z, Wing r → Extra z → Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) := by
  have mapped (u v : ℝ²) : coordinates '' openSegment ℝ u v = openSegment ℝ (coordinates u) (coordinates v) :=
    image_openSegment ℝ coordinates.toLinearMap.toAffineMap u v
  have iffAt (r z : Label) : Disjoint (openSegment ℝ (coordinates (p 0)) (coordinates (p 1)))
        (openSegment ℝ (coordinates (p r)) (coordinates (p z))) ↔
      Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) := by
    rw [←mapped,←mapped]
    exact Set.disjoint_image_iff coordinates.injective
  exact ⟨fun h r z wr ez => (iffAt r z).mp (h r z wr ez),
    fun h r z wr ez => (iffAt r z).mpr (h r z wr ez)⟩

/-- Direct registered Euclidean conclusion from post-wall signs, ordinary
position, and the zero-crossing hypothesis. -/
theorem registered_no_crossing (p : Label → ℝ²) (given : FixedRows rules (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (hi : Above (coordinates ∘ p))
    (lo : Below (coordinates ∘ p)) (empty : ∀ r z, Wing r → Extra z →
      Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z))) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H :=
  E107ZeroCrossing.registered_post ordered_post p given gp hi lo ((euclidean_crossings p).mpr empty)

/-- Only stationary comparisons of the nineteen seed labels constrain
the realization. The moving point may cross anywhere inside the chord. -/
theorem zero_crossing_survives {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 19) (bc : f 19 < f 0) (rise : y (f 19)<v)
    (positive : 0 < turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (stationary : MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f)) (empty : NoCross (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  E107ZeroCrossing.survives checked ordered_post f order ab bc rise positive single
    (E107ManyWedgeWall.matches_stationary_of_type checked _ stationary) (above_of_seed stationary) lo empty

open E107ZeroCrossingExample (embed x y v) in
theorem realized_survival :
    ∃ S ⊆ univ.map embed, (∃ i : Label, Extra i ∧ embed i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (embed 19) true (x,y,v)) S := by
  obtain ⟨order,ab,bc,rise,positive,single,_,lo,empty⟩ := E107ZeroCrossingExample.example_wall
  exact zero_crossing_survives embed order ab bc rise positive single E107ZeroCrossingExample.example_order lo empty

#print axioms ordered_post
#print axioms above_of_seed
#print axioms euclidean_crossings
#print axioms registered_no_crossing
#print axioms zero_crossing_survives
#print axioms realized_survival
end E107ZeroCrossingSeed
