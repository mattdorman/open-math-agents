import StationaryOneCrossingSupport
import StationaryOneCrossingOrdinary
import StationarySingleCrossingLayout
import StationaryWallWitness

/-! # A stationary heptagon from 32 points with at most one chord crossing

The nineteen prescribed points consist of two anchors and seventeen flanks.
The thirteen opposite points are arbitrary and unordered. If at most one
flank-to-opposite open segment crosses the open anchor chord, seven of the
32 points are convex, with at least one from the opposite side. They remain
convex when a separate point moves across a wall.
-/
namespace E107StationaryOneCross
open E107MutationSaturation (Point)
open E107SupportedConvexSeven (Witness)
open E107ZeroCrossing (Label Ordinary Below Above FixedRows Ordered)
open E107SingleCrossingInsertion (UniqueCrossing)
open E107OneCrossing (AtMostOne)
open E107ZeroCrossingSeed (MatchesSeed)
open E107StationaryLabels (FixedLabel General Matches Opposite OneCrossing HasSeven Old)
open E107RegisteredInsertion (coordinates)
open Finset EuclideanGeometry

theorem ordered (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p) (hi : Above p)
    (lo : Below p) (ranked : Ordered p) (one : UniqueCrossing p) : Witness 19 p := by
  apply E107SingleCrossingGlue.force_any_checked (vars := ordinary.variables)
    E107StationarySingleCrossingLayout.all_rows_match E107StationarySingleCrossingLayout.crossing_grid
    E107StationarySingleCrossingLayout.prefix_bounded E107StationarySingleCrossingCertificate.certificate
    p gp hi lo one
  intro absent
  have left := E107SupportedConvexSeven.ordinary_prefix ordinary.sources 19 ordinary_avoids p
    (fun r hr => given r (List.mem_append_left _ hr)) gp lo ranked absent
  have right := affine_satisfied p (fun r hr => given r (List.mem_append_right _ hr)) gp lo ranked
  exact E107AffineCircuit.prefix_of_blocks left right

theorem unordered (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p)
    (one : AtMostOne p) : Witness 19 p :=
  E107StationaryLabels.unsort ordered (fixed_from_nineteen seed) gp (E107ZeroCrossingSeed.above_of_seed seed) lo one

/-- The moving vertex is absent even from the hypotheses. -/
theorem real_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (one : OneCrossing p) : HasSeven p :=
  E107StationaryLabels.restrict_to_stationary unordered p seed gp lo one


/-- Avoiding a convex seven through the opposite side requires two distinct
flank-to-old segments meeting the open anchor chord. They may share an endpoint. -/
theorem two_crossings_required (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (absent : ¬HasSeven p) :
    ∃ r z s w, E107StationaryLabels.Flank r ∧ Old z ∧ E107StationaryLabels.Flank s ∧ Old w ∧
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) ∧
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p s) (p w)) ∧ (r≠s ∨ z≠w) := by
  by_contra missing
  apply absent (real_stationary_seven p seed gp lo ?_)
  intro r z s w hr hz hit hs hw hit'
  by_contra different
  exact missing ⟨r,z,s,w,hr,hz,hs,hw,hit,hit',by tauto⟩

theorem registered_stationary_seven (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p)) (one : OneCrossing p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H :=
  E107StationaryLabels.registered_seven real_stationary_seven p seed gp lo one

open E107WallInterpolation (place)
open E107RealWallGeometry (InConvexPosition)
open E107RationalWall (height)

/-- The same label set is convex before and after moving any external point.
The seven are chosen once for every height of the external point. -/
theorem wall_stationary_seven {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m) (away : ∀i, f i≠b)
    (x y : Fin m → ℝ) (seed : Matches (place x y ∘ f)) (gp : General (place x y ∘ f))
    (lo : Opposite (place x y ∘ f)) (one : OneCrossing (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, b∉S ∧ (∃i, Old i ∧ f i∈S) ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀ v : ℝ, InConvexPosition x (height b true (x,y,v)) S :=
  E107StationaryLabels.at_every_height f b away x y (real_stationary_seven _ seed gp lo one)

#print axioms real_stationary_seven
#print axioms two_crossings_required
#print axioms registered_stationary_seven
#print axioms wall_stationary_seven
end E107StationaryOneCross
