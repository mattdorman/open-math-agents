import DeletedRankedKernel
import DeletedFlankMask
import DeletedFlankExample

/-! # A convex seven on 31 actual points after deleting one flank

Fix the order type on the two anchors and sixteen retained flanks. Put
thirteen points across the anchor line. At most two crossed pairs
outside the eleven specified angular ranks force a convex seven
containing an opposite point. The seventeenth flank and the moving
point may subsequently be placed anywhere.
-/
namespace E107DeletedRanked
open Finset EuclideanGeometry E107DeletedFlank
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label)
open E107RegisteredInsertion (coordinates)

/-- All hypotheses and the conclusion refer only to the 31 actual points. -/
theorem real_stationary_seven (p : I → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (few : RankedAt 2 p) : HasSeven p := ranked_of_bound ordered_post p seed gp lo few

theorem sorted_stationary_seven (p : I → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (sort : Sorted p) (few : (crossingPairs p \ exceptions).card≤2) : HasSeven p :=
  sorted_of_bound ordered_post p seed gp lo sort few

/-- A bound on the total crossing count can be used before sorting. -/
theorem two_total (p : I → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (few : (crossingPairs p).card≤2) : HasSeven p := total_of_bound ordered_post p seed gp lo few

theorem zero_crossings (p : I → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (clean : ∀r z, Flank r → Old z → Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z))) :
    HasSeven p := by
  have empty : crossingPairs p=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨r,z⟩ mem
    obtain ⟨fl,old,hit⟩ := member.mp mem
    exact hit (clean r z fl old)
  apply two_total p seed gp lo
  rw [empty,card_empty]
  decide

theorem registered_stationary_seven (p : I → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p)) (few : EuclideanRanked 2 p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H :=
  registered_of_bound ordered_post p seed gp lo few

/-- Avoiding the conclusion forces at least three nonexceptional
incidences under every angular numbering of the thirteen opposite points. -/
theorem three_required (p : I → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (absent : ¬HasSeven p) (π : Equiv.Perm I) (fixes : Fixes π) (sort : Sorted (p ∘ π)) :
    3≤(crossingPairs (p ∘ π) \ exceptions).card :=
  Nat.lt_of_not_ge (fun low => absent (real_stationary_seven p seed gp lo ⟨π,fixes,sort,low⟩))

/-- There are no hypotheses on coordinate 8 in the 32-label version. -/
theorem arbitrary_deleted_flank (p : E107StationaryLabels.FixedLabel → Point) (seed : Matches (p ∘ keep))
    (gp : General (p ∘ keep)) (lo : Opposite (p ∘ keep)) (few : RankedAt 2 (p ∘ keep)) :
    ∃ g : Fin 7 → E107StationaryLabels.FixedLabel, (∀ i, g i≠8) ∧
      (∃j, E107StationaryLabels.Old (g j)) ∧ ConvexIndependent ℝ (p ∘ g) :=
  add_flank p (real_stationary_seven _ seed gp lo few)

/-- In 33-label notation the same seven omit positions 8 and 19 and
remain convex as both outside points vary simultaneously. -/
theorem independent_outside_points (p : Label → Point) (seed : Matches (p ∘ full))
    (gp : General (p ∘ full)) (lo : Opposite (p ∘ full)) (few : RankedAt 2 (p ∘ full)) :
    ∃ g : Fin 7 → Label, (∀ i, Kept (g i)) ∧ (∃j, E107ZeroCrossing.Extra (g j)) ∧
      ∀ q : Label → Point, (∀ i, Kept i → q i=p i) → ConvexIndependent ℝ (q ∘ g) :=
  add_two p (real_stationary_seven _ seed gp lo few)

/-- In the historical source numbering, all thirteen incidences at flank
8 and the eleven specified angular-rank incidences may be erased. -/
theorem twenty_four_uncharged (p : Label → Point) (seed : Matches (p ∘ full))
    (gp : General (p ∘ full)) (lo : Opposite (p ∘ full)) (sort : Sorted (p ∘ full))
    (few : (E107OneCrossing.crossings p \ skippedPairs).card≤2) :
    ∃ g : Fin 7 → Label, (∀ i, Kept (g i)) ∧ (∃j, E107ZeroCrossing.Extra (g j)) ∧
      ∀ q : Label → Point, (∀ i, Kept i → q i=p i) → ConvexIndependent ℝ (q ∘ g) :=
  add_two p (sorted_stationary_seven _ seed gp lo sort ((charged_count_on_restriction p).trans_le few))

open E107DeletedExample (point) in
theorem realized_at_two : (crossingPairs point).card=10 ∧
    (crossingPairs point \ exceptions).card=2 ∧ HasSeven point := by
  obtain ⟨size,_,paid⟩ := E107DeletedExample.ten_with_two_charged
  obtain ⟨seed,gp,lo,sort⟩ := E107DeletedExample.configuration
  exact ⟨size,paid,sorted_stationary_seven _ seed gp lo sort paid.le⟩

#print axioms real_stationary_seven
#print axioms two_total
#print axioms zero_crossings
#print axioms registered_stationary_seven
#print axioms three_required
#print axioms arbitrary_deleted_flank
#print axioms independent_outside_points
#print axioms twenty_four_uncharged
#print axioms realized_at_two
end E107DeletedRanked
