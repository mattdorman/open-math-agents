import StationaryCrossingCount
import StationaryWallWitness

/-! # Crossing-count bounds on the 32 stationary points -/
namespace E107StationaryLabels
open Finset EuclideanGeometry
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107SupportedConvexSeven (Witness)
open E107ZeroCrossingSeed (MatchesSeed)
open E107OneCrossing (crossings)
open E107RegisteredInsertion (coordinates)

/-- An ordered certificate depending on a crossing bound applies to any order of the old vertices. -/
theorem unsort_count {limit : ℕ}
    (force : ∀ q : Label → Point, MatchesSeed q → Ordinary q → Above q → Below q → Ordered q →
      (crossings q).card ≤ limit → Witness 19 q)
    (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p)
    (few : (crossings p).card ≤ limit) : Witness 19 p := by
  obtain ⟨π,fixes,ranked⟩ := E107OneCrossing.sort_old gp lo
  have seed' : MatchesSeed (p ∘ π) := by
    intro i j k hi hj hk nz
    simpa only [Function.comp_apply,fixes i (by omega),fixes j (by omega),fixes k (by omega)] using
      seed i j k hi hj hk nz
  have gp' : Ordinary (p ∘ π) := fun i j k ij ik jk =>
    gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk)
  have lo' : Below (p ∘ π) := by
    intro i old
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide)] using
      lo (π i) ((E107OneCrossing.old_iff fixes i).mpr old)
  obtain ⟨g,omitted,⟨j,hj⟩,ind⟩ := force _ seed' gp' (E107ZeroCrossingSeed.above_of_seed seed')
    lo' ranked ((sorted_count p fixes).trans_le few)
  refine ⟨π ∘ g,?_,⟨j,(E107OneCrossing.old_iff fixes _).mpr hj⟩,ind⟩
  intro i eq
  exact omitted i (π.injective (eq.trans (fixes 19 (by decide)).symm))

/-- Only the stationary points are assumed to exist. Inserting a spare point leaves the incidence count unchanged. -/
theorem restrict_count {limit : ℕ}
    (force : ∀ q : Label → Point, MatchesSeed q → Ordinary q → Below q → (crossings q).card ≤ limit → Witness 19 q)
    (p : FixedLabel → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (few : (crossingPairs p).card ≤ limit) : HasSeven p := by
  obtain ⟨q,ord,same⟩ := extend p gp
  obtain ⟨g,omitted,⟨j,old⟩,ind⟩ := force q (lift_seed same seed) ord (lift_below same lo) ((lift_count same).trans_le few)
  have points : p ∘ (down ∘ g) = q ∘ g := funext (fun i => (on_stationary same _ (omitted i)).symm)
  exact ⟨down ∘ g,⟨j,down_old _ old⟩,points ▸ ind⟩

theorem registered_count_seven {limit : ℕ}
    (force : ∀ p : FixedLabel → Point, Matches p → General p → Opposite p → (crossingPairs p).card ≤ limit → HasSeven p)
    (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p)) (gp : General (coordinates ∘ p))
    (lo : Opposite (coordinates ∘ p)) (few : (crossingPairs p).card ≤ limit) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H := by
  obtain ⟨g,old,ind⟩ := force _ seed gp lo (by rwa [registered_pairs])
  exact E107JointInsertion.registered_witness (base:=19) old ind

#print axioms unsort_count
#print axioms restrict_count
#print axioms registered_count_seven
end E107StationaryLabels
