import StationaryAngularCount
import ThreeCrossingKernelResult

/-! # Three crossings outside the eleven angular exceptions

For this nineteen-point seed, the thirteen opposite points may cross at any
of the eleven exceptional pairs and at up to three further pairs. Seven of
the stationary points are then convex, including an opposite-side point.
-/
namespace E107StationaryThreeCross
open Finset EuclideanGeometry
open E107MutationSaturation (Point)
open E107StationaryLabels (FixedLabel Matches General Opposite HasSeven crossingPairs Old)
open E107StationaryCrossingExceptions (SortedOld stationaryExceptions RankedAllowanceAt RankedExactly)
open E107RegisteredInsertion (coordinates)

theorem sorted_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (ranked : SortedOld p)
    (few : (crossingPairs p \ stationaryExceptions).card ≤ 3) : HasSeven p :=
  E107StationaryCrossingExceptions.sorted_of_bound E107ThreeCrossSources.ordered_stationary p seed gp lo ranked few

/-- The same conclusion for arbitrary initial labels, using the angular ranks at anchor zero. -/
theorem real_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (few : RankedAllowanceAt 3 p) : HasSeven p :=
  E107StationaryCrossingExceptions.ranked_of_bound sorted_stationary_seven p seed gp lo few

theorem ranked_exact_three (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (three : RankedExactly 3 p) : HasSeven p :=
  real_stationary_seven p seed gp lo (E107StationaryCrossingExceptions.allowance_of_exact three le_rfl)

private theorem point_set {p : FixedLabel → Point} (h : HasSeven p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point) ∧
      ∃ i, Old i ∧ p i∈H := by
  classical
  obtain ⟨g,⟨j,old⟩,ind⟩ := h
  let H := univ.image (p ∘ g)
  have eq : (H : Set Point)=Set.range (p ∘ g) := by simp [H,Function.comp_def]
  refine ⟨H,?_,by simp [H,card_image_of_injective _ ind.injective],eq ▸ ind.range,
    g j,old,mem_image_of_mem (p ∘ g) (mem_univ _)⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact mem_image_of_mem p (mem_univ _)

/-- Direct planar conclusion at exactly three nonexceptional crossing pairs. -/
theorem planar_exact_three (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (ranked : SortedOld p)
    (three : (crossingPairs p \ stationaryExceptions).card = 3) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point) ∧
      ∃ i, Old i ∧ p i∈H :=
  point_set (sorted_stationary_seven p seed gp lo ranked three.le)

/-- Every angular sorting of an avoiding drawing leaves at least four crossed
pairs after deletion of the eleven ranks. -/
theorem four_outside_required (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (absent : ¬HasSeven p) (π : Equiv.Perm FixedLabel)
    (fixes : ∀ i : FixedLabel, i.val<19 → π i=i) (sorted : SortedOld (p ∘ π)) :
    4 ≤ (crossingPairs (p ∘ π) \ stationaryExceptions).card :=
  Nat.lt_of_not_ge (fun few => absent (real_stationary_seven p seed gp lo ⟨π,fixes,sorted,few⟩))

theorem registered_seven (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (few : RankedAllowanceAt 3 (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H :=
  E107StationaryCrossingExceptions.registered_of_bound real_stationary_seven p seed gp lo few

theorem registered_exact_three (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (three : RankedExactly 3 (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H :=
  registered_seven p seed gp lo (E107StationaryCrossingExceptions.allowance_of_exact three le_rfl)

/-- Bounding all physical crossings requires no prior angular numbering. -/
theorem total_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (few : (crossingPairs p).card ≤ 3) : HasSeven p := by
  refine E107StationaryLabels.restrict_count (E107StationaryLabels.unsort_count ?_) p seed gp lo few
  intro q ref reg hi low ranked count
  exact E107ThreeCrossSources.ordered_stationary q ref reg hi low ranked
    ((card_le_card sdiff_subset).trans count)

theorem planar_three_total (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (three : (crossingPairs p).card=3) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point) ∧
      ∃ i, Old i ∧ p i∈H :=
  point_set (total_stationary_seven p seed gp lo three.le)

open E107WallInterpolation (place)
open E107RealWallGeometry (InConvexPosition)
open E107RationalWall (height)

/-- A single stationary heptagon works for every real height of an external mover. -/
theorem wall_stationary_seven {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m) (away : ∀i, f i≠b)
    (x y : Fin m → ℝ) (seed : Matches (place x y ∘ f)) (gp : General (place x y ∘ f))
    (lo : Opposite (place x y ∘ f)) (few : RankedAllowanceAt 3 (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, b∉S ∧ (∃ i, Old i ∧ f i∈S) ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀ v : ℝ, InConvexPosition x (height b true (x,y,v)) S :=
  E107StationaryLabels.at_every_height f b away x y (real_stationary_seven _ seed gp lo few)

#print axioms planar_exact_three
#print axioms real_stationary_seven
#print axioms ranked_exact_three
#print axioms four_outside_required
#print axioms registered_seven
#print axioms registered_exact_three
#print axioms planar_three_total
#print axioms wall_stationary_seven
end E107StationaryThreeCross
