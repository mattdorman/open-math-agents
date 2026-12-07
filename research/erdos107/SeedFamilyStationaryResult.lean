import SeedFamilyCube
import SeedFamilyKernelResult

/-! # Heptagons common to genuinely different stationary order types

Thirteen arbitrary opposite points are tested against the same eleven
angular exceptions. A single geometric source proves the result across
every seed agreeing outside the three allowed stationary triangles.
-/
namespace E107SeedFamily
open Finset EuclideanGeometry
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107OneCrossing (crossings)
open E107UnqueriedCrossingPairs (exceptionPairs)
open E107SupportedConvexSeven (Witness)
open E107StationaryLabels (FixedLabel HasSeven General Opposite Old)
open E107StationaryCrossingExceptions (SortedOld RankedAllowanceAt RankedExactly)
open E107RegisteredInsertion (coordinates)

theorem ordered_family (q : Label → Point) (agree : Agrees (q ∘ large)) (gp : Ordinary q)
    (high : Above q) (lo : Below q) (ranked : Ordered q)
    (few : (crossings q \ exceptionPairs).card ≤ 3) : Witness 19 q :=
  E107SeedFamilySources.ordered_fixed q (fixed_rows E107SeedFamilySources.checked_seed.facts.1
    E107SeedFamilySources.avoids_mover (fun _ hr _ hd => E107SeedFamilySources.unused hr hd) agree) gp high lo ranked few

theorem stationary_heptagon (p : FixedLabel → Point) (seed : Agrees (p ∘ small)) (gp : General p)
    (lo : Opposite p) (few : RankedAllowanceAt 3 p) : HasSeven p :=
  ranked_transfer (sorted_transfer ordered_family) p seed gp lo few

/-- Every realization of each of the eight distinct integer-corner order types inherits the bound. -/
theorem corner_heptagon (s : Corner) (p : FixedLabel → Point)
    (orderType : Realizes (integerCorner s) (p ∘ small)) (gp : General p) (lo : Opposite p)
    (few : RankedAllowanceAt 3 p) : HasSeven p :=
  stationary_heptagon p (agrees_of_realizes (corner_supported s) orderType) gp lo few

/-- One may place the seed anywhere in the closed parameter cube. -/
theorem cube_heptagon {u v w : ℝ} (hu : u∈Set.Icc 0 1) (hv : v∈Set.Icc 0 1) (hw : w∈Set.Icc 0 1)
    (p : FixedLabel → Point) (seed : p ∘ small = box u v w) (gp : General p) (lo : Opposite p)
    (few : RankedAllowanceAt 3 p) : HasSeven p :=
  stationary_heptagon p (seed ▸ cube_supported hu hv hw) gp lo few

theorem registered_heptagon (p : FixedLabel → ℝ²) (seed : Agrees ((coordinates ∘ p) ∘ small))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (few : RankedAllowanceAt 3 (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ i, Old i ∧ p i∈H := by
  obtain ⟨g,old,ind⟩ := stationary_heptagon _ seed gp lo few
  exact E107JointInsertion.registered_witness (base:=19) old ind

theorem registered_exact_three (p : FixedLabel → ℝ²) (seed : Agrees ((coordinates ∘ p) ∘ small))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (three : RankedExactly 3 (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ i, Old i ∧ p i∈H :=
  registered_heptagon p seed gp lo (E107StationaryCrossingExceptions.allowance_of_exact three le_rfl)

open E107WallInterpolation (place)
open E107RealWallGeometry (InConvexPosition)
open E107RationalWall (height)

/-- One stationary heptagon works for every height of an external moving label. -/
theorem survives {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m) (away : ∀ i, f i≠b) (x y : Fin m → ℝ)
    (seed : Agrees ((place x y ∘ f) ∘ small)) (gp : General (place x y ∘ f)) (lo : Opposite (place x y ∘ f))
    (few : RankedAllowanceAt 3 (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, b∉S ∧ (∃ i, Old i ∧ f i∈S) ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀ v : ℝ, InConvexPosition x (height b true (x,y,v)) S :=
  E107StationaryLabels.at_every_height f b away x y (stationary_heptagon _ seed gp lo few)

#print axioms stationary_heptagon
#print axioms corner_heptagon
#print axioms cube_heptagon
#print axioms registered_heptagon
#print axioms registered_exact_three
#print axioms survives
end E107SeedFamily
