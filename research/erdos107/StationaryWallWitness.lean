import StationaryWitnessTransport
import WallSideInterpolation

/-! # The same stationary seven at both endpoints of a wall -/
namespace E107StationaryLabels
open Finset
open E107MutationSaturation (Point)
open E107RationalWall (height)
open E107WallInterpolation (place)
open E107RealWallGeometry (vertices InConvexPosition)

theorem at_every_height {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m) (omits : ∀ i, f i ≠ b)
    (x y : Fin m → ℝ) (witness : HasSeven (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, b∉S ∧ (∃ i, Old i ∧ f i∈S) ∧ S.card = 7 ∧
      InConvexPosition x y S ∧ ∀ v : ℝ, InConvexPosition x (height b true (x,y,v)) S := by
  classical
  obtain ⟨g,⟨j,old⟩,polygon⟩ := witness
  let S := univ.image (f ∘ g)
  have inject : Function.Injective (f ∘ g) := fun i k h => polygon.injective (congrArg (place x y) h)
  refine ⟨S,?_,?_,⟨g j,old,mem_image_of_mem (f ∘ g) (mem_univ j)⟩,?_,?_⟩
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_map.mpr ⟨g j,mem_univ _,rfl⟩
  · intro mem
    obtain ⟨k,_,eq⟩ := mem_image.mp mem
    exact omits (g k) eq
  · simp [S,card_image_of_injective _ inject]
  · have draw (h : Fin m → ℝ) (same : ∀i, place x h (f i)=place x y (f i)) :
        InConvexPosition x h S := by
      have eq : (vertices x h S : Set Point)=Set.range ((place x y ∘ f) ∘ g) := by
        change (S.image (place x h) : Set Point) = _
        simp [S,image_image,Function.comp_def,same]
      unfold InConvexPosition
      rw [eq]
      exact polygon.range
    exact ⟨draw y (fun _ => rfl),fun v => draw _ (fun i => E107WallInterpolation.fixed x y v (omits i))⟩

#print axioms at_every_height
end E107StationaryLabels
