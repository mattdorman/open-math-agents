import StationaryCountTransport
import TwoCrossingWall

/-! # A stationary crossing-count bound gives a common heptagon on the original wall -/
namespace E107StationaryLabels
open Finset
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label Ordinary Below)
open E107ZeroCrossingSeed (MatchesSeed)
open E107OneCrossing (crossings)
open E107WallInterpolation (place)
open E107TwoCrossingPattern (CommonSeven)
open E107RealWallEdge (Single)

/-- Restrict the real seventeen-flank wall to its thirty-two stationary positions. -/
theorem common_count {limit : ℕ}
    (force : ∀ p : FixedLabel → Point, Matches p → General p → Opposite p →
      (crossingPairs p).card ≤ limit → HasSeven p)
    {m : ℕ} (f : Label ↪ Fin m) {x y : Fin m → ℝ} (v : ℝ)
    (seed : MatchesSeed (place x y ∘ f)) (gp : General ((place x y ∘ f) ∘ full))
    (lo : Below (place x y ∘ f)) (few : (crossings (place x y ∘ f)).card ≤ limit) :
    CommonSeven f x y v := by
  let p := place x y ∘ f
  let h : FixedLabel ↪ Fin m := fullEmbedding.trans f
  have matching : Matches (p ∘ full) := by
    have bound : ∀i : FixedLabel, i.val<19 → (full i).val<19 := by decide +kernel
    intro i j k hi hj hk nz
    exact seed _ _ _ (bound i hi) (bound j hj) (bound k hk) nz
  have opposite : Opposite (p ∘ full) := fun i hi => lo _ ((full_old i).mpr hi)
  have count : (crossings p).card=(crossingPairs (p ∘ full)).card :=
    lift_count (p:=p ∘ full) (q:=p) (fun _ => rfl)
  have polygon := force (p ∘ full) matching gp opposite (count.symm.trans_le few)
  obtain ⟨S,sub,_,⟨i,old,mem⟩,seven,before,after⟩ := at_every_height h (f 19)
    (fun j => f.injective.ne (full_fixed j)) x y polygon
  refine ⟨S,sub.trans ?_,⟨full i,(full_old i).mpr old,mem⟩,seven,before,after v⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨full j,mem_univ _,rfl⟩

theorem ordinary_at_wall {m : ℕ} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0}) : General ((place x y ∘ f) ∘ full) := by
  intro i j k ij ik jk
  have emb := f.injective.comp fullEmbedding.injective
  have nz := (E107ManyWedgeWall.regular single _ _ _ (emb.ne ij) (emb.ne ik) (emb.ne jk)).1
  exact ((E107WallInterpolation.old_turn (f 19) x y v ..) ▸ nz)

#print axioms common_count
#print axioms ordinary_at_wall
end E107StationaryLabels
