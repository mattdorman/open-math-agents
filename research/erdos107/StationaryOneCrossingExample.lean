import StationaryOneCrossingResult
import OneCrossingExample

/-! # A 32-point realization with exactly one crossed flank-to-old segment

Delete the moving vertex from the existing exact integer wall. The old label
20 becomes 19 in the 32-label indexing. The segment from flank 2 to this
opposite point is the unique crossing, and the stationary theorem applies.
-/
namespace E107StationaryOneCrossExample
open E107MutationSaturation (Point orient)
open E107WallInterpolation (place)
open E107StationaryLabels
open E107ZeroCrossing (Label)
open E107OneCrossingExample (embed x y v)
open Finset

noncomputable def cloud : FixedLabel → Point := (place x y ∘ embed) ∘ full

private theorem inject_full : Function.Injective full := fun i j h =>
  ((down_full i).symm.trans (congrArg down h)).trans (down_full j)

theorem seed_matches : Matches cloud := by
  intro i j k hi hj hk ref
  have bounds : ∀ u : FixedLabel, u.val<19 → (full u).val<19 := by decide +kernel
  exact E107OneCrossingExample.matches_seed _ _ _ (bounds i hi) (bounds j hj) (bounds k hk) ref

theorem ordinary : General cloud := by
  intro i j k ij ik jk
  have h := (E107ManyWedgeWall.regular E107OneCrossingExample.single _ _ _
    (embed.injective.ne (inject_full.ne ij)) (embed.injective.ne (inject_full.ne ik))
    (embed.injective.ne (inject_full.ne jk))).1
  exact ((E107WallInterpolation.old_turn (embed 19) x y v ..) ▸ h)

theorem below : Opposite cloud := fun z hz =>
  E107OneCrossingExample.real_wall.2.2.2.2.2.2 (full z) ((full_old z).mpr hz)

theorem crossed (r z : FixedLabel) (hr : Flank r) (hz : Old z) :
    ¬Disjoint (openSegment ℝ (cloud 0) (cloud 1)) (openSegment ℝ (cloud r) (cloud z)) ↔
      r=2 ∧ z=19 := by
  have h := @E107OneCrossing.mem_crossings _ _ _ (place x y ∘ embed) (full r) (full z)
  rw [E107OneCrossingExample.unique_pair,mem_singleton,Prod.mk.injEq] at h
  have a := (full_flank r).mpr hr
  have b := (full_old z).mpr hz
  change E107OneCrossing.Crosses (place x y ∘ embed) (full r) (full z) ↔ _
  constructor
  · intro c
    obtain ⟨eq1,eq2⟩ := h.mpr ⟨a,b,c⟩
    exact ⟨inject_full (a₂:=2) eq1,inject_full (a₂:=19) eq2⟩
  · rintro ⟨rfl,rfl⟩
    exact (h.mp ⟨rfl,rfl⟩).2.2

theorem example_seven : ¬Disjoint (openSegment ℝ (cloud 0) (cloud 1)) (openSegment ℝ (cloud 2) (cloud 19)) ∧
    HasSeven cloud := by
  refine ⟨(crossed 2 19 (by decide) (by decide)).mpr ⟨rfl,rfl⟩,?_⟩
  apply E107StationaryOneCross.real_stationary_seven cloud seed_matches ordinary below
  intro r z s w hr hz hit hs hw alsoHit
  obtain ⟨rfl,rfl⟩ := (crossed r z hr hz).mp hit
  obtain ⟨rfl,rfl⟩ := (crossed s w hs hw).mp alsoHit
  exact ⟨rfl,rfl⟩


/-- Three fixed flanks and four opposite points give an explicit witness in cyclic order. -/
def heptagon : Fin 7 → FixedLabel := ![4,7,8,21,22,25,26]

open private E107OneCrossingExample.D E107OneCrossingExample.castD from OneCrossingExample

theorem displayed_heptagon : ConvexIndependent ℝ (cloud ∘ heptagon) := by
  have turns : ∀ i j k : Fin 7, i < j → j < k →
        0 < E107OneCrossingExample.D (full (heptagon i)) (full (heptagon j)) (full (heptagon k)) := by
    decide +kernel
  apply E107MutationSaturation.convex_of_order
  intro i j k ij jk
  change 0 < orient ((place x y ∘ embed) (full (heptagon i))) ((place x y ∘ embed) (full (heptagon j)))
    ((place x y ∘ embed) (full (heptagon k)))
  rw [E107OneCrossingExample.castD]
  exact_mod_cast turns i j k ij jk

#print axioms displayed_heptagon
#print axioms crossed
#print axioms example_seven
end E107StationaryOneCrossExample
