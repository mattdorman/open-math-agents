import StationaryLabels
import SupportedConvexSeven
import OneCrossingPointed

/-! # Relabeling the thirteen free old vertices and deleting the spare label -/
namespace E107StationaryLabels
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Wing Extra FixedRows Ordinary Above Below Ordered)
open E107OneCrossing (AtMostOne at_most_one_iff)
open E107RegisteredInsertion (coordinates)
open E107SupportedConvexSeven (Witness)
open E107ZeroCrossingSeed (MatchesSeed)
open Finset EuclideanGeometry

/-- Sorting the thirteen old rays fixes every possible occurrence of the omitted label. -/
theorem unsort {p : Label → Point} {rules : List (E107JointInsertion.Rule 33)}
    (solve : ∀ t, FixedRows rules t → Ordinary t → Above t → Below t → Ordered t →
      E107SingleCrossingInsertion.UniqueCrossing t → Witness 19 t)
    (given : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (one : AtMostOne p) : Witness 19 p := by
  obtain ⟨π,fixes,ranked⟩ := E107OneCrossing.sort_old gp lo
  obtain ⟨giv,reg,low,_⟩ := E107OneCrossing.reindex fixes given gp lo
  have high : Above (p ∘ π) := by
    intro r wr
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),fixes r (by omega)] using hi r wr
  obtain ⟨g,omitted,⟨j,old⟩,poly⟩ := solve _ giv reg high low ranked
    (at_most_one_iff.mp (E107OneCrossing.at_most_one_comp fixes one))
  refine ⟨π ∘ g,?_,⟨j,(E107OneCrossing.old_iff fixes _).mpr old⟩,poly⟩
  intro i e
  exact omitted i (π.injective (e.trans (fixes 19 (by decide)).symm))

theorem lift_seed {p : FixedLabel → Point} {q : Label → Point}
    (same : ∀i, q (full i)=p i) (seed : Matches p) : MatchesSeed q := by
  intro i j k hi hj hk ref
  have first (u : Label) (h : u.val<19) : u≠19 := by rintro rfl;exact (by decide : ¬(19:Label).val<19) h
  have bound : ∀u : Label, u.val<19 → (down u).val<19 := by decide +kernel
  have m := seed (down i) (down j) (down k) (bound i hi) (bound j hj) (bound k hk)
  rw [full_down _ (first _ hi), full_down _ (first _ hj), full_down _ (first _ hk)] at m
  simpa only [on_stationary same _ (first _ hi),on_stationary same _ (first _ hj),
    on_stationary same _ (first _ hk)] using m ref

theorem lift_below {p : FixedLabel → Point} {q : Label → Point}
    (same : ∀i, q (full i)=p i) (lo : Opposite p) : Below q := by
  intro z ez
  have hz : z≠19 := by rintro rfl;exact (by decide : ¬Extra 19) ez
  rw [on_stationary same 0 (by decide),on_stationary same 1 (by decide),on_stationary same _ hz]
  exact lo _ (down_old _ ez)

theorem lift_one {V : Type*} [AddCommMonoid V] [Module ℝ V] {p : FixedLabel → V} {q : Label → V}
    (same : ∀i, q (full i)=p i) (one : OneCrossing p) : AtMostOne q := by
  have flankNe (r : Label) (h : Wing r) : r≠19 := by rintro rfl;exact (by decide : ¬Wing 19) h
  have oldNe (z : Label) (h : Extra z) : z≠19 := by rintro rfl;exact (by decide : ¬Extra 19) h
  have hit {r z : Label} (hr : Wing r) (hz : Extra z) (h : E107OneCrossing.Crosses q r z) :
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p (down r)) (p (down z))) := by
    change ¬Disjoint (openSegment ℝ (q 0) (q 1)) (openSegment ℝ (q r) (q z)) at h
    rw [on_stationary same 0 (by decide),on_stationary same 1 (by decide),
      on_stationary same _ (flankNe _ hr),on_stationary same _ (oldNe _ hz)] at h
    exact h
  apply at_most_one_iff.mpr
  intro r z s w hr hz hx hs hw hy
  obtain ⟨eq,eq'⟩ := one _ _ _ _ (down_flank _ hr) (down_old _ hz) (hit hr hz hx)
    (down_flank _ hs) (down_old _ hw) (hit hs hw hy)
  exact ⟨((full_down _ (flankNe _ hr)).symm.trans (congrArg full eq)).trans (full_down _ (flankNe _ hs)),
    ((full_down _ (oldNe _ hz)).symm.trans (congrArg full eq')).trans (full_down _ (oldNe _ hw))⟩

def HasSeven (p : FixedLabel → Point) : Prop :=
  ∃g : Fin 7 → FixedLabel, (∃i, Old (g i)) ∧ ConvexIndependent ℝ (p ∘ g)

/-- The conclusion and every geometric hypothesis now involve precisely 32 actual labels. -/
theorem restrict_to_stationary
    (force : ∀ q : Label → Point, MatchesSeed q → Ordinary q → Below q → AtMostOne q → Witness 19 q)
    (p : FixedLabel → Point) (seed : Matches p) (gp : General p) (lo : Opposite p)
    (one : OneCrossing p) : HasSeven p := by
  obtain ⟨q,ord,same⟩ := extend p gp
  obtain ⟨g,omitted,⟨j,old⟩,poly⟩ := force q (lift_seed same seed) ord (lift_below same lo) (lift_one same one)
  have points : p ∘ (down ∘ g) = q ∘ g := funext (fun i => (on_stationary same _ (omitted i)).symm)
  exact ⟨down ∘ g,⟨j,down_old _ old⟩,points ▸ poly⟩

theorem registered_seven (force : ∀ p : FixedLabel → Point, Matches p → General p → Opposite p → OneCrossing p → HasSeven p)
    (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p)) (gp : General (coordinates ∘ p))
    (lo : Opposite (coordinates ∘ p)) (one : OneCrossing p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H := by
  have segment (a b : ℝ²) : coordinates '' openSegment ℝ a b = openSegment ℝ (coordinates a) (coordinates b) :=
    image_openSegment ℝ coordinates.toLinearMap.toAffineMap a b
  have counted : OneCrossing (coordinates ∘ p) := by
    simpa only [OneCrossing,Function.comp_apply,←segment,Set.disjoint_image_iff coordinates.injective] using one
  obtain ⟨g,new,poly⟩ := force _ seed gp lo counted
  exact E107JointInsertion.registered_witness (base:=19) new poly

#print axioms restrict_to_stationary
#print axioms registered_seven
end E107StationaryLabels
