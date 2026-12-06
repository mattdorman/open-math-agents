import RealIntervalCoverage
import WallSideInterpolation

/-! # The segment test for an old point and a replacement point

When the two points are on opposite sides of the anchor line, their
segment meets its unique intersection with that line in its interior.
The signs at the two anchors determine whether this intersection is
also inside the anchor segment.
-/
namespace E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107RealIntervalCoverage (Reaches)

private def mix (p q : Point) (t : ℝ) : Point := (1-t) • p + t • q

private theorem mix_turn (p q r z : Point) (s : ℝ) :
    orient (mix p q s) r z = orient p r z + s * (orient q r z - orient p r z) := by
  dsimp [mix,orient]
  ring

private theorem gap (c a r z : Point) :
    orient a r z - orient c r z = orient c a r - orient c a z := by unfold orient; ring

/-- The project's directed endpoint test is exactly intersection of the
two ordinary open line segments. -/
theorem segments_meet_iff {c a r z : Point} (above : 0<orient c a r) (below : orient c a z<0) :
    ¬Disjoint (openSegment ℝ c a) (openSegment ℝ r z) ↔ Reaches orient c a r z := by
  rw [Set.not_disjoint_iff]
  let den := orient c a r - orient c a z
  have denPos : 0<den := sub_pos.mpr (below.trans above)
  have slope : orient a r z - orient c r z = den := gap c a r z
  constructor
  · rintro ⟨w,hc,hr⟩
    rw [openSegment_eq_image] at hc hr
    obtain ⟨s,hs,cs⟩ := hc
    obtain ⟨t,_,rt⟩ := hr
    have equal : mix c a s=mix r z t := cs.trans rt.symm
    have zero : orient (mix r z t) r z=0 := by dsimp [mix,orient]; ring
    rw [←equal,mix_turn,slope] at zero
    constructor
    · linarith only [zero,mul_pos hs.1 denPos]
    · linarith only [zero,slope,mul_pos (sub_pos.mpr hs.2) denPos]
  · rintro ⟨right,left⟩
    let s := -orient c r z / den
    let t := orient c a r / den
    have hs : s ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos (neg_pos.mpr right) denPos,
      (div_lt_one denPos).mpr (by linarith only [left,slope])⟩
    have ht : t ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos above denPos,
      (div_lt_one denPos).mpr (by dsimp [den]; linarith only [below])⟩
    have equal : mix c a s=mix r z t := by
      apply Prod.ext <;> dsimp [mix,s,t] <;> field_simp [denPos.ne'] <;> dsimp [den,orient] <;> ring
    refine ⟨mix r z t,?_,?_⟩
    · rw [openSegment_eq_image]
      exact ⟨s,hs,equal⟩
    · rw [openSegment_eq_image]
      exact ⟨t,ht,rfl⟩

/-- Away from collinear triples, a noncrossing pair gives the same
orientation sign from both anchors, and conversely. -/
theorem zero_crossing_iff {c a r z : Point} (above : 0<orient c a r) (below : orient c a z<0)
    (ordinaryC : orient c r z≠0) :
    Disjoint (openSegment ℝ c a) (openSegment ℝ r z) ↔ (0<orient c r z ↔ 0<orient a r z) := by
  have increasing : orient c r z < orient a r z :=
    sub_pos.mp ((gap c a r z).symm ▸ sub_pos.mpr (below.trans above))
  have crossing := segments_meet_iff above below
  by_cases right : 0<orient c r z
  · simp only [right,increasing.trans' right,iff_self,iff_true]
    by_contra bad
    exact (crossing.mp bad).1.not_gt right
  · have negative := lt_of_le_of_ne (le_of_not_gt right) ordinaryC
    have eq : ¬Disjoint (openSegment ℝ c a) (openSegment ℝ r z) ↔ 0<orient a r z := by
      simpa only [Reaches,negative,true_and] using crossing
    simp only [right,false_iff]
    simpa only [not_not] using not_congr eq

#print axioms segments_meet_iff
#print axioms zero_crossing_iff
end E107ZeroCrossing
