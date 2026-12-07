import ResidualPentagonRectangles
import ZeroCrossingSegments

/-! # A pentagon window is a chord-crossing window

For a positive pentagon A,B,U,V,W, one opposite point lies in the
window exactly when its segments to U and W cross the open chord AB.
Its segment to V then crosses as well.
-/
open private E107PentagonRectangle.atA E107PentagonRectangle.atB
  E107PentagonRectangle.rotate E107PentagonRectangle.positive_product from PentagonRectangle
open private E107ResidualRectangles.first E107ResidualRectangles.second
  E107ResidualRectangles.positive_chart from ResidualPentagonRectangles
namespace E107PentagonCrossingWindows
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)
open E107PentagonRectangle (A B s t InRect)
open E107ResidualRectangles (InWindow chart)
open E107ResidualPentagons (front front_positive)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)

def CrossesChord (a b r x : Point) : Prop := ¬Disjoint (openSegment ℝ a b) (openSegment ℝ r x)

theorem crossing_iff {a b r x : Point} (above : 0<orient a b r) (across : 0<orient a x b) :
    CrossesChord a b r x ↔ 0<orient a x r ∧ 0<orient x b r := by
  have low : orient a b x<0 := by
    rw [show orient a b x= -orient a x b by unfold orient; ring]; exact neg_lt_zero.mpr across
  rw [CrossesChord,E107ZeroCrossing.segments_meet_iff above low]
  change (orient a r x<0 ∧ 0<orient b r x) ↔ _
  rw [show orient a r x= -orient a x r by unfold orient; ring,neg_lt_zero,
    show orient b r x=orient x b r by unfold orient; ring]

/-- The near-end and far-end comparisons propagate through all three
flanks in their positive order. -/
theorem window_iff_three {a b u v w x : Point} (pentagon : Positive ![a,b,u,v,w])
    (across : 0<orient a x b) :
    (0<orient a x w ∧ 0<orient x b u) ↔ CrossesChord a b u x ∧ CrossesChord a b v x ∧ CrossesChord a b w x := by
  have hu : 0<orient a b u := pentagon 0 1 2 (by decide) (by decide)
  have hv : 0<orient a b v := pentagon 0 1 3 (by decide) (by decide)
  have hw : 0<orient a b w := pentagon 0 1 4 (by decide) (by decide)
  rw [crossing_iff hu across,crossing_iff hv across,crossing_iff hw across]
  constructor
  · rintro ⟨near,far⟩
    refine ⟨⟨?_,far⟩,⟨?_,?_⟩,near,?_⟩
    · exact E107OppositePentagonPair.earlier_near hw hu (Or.inr (pentagon 0 2 4 (by decide) (by decide))) across near
    · exact E107OppositePentagonPair.earlier_near hw hv (Or.inr (pentagon 0 3 4 (by decide) (by decide))) across near
    · exact E107OppositePentagonPair.later_far hu hv (Or.inr (pentagon 1 2 3 (by decide) (by decide))) across far
    · exact E107OppositePentagonPair.later_far hu hw (Or.inr (pentagon 1 2 4 (by decide) (by decide))) across far
  · rintro ⟨⟨_,far⟩,_,⟨near,_⟩⟩; exact ⟨near,far⟩

theorem window_iff_endpoints {a b u v w x : Point} (pentagon : Positive ![a,b,u,v,w])
    (across : 0<orient a x b) :
    (0<orient a x w ∧ 0<orient x b u) ↔ CrossesChord a b u x ∧ CrossesChord a b w x := by
  constructor
  · intro tests
    obtain ⟨first,_,last⟩ := (window_iff_three pentagon across).mp tests
    exact ⟨first,last⟩
  · rintro ⟨first,last⟩
    exact ⟨((crossing_iff (pentagon 0 1 4 (by decide) (by decide)) across).mp last).1,
      ((crossing_iff (pentagon 0 1 2 (by decide) (by decide)) across).mp first).2⟩

private theorem rectangle_iff_tests {u w x : Point} (hu : 0<u.2) (hw : 0<w.2) (hx : x.2<0) :
    InRect u w x ↔ 0<orient A x w ∧ 0<orient x B u := by
  unfold InRect
  rw [E107PentagonRectangle.atA hx.ne hw.ne',E107PentagonRectangle.rotate x B u,
    E107PentagonRectangle.atB hu.ne' hx.ne,E107PentagonRectangle.positive_product (mul_neg_of_neg_of_pos hx hw),
    E107PentagonRectangle.positive_product (mul_neg_of_pos_of_neg hu hx),sub_neg,sub_neg]

theorem rectangle_iff_three {u v w x : Point} (pentagon : Positive ![A,B,u,v,w]) (hx : x.2<0) :
    InRect u w x ↔ CrossesChord A B u x ∧ CrossesChord A B v x ∧ CrossesChord A B w x := by
  have hu : 0<u.2 := by simpa [A,B,orient] using (show 0<orient A B u from pentagon 0 1 2 (by decide) (by decide))
  have hw : 0<w.2 := by simpa [A,B,orient] using (show 0<orient A B w from pentagon 0 1 4 (by decide) (by decide))
  have low : 0<orient A x B := by simpa [A,B,orient] using hx
  exact (rectangle_iff_tests hu hw hx).trans (window_iff_three pentagon low)

/-- The two physical endpoint tests for a single point in the chart
adapted to any choice of distinct anchors. -/
theorem chart_window_iff {a b u w x : Point} (hu : 0<orient a b u) (hw : 0<orient a b w)
    (across : 0<orient a x b) :
    InRect (chart a b u) (chart a b w) (chart a b x) ↔ 0<orient a x w ∧ 0<orient x b u := by
  have diff : a≠b := by rintro rfl; simp [orient] at across
  have transport (j k l : Point) := E107ResidualRectangles.positive_chart diff j k l
  have first := E107ResidualRectangles.first a b
  have second := E107ResidualRectangles.second diff
  have high (r : Point) (h : 0<orient a b r) : 0<(chart a b r).2 := by
    have yes := (transport a b r).mpr h
    simpa only [first,second,A,B,orient,sub_zero,one_mul,zero_mul] using yes
  have low : (chart a b x).2<0 := by
    have yes := (transport a x b).mpr across
    simpa [first,second,A,B,orient] using yes
  rw [rectangle_iff_tests (high u hu) (high w hw) low,←first,←second,transport,transport]

private theorem front_window_tests {p : I → Point} {s : Word} (fit : Fits p s) {x : Point}
    (across : 0<orient (p 0) x (p 1)) (i : Fin 4) :
    InWindow p i x ↔ 0<orient (p 0) x (p (front i).2.2) ∧ 0<orient x (p 1) (p (front i).1) :=
  chart_window_iff (front_positive fit i 0 1 2 (by decide) (by decide))
    (front_positive fit i 0 1 4 (by decide) (by decide)) across

theorem front_window_iff {p : I → Point} {s : Word} (fit : Fits p s) {x : Point}
    (across : 0<orient (p 0) x (p 1)) (i : Fin 4) :
    InWindow p i x ↔ CrossesChord (p 0) (p 1) (p (front i).1) x ∧ CrossesChord (p 0) (p 1) (p (front i).2.2) x :=
  (front_window_tests fit across i).trans (window_iff_endpoints (front_positive fit i) across)

theorem front_window_iff_three {p : I → Point} {s : Word} (fit : Fits p s) {x : Point}
    (across : 0<orient (p 0) x (p 1)) (i : Fin 4) :
    InWindow p i x ↔ CrossesChord (p 0) (p 1) (p (front i).1) x ∧
      CrossesChord (p 0) (p 1) (p (front i).2.1) x ∧ CrossesChord (p 0) (p 1) (p (front i).2.2) x :=
  (front_window_tests fit across i).trans (window_iff_three (front_positive fit i) across)

#print axioms crossing_iff
#print axioms window_iff_endpoints
#print axioms window_iff_three
#print axioms rectangle_iff_three
#print axioms chart_window_iff
#print axioms front_window_iff
#print axioms front_window_iff_three
end E107PentagonCrossingWindows
