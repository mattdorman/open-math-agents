import ZeroCrossingGeometry

/-! # Noncrossing points cannot separate an inverted pair of rays

If two upper rays exchange their order between the anchors, every
opposite-side point that misses both crossing windows has the same
mixed sign against both rays, at both anchors.
-/
namespace E107ZeroCrossing
open E107MutationSaturation (Point orient)

private theorem increasing_mixed {o t r s z : Point}
    (hr : 0<orient o t r) (hs : 0<orient o t s) (hz : orient o t z<0)
    (up : 0<orient o r s) (before : 0<orient o r z) : 0<orient o s z := by
  have id : orient o t r * orient o s z =
      orient o t s * orient o r z - orient o t z * orient o r s := by unfold orient; ring
  exact (mul_pos_iff_of_pos_left hr).mp
    (id.trans_gt (sub_pos.mpr ((mul_neg_of_neg_of_pos hz up).trans (mul_pos hs before))))

private theorem decreasing_mixed {c a r s z : Point}
    (hr : 0<orient c a r) (hs : 0<orient c a s) (hz : orient c a z<0) (reverse : orient a r s<0) :
    0<orient a s z → 0<orient a r z := by
  let t : Point := (2*a.1-c.1,2*a.2-c.2)
  have height (v : Point) : orient a t v = orient c a v := by dsimp [t,orient]; ring
  have swap : 0 < orient a s r := by
    rw [show orient a s r = -orient a r s by unfold orient; ring]
    exact neg_pos.mpr reverse
  exact increasing_mixed ((height s).trans_gt hs) ((height r).trans_gt hr) ((height z).trans_lt hz) swap

/-- The implication around each anchor goes in opposite directions on
an inverted pair. Agreement across the anchors therefore forces equality
of the two sign bits, with no restriction on the location of the old point. -/
theorem inverted_pair_agrees {c a r s z : Point}
    (hr : 0<orient c a r) (hs : 0<orient c a s) (hz : orient c a z<0)
    (forward : 0<orient c r s) (reverse : orient a r s<0)
    (agreeR : 0<orient c r z ↔ 0<orient a r z) (agreeS : 0<orient c s z ↔ 0<orient a s z) :
    0<orient c r z ↔ 0<orient c s z := by
  exact ⟨increasing_mixed hr hs hz forward,
    fun pos => agreeR.mpr (decreasing_mixed hr hs hz reverse (agreeS.mp pos))⟩

/-- For an inverted upper pair, every old point whose segment from the
second ray crosses the anchor chord also crosses it from the first.
This inclusion holds at arbitrary total crossing counts. -/
theorem inverted_crossings_nested {c a r s z : Point}
    (hr : 0<orient c a r) (hs : 0<orient c a s) (hz : orient c a z<0)
    (forward : 0<orient c r s) (reverse : orient a r s<0) :
    ¬Disjoint (openSegment ℝ c a) (openSegment ℝ s z) →
      ¬Disjoint (openSegment ℝ c a) (openSegment ℝ r z) := by
  intro cross
  obtain ⟨fromC,fromA⟩ := (segments_meet_iff hs hz).mp cross
  have id : orient c a s * orient c r z =
      orient c a r * orient c s z + orient c a z * orient c r s := by unfold orient; ring
  apply (segments_meet_iff hr hz).mpr
  exact ⟨neg_of_mul_neg_right (id.trans_lt (add_neg (mul_neg_of_pos_of_neg hr fromC)
    (mul_neg_of_neg_of_pos hz forward))) hs.le, decreasing_mixed hr hs hz reverse fromA⟩

theorem twins_contract {p : Label → Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (empty : NoCross p) (forward : 0<orient (p 0) (p 4) (p 5)) (reverse : orient (p 1) (p 4) (p 5)<0) :
    ∀ z, Extra z → (0<orient (p 0) (p 4) (p z) ↔ 0<orient (p 0) (p 5) (p z)) ∧
      (0<orient (p 1) (p 4) (p z) ↔ 0<orient (p 1) (p 5) (p z)) := by
  intro z old
  have agrees := (no_cross_iff_agreement gp hi lo).mp empty
  have r := agrees 4 z (by decide) old
  have s := agrees 5 z (by decide) old
  have c := inverted_pair_agrees (hi 4 (by decide)) (hi 5 (by decide)) (lo z old) forward reverse r s
  exact ⟨c,r.symm.trans (c.trans s)⟩

#print axioms inverted_pair_agrees
#print axioms inverted_crossings_nested
#print axioms twins_contract
end E107ZeroCrossing
