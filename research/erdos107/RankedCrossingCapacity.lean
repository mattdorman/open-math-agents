import StationaryCrossingExceptions
import OneCrossingProfiles

/-! # Total crossings with three permitted outside the eleven exempt pairs

For each old point the positive far-anchor comparisons are a suffix of the
second flank order. A negative near-anchor comparison propagates to earlier
flanks and later old ranks. Combining the two implications forces additional
crossings at specified positions in the seventeen-by-thirteen table. -/

open private E107StationaryCrossingExceptions.lift_order from StationaryCrossingExceptions

namespace E107RankedCrossingCapacity
open Finset E107ZeroCrossing E107OneCrossing
open E107MutationSaturation (Point orient)
open E107UnqueriedCrossingPairs (exceptionPairs)
abbrev Cell := Label × Label

private theorem negative_at_later_rank {p : Label → Point} (hi : Above p) (lo : Below p) (ranked : Ordered p)
    {s w z : Label} (wing : Wing s) (oldW : Extra w) (oldZ : Extra z) (wz : w ≤ z)
    (neg : orient (p 0) (p s) (p w)<0) : orient (p 0) (p s) (p z)<0 := by
  rcases wz.eq_or_lt with rfl|step
  · exact neg
  have identity : orient (p 0) (p 1) (p w) * orient (p 0) (p s) (p z) =
      orient (p 0) (p 1) (p z) * orient (p 0) (p s) (p w) +
      orient (p 0) (p 1) (p s) * orient (p 0) (p w) (p z) := by unfold orient; ring
  have pos := identity.trans_gt (add_pos (mul_pos_of_neg_of_neg (lo _ oldZ) neg)
    (mul_pos (hi _ wing) (ranked _ _ oldW step)))
  exact ((mul_pos_iff.mp pos).resolve_left (fun wrong => wrong.1.not_gt (lo _ oldW))).2

/-- A crossing on the low flank in rank z supplies its far-anchor sign.
A crossing at the high flank in this or an earlier rank supplies the
near-anchor sign. The two flank comparisons use the two endpoint orders. -/
theorem propagate {p : Label → Point} (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    (ranked : Ordered p) {l t s w z : Label} (target : Wing t)
    (low : (l,z)∈crossings p) (high : (s,w)∈crossings p) (earlier : w ≤ z)
    (atNear : t ≤ s) (atFar : otherRank l ≤ otherRank t) : (t,z)∈crossings p := by
  obtain ⟨leftWing,oldZ,hLow⟩ := mem_crossings.mp low
  obtain ⟨rightWing,oldW,hHigh⟩ := mem_crossings.mp high
  have far := ((segments_meet_iff (hi _ leftWing) (lo _ oldZ)).mp hLow).2
  have near := negative_at_later_rank hi lo ranked rightWing oldW oldZ earlier
    (((segments_meet_iff (hi _ rightWing) (lo _ oldW)).mp hHigh).1)
  apply mem_crossings.mpr
  refine ⟨target,oldZ,(segments_meet_iff (hi _ target) (lo _ oldZ)).mpr ⟨?_,?_⟩⟩
  · rcases atNear.eq_or_lt with rfl|step
    · exact near
    · exact earlier_negative (hi _ rightWing) (hi _ target) (lo _ oldZ)
        ((orders _ _ target rightWing).1 step) near
  · rcases atFar.eq_or_lt with eq|step
    · exact otherRank.injective eq ▸ far
    · exact later_positive (hi _ leftWing) (hi _ target) (lo _ oldZ) ((orders _ _ leftWing target).2 step) far

/-- Six unexempted crossing positions used in the upper bound. -/
private def candidates : Finset Cell := {(12,20),(13,20),(15,20),(16,27),(16,30),(14,31)}

private def forced (kept : Finset Cell) := candidates.filter fun q =>
  (kept.filter fun l => l.2=q.2 ∧ otherRank l.1 ≤ otherRank q.1).Nonempty ∧
  (kept.filter fun h => h.2 ≤ q.2 ∧ q.1 ≤ h.1).Nonempty

private theorem candidates_ok : ∀ q ∈ candidates, Wing q.1 ∧ q∉exceptionPairs ∧ q.1≠4 := by decide +kernel

private theorem forced_outside {p : Label → Point} (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    (ranked : Ordered p) {kept : Finset Cell} (seen : kept⊆crossings p) :
    forced kept ⊆ crossings p \ exceptionPairs := by
  rintro ⟨t,z⟩ mem
  obtain ⟨candidate,lows,highs⟩ := mem_filter.mp mem
  obtain ⟨⟨l,v⟩,hl,eq,far⟩ := filter_nonempty_iff.mp lows
  obtain ⟨⟨s,w⟩,hs,wz,near⟩ := filter_nonempty_iff.mp highs
  change v=z at eq
  subst v
  obtain ⟨target,outside,_⟩ := candidates_ok _ candidate
  exact mem_sdiff.mpr ⟨propagate hi lo orders ranked target (seen hl) (seen hs) wz near far,outside⟩

/-- These eleven short cases remove just one of the marked positions.
The surviving comparisons force at least four unexempted crossings. -/
private theorem any_ten : ∀ e∈exceptionPairs, 4 ≤ (forced (exceptionPairs.erase e)).card := by decide +kernel

private theorem marked_size : exceptionPairs.card=11 := by decide +kernel

theorem at_most_twelve (p : Label → Point) (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    (ranked : Ordered p) (few : (crossings p \ exceptionPairs).card ≤ 3) : (crossings p).card ≤ 12 := by
  classical
  let C := crossings p
  have partition := card_inter_add_card_sdiff C exceptionPairs
  change (C \ exceptionPairs).card ≤ 3 at few
  suffices marked : (C ∩ exceptionPairs).card ≤ 9 by change C.card ≤ 12; omega
  by_contra! many
  have part := card_inter_add_card_sdiff exceptionPairs C
  rw [inter_comm exceptionPairs C,marked_size] at part
  have one : (exceptionPairs \ C).card ≤ 1 := by omega
  obtain ⟨e,member,rest⟩ : ∃ e∈exceptionPairs, exceptionPairs.erase e⊆C := by
    by_cases has : (exceptionPairs \ C).Nonempty
    · obtain ⟨e,miss⟩ := has
      refine ⟨e,(mem_sdiff.mp miss).1,?_⟩
      intro x hx
      obtain ⟨ne,hit⟩ := mem_erase.mp hx
      by_contra absent
      exact ne (card_le_one_iff.mp one (mem_sdiff.mpr ⟨hit,absent⟩) miss)
    · refine ⟨(11,20),by decide,?_⟩
      intro x hx
      by_contra absent
      exact has ⟨x,mem_sdiff.mpr ⟨(mem_erase.mp hx).2,absent⟩⟩
  exact (by decide : ¬4 ≤ 3) ((any_ten e member).trans ((card_le_card
    (forced_outside hi lo orders ranked rest)).trans few))

private def earlyFill : Finset Label := {6,7,8,9}
private theorem earlyOk : ∀r∈earlyFill, Wing r ∧ otherRank 4 ≤ otherRank r ∧ r.val ≤ 9 := by decide +kernel
private theorem noSmallException : ∀ q∈exceptionPairs, 11 ≤ q.1.val := by decide +kernel
private def late := exceptionPairs.filter (fun p => p.2≠20)
private theorem lateCounts : late.card=8 ∧ (forced late).card=3 := by decide +kernel

/-- If flank 4 is crossed, no marked position at old rank 20 can be crossed.
Otherwise the same rank as the flank-4 crossing acquires flanks 6 through 9. -/
theorem no_first_rank {p : Label → Point} (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    (ranked : Ordered p) (few : (crossings p \ exceptionPairs).card ≤ 3)
    {z : Label} (hit : (4,z)∈crossings p) : crossings p ∩ exceptionPairs ⊆ late := by
  intro e he
  obtain ⟨cross,exempt⟩ := mem_inter.mp he
  refine mem_filter.mpr ⟨exempt,?_⟩
  intro first
  obtain ⟨s,w⟩ := e
  change w=20 at first
  subst w
  let extra := earlyFill ×ˢ ({z} : Finset Label)
  have inc : extra ⊆ crossings p \ exceptionPairs := by
    rintro ⟨r,y⟩ hy
    obtain ⟨hr,inZ⟩ := mem_product.mp hy
    obtain rfl := mem_singleton.mp inZ
    obtain ⟨wing,atFar,bnd⟩ := earlyOk r hr
    have high : 11 ≤ s.val := noSmallException _ exempt
    have old20 : 20 ≤ y.val := (mem_crossings.mp hit).2.1
    apply mem_sdiff.mpr
    refine ⟨propagate hi lo orders ranked wing hit cross (show (20:Label) ≤ y from old20) (show r ≤ s by change r.val ≤ s.val; omega) atFar,?_⟩
    intro forbidden
    have bad : 11 ≤ r.val := noSmallException (r,y) forbidden
    omega
  have ct : extra.card=4 := by
    rw [show extra.card=earlyFill.card*({z}:Finset Label).card from card_product ..,card_singleton,mul_one]
    decide
  have := (card_le_card inc).trans few
  omega

theorem at_most_ten_of_four (p : Label → Point) (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    (ranked : Ordered p) (few : (crossings p \ exceptionPairs).card ≤ 3)
    (first : ∃z, Extra z ∧ Crosses p 4 z) : (crossings p).card ≤ 10 := by
  classical
  obtain ⟨z,old,edge⟩ := first
  have hit : (4,z)∈crossings p := mem_crossings.mpr ⟨by decide,old,edge⟩
  have part := card_inter_add_card_sdiff (crossings p) exceptionPairs
  suffices bound : (crossings p ∩ exceptionPairs).card ≤ 7 by omega
  by_contra! ge
  have included := no_first_rank hi lo orders ranked few hit
  have eq : crossings p ∩ exceptionPairs = late := eq_of_subset_of_card_le included (lateCounts.1.symm ▸ ge)
  have sub : late⊆crossings p := eq ▸ inter_subset_left
  have other := forced_outside hi lo orders ranked sub
  have outside : (4,z)∈crossings p \ exceptionPairs :=
    mem_sdiff.mpr ⟨hit,fun h => (by decide : ¬11 ≤ (4:Label).val) (noSmallException _ h)⟩
  have fresh : (4,z)∉forced late := fun h => (candidates_ok _ (mem_filter.mp h).1).2.2 rfl
  have count := card_le_card (insert_subset outside other)
  rw [card_insert_of_notMem fresh,lateCounts.2] at count
  omega

open E107StationaryLabels (FixedLabel Matches Opposite crossingPairs full down)
open E107StationaryCrossingExceptions (SortedOld stationaryExceptions)

/-- Intrinsic bounds for the ordered nineteen-point seed and its thirteen
opposite points. A crossing on flank 4 lowers the maximum from twelve to ten. -/
theorem stationary_bounds (p : FixedLabel → Point) (seed : Matches p) (lo : Opposite p) (ranked : SortedOld p)
    (few : (crossingPairs p \ stationaryExceptions).card ≤ 3) :
    (crossingPairs p).card ≤ 12 ∧ ((∃ z, (4,z)∈crossingPairs p) → (crossingPairs p).card ≤ 10) := by
  let q := p ∘ down
  have same (i) : q (full i)=p i := by simp only [q,Function.comp_apply,E107StationaryLabels.down_full]
  have prescribed := E107StationaryLabels.lift_seed same seed
  have hi := E107ZeroCrossingSeed.above_of_seed prescribed
  have low := E107StationaryLabels.lift_below same lo
  have ord := E107OneCrossing.flank_orders_of_seed prescribed
  have sorted := E107StationaryCrossingExceptions.lift_order same ranked
  have budget := (E107StationaryCrossingExceptions.outside_count_lift same).symm.trans_le few
  have size := E107StationaryLabels.lift_count same
  refine ⟨size ▸ at_most_twelve q hi low ord sorted budget,?_⟩
  rintro ⟨z,hit⟩
  have hoch : (4,full z) ∈ crossings q := by
    rw [← E107StationaryLabels.lift_pairs same]
    exact mem_map.mpr ⟨(4,z),hit,rfl⟩
  obtain ⟨_,old,cross⟩ := mem_crossings.mp hoch
  exact size ▸ at_most_ten_of_four q hi low ord sorted budget ⟨full z,old,cross⟩

#print axioms propagate
#print axioms at_most_twelve
#print axioms no_first_rank
#print axioms at_most_ten_of_four
#print axioms stationary_bounds
end E107RankedCrossingCapacity
