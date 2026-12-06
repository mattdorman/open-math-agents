import OneCrossingPointed
import ZeroCrossingSurvival

/-! # The angular signs of the marked old point

The anchor-0 order on the seventeen flanks is increasing, and the
anchor-1 order exchanges only labels 4 and 5. If the marked old point
has exactly one crossing, its crossed flank determines all 34 mixed
signs, with one possible free sign when the crossed flank is 4.
-/
namespace E107OneCrossing
open Finset E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open scoped Classical

set_option maxHeartbeats 0 in
private theorem seed_order : ∀ i j : Label, Wing i → Wing j →
    (i<j → 0<referenceTurn coords (0:Label) i j) ∧
    (otherRank i<otherRank j → 0<referenceTurn coords (1:Label) i j) := by decide +kernel

theorem flank_orders_of_seed {p : Label → Point} (seed : E107ZeroCrossingSeed.MatchesSeed p) : FlankOrders p := by
  intro i j wi wj
  have take (o : Label) (small : o.val<19) (h : 0<referenceTurn coords o i j) :
      0<orient (p o) (p i) (p j) := by
    have positive : (0:ℝ)<referenceTurn coords o i j := by exact_mod_cast h
    exact (mul_pos_iff_of_pos_left positive).mp (seed o i j small wi.2 wj.2 h.ne')
  exact ⟨fun ij => take 0 (by decide) ((seed_order i j wi wj).1 ij),
    fun ij => take 1 (by decide) ((seed_order i j wi wj).2 ij)⟩

theorem later_positive {c a t r z : Point} (ht : 0<orient c a t) (hr : 0<orient c a r)
    (hz : orient c a z<0) (tr : 0<orient a t r) (hit : 0<orient a t z) : 0<orient a r z := by
  have id : orient c a t * orient a r z =
      orient c a r * orient a t z - orient c a z * orient a t r := by unfold orient; ring
  exact (mul_pos_iff_of_pos_left ht).mp
    (id.trans_gt (sub_pos.mpr ((mul_neg_of_neg_of_pos hz tr).trans (mul_pos hr hit))))

theorem earlier_negative {c a t r z : Point} (ht : 0<orient c a t) (hr : 0<orient c a r)
    (hz : orient c a z<0) (rt : 0<orient c r t) (hit : orient c t z<0) : orient c r z<0 := by
  have id : orient c a t * orient c r z =
      orient c a r * orient c t z + orient c a z * orient c r t := by unfold orient; ring
  exact neg_of_mul_neg_right (id.trans_lt (add_neg (mul_neg_of_pos_of_neg hr hit)
    (mul_neg_of_neg_of_pos hz rt))) ht.le

/-- Label 5 is excluded, and a second value is available only for label 4. -/
def profiles : Finset (Label × Bool) := univ.filter fun tb => Wing tb.1 ∧ tb.1≠5 ∧ (tb.1=4 ∨ tb.2=false)

theorem profile_count : profiles.card=17 := by decide +kernel

/-- The Boolean argument selects the anchor-1 sign when true and the
anchor-0 sign when false. Both agree at every unmarked flank. -/
def profileSign (t : Label) (exception anchorOne : Bool) (r : Label) : Bool :=
  if r=t then anchorOne else if t=4 ∧ r=5 then exception else decide (t<r)

private theorem preserved_order : ∀ t r : Label, t<r → ¬(t=4 ∧ r=5) → otherRank t<otherRank r := by
  decide +kernel

/-- Each real marked drawing selects one of the seventeen profiles.
All remaining old points agree at every flank. -/
theorem marked_profile {p : Label → Point} (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    (data : PointedCase p) :
    ∃ tb∈profiles, (∀ r, Wing r →
      (0<orient (p 0) (p r) (p 32) ↔ profileSign tb.1 tb.2 false r=true) ∧
      (0<orient (p 1) (p r) (p 32) ↔ profileSign tb.1 tb.2 true r=true)) ∧
      ∀ r z, Wing r → Extra z → z≠32 → Agrees p r z := by
  classical
  obtain ⟨t,wt,fromC,fromA,off⟩ := data
  have notFive : t≠5 := by
    rintro rfl
    have C := (orders 4 5 (by decide) (by decide)).1 (by decide)
    have A := (orders 5 4 (by decide) (by decide)).2 (by decide)
    have reversed : orient (p 1) (p 4) (p 5)<0 := by
      rw [show orient (p 1) (p 4) (p 5) = -orient (p 1) (p 5) (p 4) by unfold orient; ring]
      exact neg_lt_zero.mpr A
    have crossed := (segments_meet_iff (hi 5 (by decide)) (lo 32 (by decide))).mpr ⟨fromC,fromA⟩
    have both := (segments_meet_iff (hi 4 (by decide)) (lo 32 (by decide))).mp
      (inverted_crossings_nested (hi 4 (by decide)) (hi 5 (by decide)) (lo 32 (by decide)) C reversed crossed)
    exact both.1.not_gt ((off 4 32 (by decide) (by decide) (Or.inl (by decide))).mpr both.2)
  let flag := if t=4 then decide (0<orient (p 0) (p 5) (p 32)) else false
  have allowed : (t,flag)∈profiles := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,wt,notFive,?_⟩
    by_cases eq : t=4
    · exact Or.inl eq
    · exact Or.inr (if_neg eq)
  refine ⟨(t,flag),allowed,?_,fun r z wr ez nz => off r z wr ez (Or.inr nz)⟩
  intro r wr
  by_cases rt : r=t
  · subst r; simp [profileSign,fromC.not_gt,fromA]
  have same := off r 32 wr (by decide) (Or.inl rt)
  have first : 0<orient (p 0) (p r) (p 32) ↔ profileSign t flag false r=true := by
    by_cases special : t=4 ∧ r=5
    · obtain ⟨rfl,rfl⟩ := special
      simp [profileSign,flag]
    · simp only [profileSign,if_neg rt,if_neg special,decide_eq_true_eq]
      rcases lt_or_gt_of_ne rt with prior|after
      · have neg := earlier_negative (hi t wt) (hi r wr) (lo 32 (by decide)) ((orders r t wr wt).1 prior) fromC
        exact iff_of_false neg.not_gt prior.not_gt
      · have pos := later_positive (hi t wt) (hi r wr) (lo 32 (by decide))
          ((orders t r wt wr).2 (preserved_order t r after special)) fromA
        exact iff_of_true (same.mpr pos) after
  refine ⟨first,?_⟩
  change 0<orient (p 1) (p r) (p 32) ↔ profileSign t flag true r=true
  rw [show profileSign t flag true r=profileSign t flag false r by simp [profileSign,rt]]
  exact same.symm.trans first

/-- A proof for each allowed profile may retain a different list of
geometric source rows. -/
abbrev RuleFamily := Label × Bool → List (E107JointInsertion.Rule 33)

def ProfilePost (family : RuleFamily) : Prop :=
  ∀ tb∈profiles, ∀ p, FixedRows (family tb) p → Ordinary p → Below p → IncreasingRest p →
    (∀ r z, Wing r → Extra z → z≠32 → Agrees p r z) →
    (∀ r, Wing r →
      (0<orient (p 0) (p r) (p 32) ↔ profileSign tb.1 tb.2 false r=true) ∧
      (0<orient (p 1) (p r) (p 32) ↔ profileSign tb.1 tb.2 true r=true)) → Witness p

noncomputable def allRows (family : RuleFamily) := profiles.toList.flatMap family

theorem profile_tables_force {family : RuleFamily} (force : ProfilePost family) : PointedPost (allRows family) := by
  intro p given gp hi lo orders sorted pointed
  obtain ⟨tb,allowed,signs,other⟩ := marked_profile hi lo orders pointed
  apply force tb allowed p _ gp lo sorted other signs
  intro r hr d hd
  exact given r (List.mem_flatMap.mpr ⟨tb,mem_toList.mpr allowed,hr⟩) d hd

theorem profile_tables_audited {family : RuleFamily} {ref : Label → Label → Label → ℤ}
    (checks : ∀ tb∈profiles, E107ManyWedgeWall.Audit (0:Label) 1 19 ref 20 (family tb)) :
    E107ManyWedgeWall.Audit (0:Label) 1 19 ref 20 (allRows family) := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨tb,allowed,inside⟩ := List.mem_flatMap.mp hr
  exact List.all_eq_true.mp (checks tb (mem_toList.mp allowed)) r inside

#print axioms earlier_negative
#print axioms later_positive
#print axioms flank_orders_of_seed
#print axioms profile_count
#print axioms marked_profile
#print axioms profile_tables_force
#print axioms profile_tables_audited
end E107OneCrossing
