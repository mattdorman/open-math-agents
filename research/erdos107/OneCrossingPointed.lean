import OneCrossingNormalization

/-! # Interpreting an orientation certificate with a single marked crossing

A certificate can reserve label 32 for the old point at the crossing,
or sort all thirteen old rays and count crossings in the sorted drawing.
Both conventions yield a convex seven containing an old point in the
original labeling.
-/
namespace E107OneCrossing
open Finset E107ZeroCrossing
open E107JointInsertion (Rule)
open E107MutationSaturation (Point orient Signed)

def PointedPost (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → FlankOrders p →
    IncreasingRest p → PointedCase p → Witness p

def SortedPost (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → Ordered p → AtMostOne p → Witness p

def PositivePost (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → FlankOrders p → AtMostOne p → ¬NoCross p → Witness p

private theorem crossing_comp {p : Label → Point} {π : Equiv.Perm Label} (fixes : FixesSeed π)
    {r : Label} (wr : Wing r) (z : Label) : Crosses (p ∘ π) r z ↔ Crosses p r (π z) := by
  simp only [Crosses,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),fixes r (by omega)]

theorem at_most_one_comp {p : Label → Point} {π : Equiv.Perm Label} (fixes : FixesSeed π)
    (one : AtMostOne p) : AtMostOne (p ∘ π) := by
  apply at_most_one_iff.mpr
  intro r z s w wr ez first ws ew second
  have eq := at_most_one_iff.mp one r (π z) s (π w) wr ((old_iff fixes z).mpr ez)
    ((crossing_comp fixes wr z).mp first) ws ((old_iff fixes w).mpr ew) ((crossing_comp fixes ws w).mp second)
  exact ⟨eq.1,π.injective eq.2⟩

theorem reindex {rules : List (Rule 33)} {p : Label → Point} {π : Equiv.Perm Label}
    (fixes : FixesSeed π) (given : FixedRows rules p) (gp : Ordinary p) (lo : Below p) :
    FixedRows rules (p ∘ π) ∧ Ordinary (p ∘ π) ∧ Below (p ∘ π) ∧ (Witness (p ∘ π) → Witness p) := by
  refine ⟨?_,fun _ _ _ ij ik jk => gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk),?_,?_⟩
  · intro r hr d hd
    have bounds : d.1.1.val<20 ∧ d.1.2.1.val<20 ∧ d.1.2.2.val<20 := by
      simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
    simp only [E107JointInsertion.turn,Function.comp_apply,fixes _ bounds.1,fixes _ bounds.2.1,fixes _ bounds.2.2]
    exact given _ hr _ hd
  · intro z ez
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide)] using lo (π z) ((old_iff fixes z).mpr ez)
  · rintro ⟨g,gi,⟨j,old⟩,convex⟩
    exact ⟨π ∘ g,π.injective.comp gi,⟨j,(old_iff fixes _).mpr old⟩,convex⟩

theorem unordered_of_sorted {rules : List (Rule 33)} (force : SortedPost rules) (p : Label → Point)
    (given : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p) (one : AtMostOne p) : Witness p := by
  obtain ⟨π,fixes,sorted⟩ := sort_old gp lo
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  have hi' : Above (p ∘ π) := by
    intro r wr
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
      fixes r (lt_trans wr.2 (by decide))] using hi r wr
  exact back (force _ given' gp' hi' lo' sorted (at_most_one_comp fixes one))

theorem positive_of_sorted {rules : List (Rule 33)} (force : SortedPost rules) : PositivePost rules :=
  fun p given gp hi lo _ one _ => unordered_of_sorted force p given gp hi lo one

theorem positive_of_pointed {rules : List (Rule 33)} (force : PointedPost rules) : PositivePost rules := by
  intro p given gp hi lo orders one live
  obtain ⟨t,z,wt,ez,hit,away⟩ := (zero_or_single one).resolve_left live
  obtain ⟨π,fixes,last,sorted⟩ := point_and_sort gp lo z ez
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  have hi' : Above (p ∘ π) := by
    intro r wr
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
      fixes r (lt_trans wr.2 (by decide))] using hi r wr
  have orders' : FlankOrders (p ∘ π) := by
    intro i j wi wj
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
      fixes i (lt_trans wi.2 (by decide)),fixes j (lt_trans wj.2 (by decide))] using orders i j wi wj
  apply back (force _ given' gp' hi' lo' orders' sorted ?_)
  have hitSigns := (segments_meet_iff (hi t wt) (lo z ez)).mp hit
  have ft := fixes t (lt_trans wt.2 (by decide))
  have f0 := fixes 0 (by decide)
  have f1 := fixes 1 (by decide)
  refine ⟨t,wt,?_,?_,?_⟩
  · simpa only [Function.comp_apply,f0,ft,last] using hitSigns.1
  · simpa only [Function.comp_apply,f1,ft,last] using hitSigns.2
  · intro r w wr ew different
    have distinct : r≠t ∨ π w≠z := different.imp id (fun ne eq => ne (π.injective (eq.trans last.symm)))
    have stable := agrees_away gp hi lo wr ((old_iff fixes _).mpr ew)
      (away r (π w) wr ((old_iff fixes _).mpr ew) distinct)
    simpa only [Agrees,Function.comp_apply,f0,f1,fixes r (lt_trans wr.2 (by decide))] using stable

#print axioms at_most_one_comp
#print axioms unordered_of_sorted
#print axioms positive_of_sorted
#print axioms positive_of_pointed
end E107OneCrossing
