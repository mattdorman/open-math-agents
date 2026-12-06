import OneCrossingPrefixData
import OneCrossingAuditReader

/-! # Stationary comparisons of the at-most-one crossing certificate

The ordinary source rules and the fixed signs of the affine circuits
all transfer across the real wall. The sign of the moving point on the
secant of flanks 4 and 5 is left free.
-/
namespace E107OneCrossingSeed
open E107ZeroCrossing (Label)
open E107MutationSaturation (Point Signed orient)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open E107OneCrossSources (demandRules)

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false in
check_single_crossing_seed E107OneCrossSources.demandRules as checked

theorem reference_matches : E107OneCrossSources.coords=coords := by decide +kernel

/-- The post drawing may realize either orientation on the swapped
flanks with the moving point. All other turns of the first twenty
labels match the integer reference. -/
def MatchesPost (p : Label → Point) : Prop :=
  ∀ i j k : Label, i.val<20 → j.val<20 → k.val<20 → ambiguous (i,j,k)=false →
      referenceTurn coords i j k≠0 → 0<(referenceTurn coords i j k : ℝ)*orient (p i) (p j) (p k)

theorem rows_of_post_type {p : Label → Point} (same : MatchesPost p) : E107ZeroCrossing.FixedRows demandRules p := by
  intro r hr d hd
  have data := checked.facts.1 _ hr _ hd
  have clear :=  checked.facts.2 _ hr _ hd
  have bounds : d.1.1.val<20 ∧ d.1.2.1.val<20 ∧ d.1.2.2.val<20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  cases bit : d.2
  · simp only [bit,Bool.false_eq_true,if_false] at data
    have negative : (referenceTurn coords d.1.1 d.1.2.1 d.1.2.2 : ℝ)<0 := by exact_mod_cast data
    exact ((mul_pos_iff.mp (same _ _ _ bounds.1 bounds.2.1 bounds.2.2 clear data.ne)).resolve_left
      (fun pos => negative.not_gt pos.1)).2
  · simp only [bit,if_true] at data
    have positive : (0:ℝ)<referenceTurn coords d.1.1 d.1.2.1 d.1.2.2 := by exact_mod_cast data
    exact (mul_pos_iff_of_pos_left positive).mp
      (same _ _ _ bounds.1 bounds.2.1 bounds.2.2 clear data.ne')

theorem above_of_post_type {p : Label → Point} (same : MatchesPost p) : E107ZeroCrossing.Above p := by
  have facts : ∀ r : Label, E107ZeroCrossing.Wing r →
      0<referenceTurn coords (0:Label) 1 r ∧ ambiguous (0,1,r)=false := by decide +kernel
  intro r wr
  obtain ⟨high,clear⟩ := facts r wr
  have realHigh : (0:ℝ)<referenceTurn coords (0:Label) 1 r := by exact_mod_cast high
  exact (mul_pos_iff_of_pos_left realHigh).mp (same 0 1 r (by decide) (by decide) (lt_trans wr.2 (by decide)) clear high.ne')

#print axioms checked
#print axioms reference_matches
#print axioms rows_of_post_type
#print axioms above_of_post_type
end E107OneCrossingSeed
