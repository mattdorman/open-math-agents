import SupportedConvexSeven
import OneCrossingSeedAudit
import ZeroCrossingSurvival
import AffineCircuitRealization

/-! # Reusable physical interpretation of a stationary insertion capsule

A source on 33 labels can describe a stationary heptagon on 32 points
when its ordinary rules omit the spare label. Matching the nineteen
stationary seed labels supplies all retained fixed demands if those
demands have the audited reference signs and also omit the spare label.
Neither statement depends on the choice of crossing counter.
-/
open private E107RuleSupport.requested from InsertionRuleSupport

namespace E107StationaryInsertionSource
open E107JointInsertion (Rule)
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered)
open E107SupportedConvexSeven (Avoids Witness)
open E107ManyWedgeCertificate (Atoms referenceTurn)
open E107NormalizedInsertion (Inputs decodedFormula actual)
open E107SingleCrossingInsertion (constants values)

/-- Any list of true seed demands omitting label 19 transfers from the
order type of the nineteen stationary seed points. -/
theorem fixed_from_seed {rules : List (Rule 33)} (valid : E107OneCrossingSeed.TrueRows rules)
    (omits : rules.all (Avoids 19) = true) {p : Label → Point}
    (matching : E107ZeroCrossingSeed.MatchesSeed p) : FixedRows rules p := by
  intro r hr d hd
  have used := E107RuleSupport.requested (List.mem_filter.mp hd).1
  have small : d.1.1.val < 20 ∧ d.1.2.1.val < 20 ∧ d.1.2.2.val < 20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  have stationary (i : Label) (mem : i ∈ E107RuleSupport.labels r) (lt : i.val < 20) : i.val < 19 := by
    have ne : i ≠ 19 := bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp omits _ hr) i mem)
    have different : i.val ≠ 19 := fun eq => ne (Fin.ext eq)
    omega
  have same := matching _ _ _ (stationary _ used.1 small.1) (stationary _ used.2.1 small.2.1)
    (stationary _ used.2.2 small.2.2)
  have truth := valid r hr d hd
  cases bit : d.2
  · simp only [bit,Bool.false_eq_true,if_false] at truth
    have neg : (referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 : ℝ) < 0 := by exact_mod_cast truth
    exact ((mul_pos_iff.mp (same truth.ne)).resolve_left (fun both => neg.not_gt both.1)).2
  · simp only [bit,if_true] at truth
    have pos : (0:ℝ) < referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 := by exact_mod_cast truth
    exact (mul_pos_iff_of_pos_left pos).mp (same truth.ne')

/-- A drawing avoiding the prescribed stationary witness satisfies both
ordinary geometric rows and affine circuit rows at its actual signs. -/
theorem physical_prefix {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {ordinary affine : Sat.Fmla}
    {rules pins : List (Rule 33)} {cuts : List (E107AffineCircuit.Cut 33)}
    (source : Inputs 20 coords vars constants ordinary rules)
    (safe : rules.all (Avoids 19) = true)
    (rows : decodedFormula vars affine = cuts.map (E107AffineCircuit.reduced constants 20))
    (checked : cuts.all (E107AffineCircuit.check 20 coords) = true)
    (pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = pins)
    (p : Label → Point) (given : FixedRows (rules ++ pins) p) (gp : Ordinary p) (lo : Below p)
    (ordered : Ordered p) (absent : ¬Witness 19 p) : (values vars (actual p)).satisfies_fmla (ordinary.and affine) := by
  obtain ⟨original,added⟩ := E107AffineCircuit.fixed_parts pins_exact given
  exact E107AffineCircuit.prefix_of_blocks
    (E107SupportedConvexSeven.ordinary_prefix source 19 safe p original gp lo ordered absent)
    (E107AffineCircuit.block_satisfied rows checked p added gp lo ordered)

#print axioms fixed_from_seed
#print axioms physical_prefix
end E107StationaryInsertionSource
