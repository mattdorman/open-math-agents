import StationaryOneCrossingPrefixData
import SupportedConvexSeven
import OneCrossingAuditReader
import ZeroCrossingSurvival
import AffineCircuitRealization

/-! # Support and fixed comparisons of the stationary one-crossing refutation -/
open private E107RuleSupport.requested from InsertionRuleSupport

namespace E107StationaryOneCross
open E107JointInsertion (Rule demands turn)
open E107ManyWedgeCertificate (referenceTurn)
open E107MutationSaturation (Point orient Signed)
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered)
open E107NormalizedInsertion (actual decodedFormula)
open E107SingleCrossingInsertion (constants values)
open E107SupportedConvexSeven (Avoids)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

/-- None of the geometric rows or inserted fixed demands mentions the spare position. -/
theorem avoids_mover : demandRules.all (Avoids 19) = true := by decide +kernel
theorem affine_avoids_mover : cuts.all (fun q => q.a != 19 && q.b != 19 && q.c != 19 && q.d != 19) = true := by decide +kernel

theorem ordinary_avoids : ordinary.rules.all (Avoids 19)=true :=
  (Bool.and_eq_true_iff.mp ((List.all_append ..) ▸ avoids_mover)).1

set_option Elab.async false in
check_single_crossing_seed E107StationaryOneCross.demandRules as checked

theorem fixed_from_nineteen {p : Label → Point} (seed : E107ZeroCrossingSeed.MatchesSeed p) :
    FixedRows demandRules p := by
  intro r hr d hd
  have covered := E107RuleSupport.requested (List.mem_filter.mp hd).1
  have omitted (i : Label) (hi : i∈E107RuleSupport.labels r) : i≠19 :=
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp avoids_mover _ hr) i hi)
  have small : d.1.1.val<20 ∧ d.1.2.1.val<20 ∧ d.1.2.2.val<20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  have lt19 (i : Label) (mem : i∈E107RuleSupport.labels r) (h : i.val<20) : i.val<19 := by
    have ne : i.val≠19 := fun eq => omitted i mem (Fin.ext eq)
    omega
  have before := seed _ _ _ (lt19 _ covered.1 small.1) (lt19 _ covered.2.1 small.2.1) (lt19 _ covered.2.2 small.2.2)
  have answer := checked.facts.1 _ hr _ hd
  cases sign : d.2
  · simp only [sign,Bool.false_eq_true,if_false] at answer
    have neg : (referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 : ℝ)<0 := by exact_mod_cast answer
    exact ((mul_pos_iff.mp (before answer.ne)).resolve_left (fun h => neg.not_gt h.1)).2
  · simp only [sign,if_true] at answer
    have pos : (0:ℝ)<referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 := by exact_mod_cast answer
    exact (mul_pos_iff_of_pos_left pos).mp (before answer.ne')

theorem affine_rows : decodedFormula ordinary.variables affineFormula =
    cuts.map (E107AffineCircuit.reduced constants 20) := by rfl

theorem affine_checked : cuts.all (E107AffineCircuit.check 20 coords) = true := by decide +kernel

theorem affine_satisfied (p : Label → Point) (given : FixedRows affinePins p) (gp : Ordinary p)
    (lo : Below p) (ranked : Ordered p) : (values ordinary.variables (actual p)).satisfies_fmla affineFormula := by
  apply E107AffineCircuit.block_satisfied (coords:=coords) affine_rows affine_checked p _ gp lo ranked
  simpa only [pins_exact] using given

#print axioms avoids_mover
#print axioms affine_avoids_mover
#print axioms fixed_from_nineteen
#print axioms affine_satisfied
end E107StationaryOneCross
