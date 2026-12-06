import TwoCrossingSourceData
import OneCrossingAuditReader
import SupportedConvexSeven
import ZeroCrossingSurvival
import AffineCircuitRealization

/-! # Stationary support and fixed turns of the two-crossing source

Each fixed sign is audited against the same integer seed used in the
nineteen-label matching predicate. All ordinary sources and all affine
circuits omit label 19. This ties the physical rows to the stationary
configuration independently of any choice of spare point.
-/
open private E107RuleSupport.requested from InsertionRuleSupport

namespace E107TwoCrossSources
open E107ZeroCrossing (Label FixedRows)
open E107ManyWedgeCertificate (referenceTurn)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (decodedFormula)
open E107SingleCrossingInsertion (constants gridCheck)
open E107SingleCrossingCounter (bounded)
open E107SupportedConvexSeven (Avoids)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem reference_matches : coords = E107ZeroCrossingSources.coords := by decide +kernel
theorem avoids_mover : demandRules.all (Avoids 19) = true := by decide +kernel
theorem affine_avoids_mover :
    cuts.all (fun q => q.a != 19 && q.b != 19 && q.c != 19 && q.d != 19) = true := by decide +kernel

theorem ordinary_avoids : ordinary.rules.all (Avoids 19) = true :=
  (Bool.and_eq_true_iff.mp ((List.all_append ..) ▸ avoids_mover)).1

set_option Elab.async false in
check_single_crossing_seed E107TwoCrossSources.demandRules as checked_seed

/-- Matching only the first nineteen positions establishes all fixed demands. -/
theorem fixed_from_seed {p : Label → Point} (seed : E107ZeroCrossingSeed.MatchesSeed p) :
    FixedRows demandRules p := by
  intro r hr d hd
  have used := E107RuleSupport.requested (List.mem_filter.mp hd).1
  have small : d.1.1.val < 20 ∧ d.1.2.1.val < 20 ∧ d.1.2.2.val < 20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  have stationary (i : Label) (mem : i ∈ E107RuleSupport.labels r) (lt : i.val < 20) : i.val < 19 := by
    have ne : i ≠ 19 := bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp avoids_mover _ hr) i mem)
    have different : i.val ≠ 19 := fun eq => ne (Fin.ext eq)
    omega
  have same := seed _ _ _ (stationary _ used.1 small.1) (stationary _ used.2.1 small.2.1)
    (stationary _ used.2.2 small.2.2)
  have truth := checked_seed.facts.1 _ hr _ hd
  cases bit : d.2
  · simp only [bit,Bool.false_eq_true,if_false] at truth
    have neg : (referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 : ℝ) < 0 := by exact_mod_cast truth
    exact ((mul_pos_iff.mp (same truth.ne)).resolve_left (fun both => neg.not_gt both.1)).2
  · simp only [bit,if_true] at truth
    have pos : (0:ℝ) < referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 := by exact_mod_cast truth
    exact (mul_pos_iff_of_pos_left pos).mp (same truth.ne')

/-- Affine rows correspond in literal order to the decoded circuit list. -/
theorem affine_rows : decodedFormula ordinary.variables affineFormula = cuts.map (E107AffineCircuit.reduced constants 20) := by rfl
theorem affine_checked : cuts.all (E107AffineCircuit.check 20 coords) = true := by decide +kernel

theorem crossing_grid : gridCheck ordinary.variables = true := by decide +kernel
theorem prefix_bounded : bounded geometryPrefix = true := by decide +kernel

#print axioms reference_matches
#print axioms avoids_mover
#print axioms affine_avoids_mover
#print axioms fixed_from_seed
#print axioms affine_rows
#print axioms affine_checked
#print axioms crossing_grid
#print axioms prefix_bounded
end E107TwoCrossSources
