import SingleCrossingGlue

/-! # One-crossing refutations with a restricted witness

The Boolean refutation only needs satisfiability of the geometric prefix
when the desired conclusion fails. In particular a certificate whose
cyclic sources omit the moving point may conclude a stationary heptagon. -/
namespace E107SingleCrossingGlue
open E107SingleCrossingCounter (bounded)
open E107SingleCrossingInsertion (gridCheck values UniqueCrossing)
open E107ZeroCrossing (Label Ordinary Above Below)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (actual)
open E107ManyWedgeCertificate (Atoms)

theorem force_any_checked {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matchRows : splitCheck full geometry=true) (grid : gridCheck vars=true)
    (bound : bounded geometry=true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p) (one : UniqueCrossing p)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  exact E107SingleCrossingCounter.excludes bound (proof_from_split matchRows refutation)
    (values vars (actual p)) (E107SingleCrossingInsertion.physical_one
      (E107SingleCrossingInsertion.grid_of_check grid) p gp hi lo one) (source absent)

#print axioms force_any_checked
end E107SingleCrossingGlue
