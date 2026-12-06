import SingleCrossingGlue

/-! # Exact comparison of geometric and numerical clause trees

The source reader may group ordinary rules separately from affine rules,
while the numerical verifier balances the entire input. A comparison of
complete signed DIMACS rows transports the proof across this regrouping. -/
namespace E107InsertionFormulaMatch
open E107SingleCrossingGlue (numbers numbers_injective)

def sameRows (full geometry : Sat.Fmla) : Bool := decide (numbers full = numbers geometry)

theorem refutation_from_match {full geometry : Sat.Fmla} (matchRows : sameRows full geometry=true)
    (refutation : full.proof Sat.Clause.nil) : geometry.proof Sat.Clause.nil :=
  numbers_injective (of_decide_eq_true matchRows) ▸ refutation

theorem force_from_match {conclusion : Prop} {full geometry : Sat.Fmla} {v : Sat.Valuation}
    (matchRows : sameRows full geometry=true) (refutation : full.proof Sat.Clause.nil)
    (source : ¬conclusion → v.satisfies_fmla geometry) : conclusion := by
  by_contra absent
  exact refutation_from_match matchRows refutation v (source absent)

#print axioms refutation_from_match
#print axioms force_from_match
end E107InsertionFormulaMatch
