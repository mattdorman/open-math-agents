import MarkedColumnOrdinaryRows
import AffineCircuitRealization

/-! # The 21,252 physical clauses for crossings with a common old endpoint -/
namespace E107MarkedColumnSources
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered Witness)
open E107SingleCrossingInsertion (values)
open E107NormalizedInsertion (actual)
open E107MutationSaturation (Point)

/-- If no seven uses an old point, the actual orientation assignment
satisfies every geometric clause of the sorted certificate. -/
theorem physical_prefix (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (lo : Below p) (ranked : Ordered p) (absent : ¬Witness p) :
    (values E107MarkedColumnSources.variables (actual p)).satisfies_fmla geometryPrefix :=
  E107AffineCircuit.sorted_prefix ordinary.sources affine_rows affine_checked pins_exact p given gp lo ranked absent

#print axioms physical_prefix
end E107MarkedColumnSources
