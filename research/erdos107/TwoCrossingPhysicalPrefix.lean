import TwoCrossingOrdinarySources
import TwoCrossingSourceAudit

/-! # Real satisfaction of the stationary two-crossing physical prefix

On a drawing without an old-containing stationary seven, both the radial
and cyclic block and the affine circuit block hold under the same
physical orientation assignment.
-/
namespace E107TwoCrossSources
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (actual)
open E107SingleCrossingInsertion (values)
open E107SupportedConvexSeven (Witness)

theorem physical_prefix (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (lo : Below p) (ranked : Ordered p) (absent : ¬Witness 19 p) :
    (values ordinary.variables (actual p)).satisfies_fmla geometryPrefix := by
  obtain ⟨original,added⟩ := E107AffineCircuit.fixed_parts pins_exact given
  exact E107AffineCircuit.prefix_of_blocks
    (E107SupportedConvexSeven.ordinary_prefix ordinary.sources 19 ordinary_avoids p original gp lo ranked absent)
    (E107AffineCircuit.block_satisfied (coords:=coords) affine_rows affine_checked p added gp lo ranked)

#print axioms physical_prefix
end E107TwoCrossSources
