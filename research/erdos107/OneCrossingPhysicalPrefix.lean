import OneCrossingAffineRows
import OneCrossingOrdinaryRows

/-! # The actual orientation assignment satisfies all 30,989 physical clauses -/
namespace E107OneCrossSources
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered Witness)
open E107SingleCrossingInsertion (values)
open E107NormalizedInsertion (actual)
open E107MutationSaturation (Point)

/-- Avoiding a heptagon through an old point would satisfy the ordinary
radial/cyclic clauses and the four-point affine clauses simultaneously. -/
theorem physical_prefix (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (lo : Below p) (ranked : Ordered p) (absent : ¬Witness p) :
    (values E107OneCrossSources.variables (actual p)).satisfies_fmla geometryPrefix := by
  have ordinaryGiven : FixedRows ordinary.rules p := fun r hr => given r (List.mem_append_left _ hr)
  have affineGiven : FixedRows affinePins p := fun r hr => given r (List.mem_append_right _ hr)
  have left := E107SingleCrossingInsertion.ordinary_prefix ordinary.sources p ordinaryGiven gp lo ranked absent
  have right := affine_satisfied p affineGiven gp lo ranked
  exact ⟨fun c hc => (List.mem_append.mp hc).elim (left.prop c) (right.prop c)⟩

#print axioms physical_prefix
end E107OneCrossSources
