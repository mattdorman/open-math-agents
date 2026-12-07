import DeletedRankedMatch
import DeletedRankedRows
import DeletedRankedAudit
import DeletedFlankTransport

/-! # Forcing a single heptagon omitting both unused labels -/
namespace E107DeletedRanked

theorem ordered_post : E107DeletedFlank.OrderedBound 2 := by
  intro p order gp hi lo sorted few
  apply E107MaskedTwoCrossing.force_any_checked (vars:=ordinary.variables) all_rows_match crossing_grid bounded
    E107DeletedRankedRefutation.certificate p gp hi lo few
  exact E107DeletedSupport.physical_prefix ordinary.sources regular_support affine_rows affine_checked pins_exact
    p (fixed_from_eighteen order) gp lo sorted (E107SingleCrossingInsertion.compatible p lo sorted)

#print axioms ordered_post
end E107DeletedRanked
