import MarkedColumnSources
import SingleObserverLayout

/-! # A convex heptagon with all crossings at one observer

For the checked seed-sign chamber the thirteen opposite points may
have at most one observer whose segments cross the anchor chord.
That observer may have multiple crossed flank segments. -/
namespace E107SingleObserverResult
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered Witness)
open E107MutationSaturation (Point)
open E107SingleObserverCounter (UniqueActiveOld)
open E107MarkedColumnSources (geometryPrefix demandRules)

theorem ordered_post (p : Label → Point) (given : FixedRows demandRules p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (ranked : Ordered p) (one : UniqueActiveOld p) : Witness p :=
  E107SingleObserverCounter.force_any_checked (vars := E107MarkedColumnSources.variables)
    all_rows_match crossing_grid prefix_bounded E107SingleObserverCertificate.certificate
    p gp hi lo one (E107MarkedColumnSources.physical_prefix p given gp lo ranked)

#print axioms ordered_post
end E107SingleObserverResult
