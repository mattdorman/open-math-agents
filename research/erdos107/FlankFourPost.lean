import FlankFourConditions
import FlankFourSources
import FlankFourRefutation

/-! # Arbitrary crossings away from one flank in the complete 33-label wall -/
namespace E107FlankFour
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered Witness)
open E107FlankAgreement (Clear)
open E107FlankFourSources (rules)
open E107OneCrossing (PostUnder)
open E107MutationSaturation (Point)
open E107SingleCrossingGlue (numbers numbers_injective)
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem same_rows : numbers E107FlankFourRefutation.formula =
    numbers E107FlankFourSources.formula ++ numbers gaps := by decide +kernel

theorem sorted_post (p : Label → Point) (given : FixedRows rules p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (ordered : Ordered p) (clear : Clear 4 p) : Witness p := by
  have same : E107FlankFourRefutation.formula = E107FlankFourSources.formula.and gaps :=
    numbers_injective (same_rows.trans (@List.map_append Sat.Clause (List ℤ)
      (fun c => (c : List Sat.Literal).map E107SingleCrossingGlue.dimacsNumber) E107FlankFourSources.formula gaps).symm)
  exact E107FlankAgreement.force (by decide : E107ZeroCrossing.Wing 4) E107FlankFourSources.sources
    grid_checked gap_checked (same ▸ E107FlankFourRefutation.certificate) p given gp hi lo ordered clear

theorem post : PostUnder (Clear 4) rules := post_of_ordered sorted_post
#print axioms post
end E107FlankFour
