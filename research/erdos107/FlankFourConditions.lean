import FlankFourData
import OneCrossingWall

/-! # Unordered old input and the protected-flank wall predicate -/
namespace E107FlankFour
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label Wing Extra FixedRows Ordinary Above Below Ordered Witness)
open E107OneCrossing (StationaryCondition PostUnder sort_old reindex old_iff)
open E107FlankAgreement (Clear)
open E107JointInsertion (Rule)

theorem stationary_condition : StationaryCondition (Clear 4) := by
  intro p q same clear z ext
  simpa only [same 0 (by decide),same 1 (by decide),same 4 (by decide),same z (E107OneCrossing.old_fixed ext)] using clear z ext

theorem post_of_ordered {rules : List (Rule 33)}
    (sorted : ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → Ordered p → Clear 4 p → Witness p) :
    PostUnder (Clear 4) rules := by
  intro p given gp hi lo _ clear
  obtain ⟨π,fixes,ordered⟩ := sort_old gp lo
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  have hi' : Above (p ∘ π) := by
    intro r wr
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),fixes r (lt_trans wr.2 (by decide))] using hi r wr
  apply back (sorted _ given' gp' hi' lo' ordered ?_)
  intro z ext
  simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),fixes 4 (by decide)] using clear (π z) ((old_iff fixes z).mpr ext)

open Lean Elab Term
private meta def parseGap : TermElabM Expr := do
  let d := (System.FilePath.mk (←getFileName)).parent.getD "."
  let text ← IO.FS.readFile (d/"flank_four_gap.cnf")
  let .success _ (_,rows) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,text.startPos⟩ | throwError "invalid gap rows"
  return Mathlib.Tactic.Sat.buildConj rows 0 rows.size
elab "flankFourGap%" : term => parseGap
noncomputable def gaps : Sat.Fmla := flankFourGap%
set_option maxRecDepth 120000
set_option maxHeartbeats 0
theorem gap_checked : E107FlankAgreement.gapRows gaps=true := by decide +kernel
theorem grid_checked : E107SingleCrossingInsertion.gridCheck E107FlankFourSources.variables=true := by decide +kernel
#print axioms gap_checked
#print axioms post_of_ordered
end E107FlankFour
