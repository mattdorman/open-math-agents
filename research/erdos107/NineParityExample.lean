import NineParityPhysical

/-! # A fully decoded nine-point rejection in the one-observer avoidance table

Only one of the 35 different factor triples lies in the fixed seed.
The ordinary clause has 34 literals. The parity block uses nine new
variables after the 4,316 physical atoms and thirteen old-point markers.
-/

namespace E107NineParityExample
open Lean Elab Term
open E107NineParity E107NineParityPhysical
open E107ManyWedgeCertificate (atomTable inputTriples Atoms)
open E107ZeroCrossing (Label Ordinary Below Ordered)
open E107MutationSaturation (Point)
open E107ZeroCrossingSeed (MatchesSeed)
open E107SingleCrossingInsertion (values)
open E107NormalizedInsertion (actual)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private meta def input : TermElabM (Array Nat × Array (Array Int) × Nat × List Int × List (List Int)) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok data := Json.parse (← IO.FS.readFile (dir/"nine_parity_example.json")) | throwError "invalid parity example"
  let .ok nine := data.getObjValAs? (Array Nat) "minor" | throwError "missing minor"
  let .ok views := data.getObjValAs? (Array (Array Int)) "views" | throwError "missing projection"
  let .ok bits := data.getObjValAs? Nat "mask" | throwError "missing factor assignments"
  let .ok ordinary := data.getObjValAs? (List Int) "ordinaryClause" | throwError "missing ordinary clause"
  let .ok packed := data.getObjValAs? (List (List Int)) "parityGadget" | throwError "missing parity block"
  unless nine.size=9 && nine.all (fun i => i < 33 && i != 19) && views.size=9 && views.all (fun a => a.size=4) do
    throwError "invalid dimensions or spare label"
  return (nine,views,bits,ordinary,packed)

elab "nineParityData%" : term => return toExpr (←input)
private def data : Array Nat × Array (Array Int) × Nat × List Int × List (List Int) := nineParityData%
elab "nineParityVars%" : term => return toExpr (atomTable (inputTriples 33 20))

def vars : Atoms 33 := nineParityVars%
private def view (i : Int) : View :=
  if i.natAbs=1000000 then .constant (i>0) else .atom (i.natAbs-1) (i>0)

def exampleSource : Source :=
  ⟨fun i => ⟨data.1[i.val]!%33,by omega⟩,fun r j => view ((data.2.1[r.val]!)[j.val]!)⟩
def observed (r : Fin 9) (j : Fin 4) : Bool := data.2.2.1.testBit (4*r.val+j.val)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem exact_projection : checked vars exampleSource=true := by decide +kernel

theorem observed_parities : ∀ r, parity (observed r)=forbiddenBit r := by decide +kernel

theorem exact_input :
    E107SingleCrossingGlue.numbers (stopped exampleSource.views observed)=[data.2.2.2.1] ∧
    E107SingleCrossingGlue.numbers (block 4329 exampleSource.views)=data.2.2.2.2 := by decide +kernel

/-- The 34-literal projected source is valid in real general-position
drawings with the nineteen seed orientations and sorted old points. -/
theorem ordinary_valid (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p)
    (ranked : Ordered p) : (values vars (actual p)).satisfies_fmla (stopped exampleSource.views observed) :=
  ordinary_clause exact_projection observed observed_parities p seed gp lo ranked

theorem excluded (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p)
    (ranked : Ordered p) : ¬∀r j, (exampleSource.views r j).eval (values vars (actual p))=observed r j := by
  intro equal
  have signs := (source_values exact_projection p seed gp lo ranked).2
  obtain ⟨r,fails⟩ := real_disagreement (p ∘ exampleSource.labels) _ signs
  exact fails ((congrArg parity (funext (equal r))).trans (observed_parities r))

#print axioms exact_projection
#print axioms observed_parities
#print axioms exact_input
#print axioms ordinary_valid
#print axioms excluded
end E107NineParityExample
