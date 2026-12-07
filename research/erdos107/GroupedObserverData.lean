import OneCrossingInput

/-! # Geometric clauses for a bound on distinct crossing observers

The capsule records ordinary radial and cyclic rules, affine-circuit rules,
and the encoded limit on the number of opposite-side endpoints. -/
namespace E107ObserverSources
open Lean Elab Term
open E107NormalizedInsertion (decodedFormula)
open E107SingleCrossingInsertion (constants)
set_option maxHeartbeats 0
set_option maxRecDepth 160000

private meta def readLimit (path : String) : TermElabM Nat := do
  let folder := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok json := Json.parse (←IO.FS.readFile (folder / path)) | throwError "invalid observer certificate"
  let .ok bound := json.getObjValAs? Nat "observerLimit" | throwError "missing natural observerLimit"
  return bound

elab "groupedObserverLimit% " path:str : term => return toExpr (←readLimit path.getString)

def limit : ℕ := groupedObserverLimit% "grouped_observers.json"

set_option Elab.async false in
load_one_crossing_data "grouped_observers.json"

noncomputable abbrev coords := ordinary.coords
noncomputable abbrev «variables» := ordinary.variables
noncomputable def demandRules := ordinary.rules ++ affinePins
noncomputable def geometryPrefix := ordinary.formula.and affineFormula

theorem pins_exact : cuts.flatMap (E107AffineCircuit.demandRules 20) = affinePins := by rfl

theorem affine_rows : decodedFormula E107ObserverSources.variables affineFormula =
    cuts.map (E107AffineCircuit.reduced constants 20) := by rfl

theorem affine_checked : cuts.all (E107AffineCircuit.check 20 coords)=true := by decide +kernel

#print axioms pins_exact
#print axioms affine_rows
#print axioms affine_checked
end E107ObserverSources
