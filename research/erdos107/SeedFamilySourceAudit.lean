import SeedFamilySourceData
import SeedFamilyMasks
import StationaryInsertionSource
import OneCrossingAuditReader

/-! # Fixed orientation demands shared by the stationary seed family

The finite audit checks the signed determinant of every ordinary demand and
affine pin against the integer reference. It also checks that each of these
turns avoids the omitted family triangles, in every ordering of its labels.
-/
open private E107NormalizedInsertion.fastRequests E107NormalizedInsertion.fastRequests_eq from FastNormalizedRows
open private E107OneCrossingSeed.validSign E107OneCrossingSeed.validRule E107OneCrossingSeed.evaluated from OneCrossingAuditReader

namespace E107SeedFamilySources
open Lean Elab Command Meta
open E107JointInsertion (Rule Literal demands)
open E107ZeroCrossing (Label)
open E107NormalizedInsertion (decodedFormula)
open E107SingleCrossingInsertion (constants gridCheck)
open E107SingleCrossingCounter (bounded)
open E107SupportedConvexSeven (Avoids)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem reference_matches : ordinary.coords = E107ZeroCrossingSources.coords := by decide +kernel
theorem avoids_mover : demandRules.all (Avoids 19) = true := by decide +kernel
theorem affine_avoids_mover :
    cuts.all (fun q => q.a != 19 && q.b != 19 && q.c != 19 && q.d != 19) = true := by decide +kernel

theorem ordinary_avoids : ordinary.rules.all (Avoids 19) = true :=
  (Bool.and_eq_true_iff.mp ((List.all_append ..) ▸ avoids_mover)).1

private noncomputable def accepted (r : Rule 33) : Bool :=
  ((E107NormalizedInsertion.fastRequests r).filter fun d => !E107JointInsertion.unknown 20 d.1).all
    fun d => E107OneCrossingSeed.validSign d && !(E107SeedFamily.omitted d.1)

/-- Compute one small leaf at a time and join the results on the existing
rule tree, so the entire list does not have to reduce in a single proof. -/
private meta partial def checkNode (node : Expr) : MetaM Expr := do
  let val ← if node.isConst then pure (←getConstInfo node.constName!).value! else pure node
  if val.isConst then return ← checkNode val
  let claim ← mkEq (←mkAppM ``List.all #[node,mkConst ``accepted]) (toExpr true)
  let pf ← if val.isAppOf ``List.append || val.isAppOf ``HAppend.hAppend then do
    let args := val.getAppArgs
    let l ← checkNode args[args.size-2]!
    let r ← checkNode args[args.size-1]!
    mkAppM ``E107OneCrossingSeed.append_checked_rows #[l,r]
  else mkEqRefl (toExpr true)
  let name ← mkAuxDeclName `familyTurnBlock
  addDecl <| .thmDecl {name,levelParams:=[],type:=claim,value:=pf}
  return mkConst name

elab "check_family_turns" : command => Command.liftTermElabM do
  let pf ← checkNode (mkConst ``demandRules)
  let claim ← mkEq (←mkAppM ``List.all #[mkConst ``demandRules,mkConst ``accepted]) (toExpr true)
  addDecl <| .thmDecl {name:=(←getCurrNamespace) ++ `sourceTurns,levelParams:=[],type:=claim,value:=pf}

set_option Elab.async false in
check_family_turns

private theorem tested {r : Rule 33} (hr : r∈demandRules) {d : Literal 33} (hd : d∈demands 20 r) :
    E107OneCrossingSeed.validSign d=true ∧ E107SeedFamily.omitted d.1=false := by
  have all := List.all_eq_true.mp sourceTurns _ hr
  simp only [accepted,E107NormalizedInsertion.fastRequests_eq] at all
  obtain ⟨sign,unused⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all d hd)
  exact ⟨sign,by simpa using unused⟩

theorem checked_seed.facts : E107OneCrossingSeed.TrueRows demandRules ∧ E107OneCrossingSeed.AvoidsTwins demandRules := by
  apply E107OneCrossingSeed.evaluated
  apply List.all_eq_true.mpr
  intro r hr
  change (demands 20 r).all E107OneCrossingSeed.validSign = true
  exact List.all_eq_true.mpr fun _ hd => (tested hr hd).1

theorem checked_seed : E107ManyWedgeWall.Audit (0:Label) 1 19
    (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 demandRules :=
  E107OneCrossingSeed.audit_of_true_rows checked_seed.facts.1 checked_seed.facts.2

theorem unused {r : Rule 33} (hr : r∈demandRules) {d : Literal 33} (hd : d∈demands 20 r) :
    E107SeedFamily.omitted d.1=false := (tested hr hd).2

theorem affine_rows : decodedFormula ordinary.variables affineFormula = cuts.map (E107AffineCircuit.reduced constants 20) := by rfl
theorem affine_checked : cuts.all (E107AffineCircuit.check 20 ordinary.coords) = true := by decide +kernel

theorem crossing_grid : gridCheck ordinary.variables = true := by decide +kernel
theorem prefix_bounded : bounded geometryPrefix = true := by decide +kernel

#print axioms reference_matches
#print axioms avoids_mover
#print axioms affine_avoids_mover
#print axioms checked_seed.facts
#print axioms checked_seed
#print axioms unused
#print axioms affine_rows
#print axioms affine_checked
#print axioms crossing_grid
#print axioms prefix_bounded
end E107SeedFamilySources
