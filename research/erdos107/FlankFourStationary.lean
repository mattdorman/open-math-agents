import FlankFourSources
import OneCrossingSeedAudit

/-! # Matching every fixed demand to the stationary nineteen-point seed -/
namespace E107FlankFour
open Lean Elab Command Meta
open E107JointInsertion (Rule)
open E107OneCrossingSeed (ambiguous TrueRows AvoidsTwins)
open E107FlankFourSources (rules sources)
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

private noncomputable def avoids (r : Rule 33) : Bool := (E107JointInsertion.demands 20 r).all fun d => !ambiguous d.1
private theorem joined {l r : List (Rule 33)} (hl : l.all avoids=true) (hr : r.all avoids=true) :
    (l++r).all avoids=true := by simp only [List.all_append,hl,hr,Bool.and_self]
private meta partial def auditNode (node : Expr) : MetaM Expr := do
  let val := (←getConstInfo node.constName!).value!
  if val.isConst then return ←auditNode val
  let claim ← mkEq (←mkAppM ``List.all #[node,mkConst ``avoids]) (toExpr true)
  let proof ← if val.isAppOfArity ``List.append 3 then do
    let args := val.getAppArgs
    let left ← auditNode args[1]!
    let right ← auditNode args[2]!
    mkAppM ``joined #[left,right]
  else mkEqRefl (toExpr true)
  let name ← mkAuxDeclName `flankFourBlock
  addDecl <| .thmDecl {name,levelParams:=[],type:=claim,value:=proof}
  return mkConst name
elab "verify_flank_four_support" : command =>
  Command.liftTermElabM do
    let proof ← auditNode (mkConst ``rules)
    let claim ← mkEq (←mkAppM ``List.all #[mkConst ``rules,mkConst ``avoids]) (toExpr true)
    addDecl <| .thmDecl {name := (←getCurrNamespace) ++ `noTwinData,levelParams:=[],type:=claim,value:=proof}
verify_flank_four_support

theorem no_twins : AvoidsTwins rules := by
  intro r hr d hd
  have h := List.all_eq_true.mp (List.all_eq_true.mp noTwinData r hr) d hd
  simpa only [Bool.not_eq_true'] using h

theorem true_rows : TrueRows rules := by
  intro r hr d hd
  have cmp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sources.checked _ hr)).2 d hd
  rw [show E107ZeroCrossingSources.coords=E107FlankFourSources.coords from rfl]
  cases bit : d.2 <;> simpa only [E107ManyWedgeCertificate.correct,bit,Bool.false_eq_true,if_false,if_true,
    decide_eq_true_eq] using cmp

theorem wall_rows : E107ManyWedgeWall.Audit (0:E107ZeroCrossing.Label) 1 19
    (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 rules :=
  E107OneCrossingSeed.audit_of_true_rows true_rows no_twins
#print axioms wall_rows
end E107FlankFour
