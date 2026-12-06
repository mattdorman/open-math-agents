import ZeroCrossingData
import ZeroCrossingWall

/-! # The fixed nineteen-point signature of the zero-crossing certificate

Check every stationary comparison on the integer coordinates. The rule
list is stored as a tree of concatenations. Each leaf has at most 32
rules, so its verification may finish before the next leaf is opened.
-/
namespace E107ZeroCrossingSeed
open Lean Elab Command Meta
open E107JointInsertion (Rule)
open E107ZeroCrossing (Label)
open E107ZeroCrossingSources (coords rules)
open E107ManyWedgeCertificate (referenceTurn)
open E107ManyWedgeWall (audited)

private noncomputable def admissible (r : Rule 33) : Bool :=
  (E107JointInsertion.demands 20 r).all (audited 0 1 19 (referenceTurn coords))

private theorem join {l r : List (Rule 33)} (hl : l.all admissible=true) (hr : r.all admissible=true) :
    (l ++ r).all admissible = true := by simp only [List.all_append,hl,hr,Bool.and_self]

private meta partial def checkNode (node : Expr) : MetaM Expr := do
  let val := (← getConstInfo node.constName!).value!
  if val.isConst then return ← checkNode val
  let claim ← mkEq (←mkAppM ``List.all #[node,mkConst ``admissible]) (toExpr true)
  let proof ← if val.isAppOfArity ``List.append 3 then do
    let args := val.getAppArgs
    let left ← checkNode args[1]!
    let right ← checkNode args[2]!
    mkAppM ``join #[left,right]
  else mkEqRefl (toExpr true)
  let name ← mkAuxDeclName `stationaryBlock
  addDecl <| .thmDecl {name,levelParams:=[],type:=claim,value:=proof}
  return mkConst name

elab "verify_zero_stationary" : command =>
  Command.liftTermElabM do
    let proof ← checkNode (mkConst ``rules)
    let claim ← mkEq (←mkAppM ``List.all #[mkConst ``rules,mkConst ``admissible]) (toExpr true)
    addDecl <| .thmDecl {name := (←getCurrNamespace) ++ `stationaryData,levelParams:=[],type:=claim,value:=proof}

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false in
verify_zero_stationary

theorem checked : E107ManyWedgeWall.Audit (0:Label) 1 19 (referenceTurn coords) 20 rules := stationaryData

/-- Every demanded turn at the moving point avoids the secant of the swapped rays. -/
theorem avoids_twins {r : Rule 33} (hr : r∈rules) {d : E107JointInsertion.Literal 33}
    (hd : d∈E107JointInsertion.demands 20 r) :
    ¬E107ManyWedgeWall.CyclicMatch d.1 4 5 19 ∧ ¬E107ManyWedgeWall.CyclicMatch d.1 5 4 19 := by
  constructor <;> apply E107ManyWedgeWall.omits_straddling_secant checked <;> first
    | exact hr
    | exact hd
    | decide +kernel

#print axioms checked
#print axioms avoids_twins
end E107ZeroCrossingSeed
