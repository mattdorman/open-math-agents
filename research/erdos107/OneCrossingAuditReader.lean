import OneCrossingSeedAudit

/-! # Checking fixed source rows against the twenty-point template

The rule list records an orientation sign only when all three labels
belong to the seed. Check each sign in the integer drawing and exclude
the ambiguous triple. The uniform interpolation theorem then supplies
the geometric stationary audit.
-/
namespace E107OneCrossingSeed
open Lean Elab Command Meta
open E107JointInsertion (Rule Literal demands)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)

private noncomputable def validSign (d : Literal 33) : Bool :=
  let t := referenceTurn coords d.1.1 d.1.2.1 d.1.2.2
  (if d.2 then decide (0<t) else decide (t<0)) && !ambiguous d.1

private noncomputable def validRule (r : Rule 33) := (demands 20 r).all validSign

/-- Join two checked source-row blocks without evaluating either block again. -/
theorem append_checked_rows {α : Type} {test : α → Bool} {l r : List α}
    (left : l.all test=true) (right : r.all test=true) : (l++r).all test=true := by
  simp only [List.all_append,left,right,Bool.and_self]

private theorem join {l r : List (Rule 33)} (left : l.all validRule=true) (right : r.all validRule=true) :
    (l++r).all validRule=true := append_checked_rows left right

private theorem evaluated {rules : List (Rule 33)} (ok : rules.all validRule=true) :
    TrueRows rules ∧ AvoidsTwins rules := by
  have each (r) (hr : r∈rules) (d) (hd : d∈demands 20 r) := List.all_eq_true.mp (List.all_eq_true.mp ok r hr) d hd
  constructor
  · intro r hr d hd
    have both := (Bool.and_eq_true_iff.mp (each r hr d hd)).1
    cases bit : d.2 <;> simpa only [bit,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq] using both
  · intro r hr d hd
    have omitted : (!ambiguous d.1)=true := (Bool.and_eq_true_iff.mp (each r hr d hd)).2
    cases h : ambiguous d.1 <;> simp_all

private meta partial def verifyNode (node : Expr) : MetaM Expr := do
  let val ← if node.isConst then pure (← getConstInfo node.constName!).value! else pure node
  if val.isConst then return ← verifyNode val
  let claim ← mkEq (← mkAppM ``List.all #[node,mkConst ``validRule]) (toExpr true)
  let proof ← if val.isAppOf ``List.append || val.isAppOf ``HAppend.hAppend then do
    let args := val.getAppArgs
    let left ← verifyNode args[args.size-2]!
    let right ← verifyNode args[args.size-1]!
    mkAppM ``join #[left,right]
  else mkEqRefl (toExpr true)
  let name ← mkAuxDeclName `fixedRowBlock
  addDecl <| .thmDecl {name,levelParams:=[],type:=claim,value:=proof}
  return mkConst name

/-- Check the leaves of an existing rule tree and export the full
stationary interpolation result under the supplied theorem name. -/
elab "check_single_crossing_seed " rules:ident " as " result:ident : command =>
  Command.liftTermElabM do
    let name ← resolveGlobalConstNoOverload rules
    let raw ← verifyNode (mkConst name)
    let theoremName := (←getCurrNamespace) ++ result.getId
    let factsName := theoremName ++ `facts
    let facts ← mkAppM ``evaluated #[raw]
    addDecl <| .thmDecl {name:=factsName,levelParams:=[],type:=(←inferType facts),value:=facts}
    let left ← mkAppM ``And.left #[mkConst factsName]
    let right ← mkAppM ``And.right #[mkConst factsName]
    let proof ← mkAppM ``audit_of_true_rows #[left,right]
    addDecl <| .thmDecl {name:=theoremName,levelParams:=[],type:=(←inferType proof),value:=proof}

#print axioms append_checked_rows
end E107OneCrossingSeed
