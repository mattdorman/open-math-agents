import OneCrossingInput

/-! # Four independent checks of one balanced geometric source

The data reader has already made a balanced formula and named every rule
block down to 32 rows. A worker checks its existing subtree. The final
command combines the four checked theorems and verifies the type against
the original formula and rules. Inputs of at most 65 rows use the first
worker alone since one half can already be a leaf. -/
open private E107NormalizedInsertion.blocks E107NormalizedInsertion.joinBlocks from NormalizedInsertionSource

namespace E107OrdinarySourceQuarters
open Lean Elab Command Meta
open E107JointInsertion (Rule)
open E107ManyWedgeCertificate (Atoms)
open E107NormalizedInsertion (Inputs Substitution)

private theorem empty {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ × ℤ))
    (vars : Atoms N) (σ : Substitution N) : Inputs base coords vars σ [] ([] : List (Rule N)) :=
  ⟨rfl,rfl⟩

private partial def rows (f : Expr) : Nat :=
  if f.isAppOf ``Sat.Fmla.and then rows f.appFn!.appArg! + rows f.appArg! else 1

private def names := #[`quarterOne, `quarterTwo, `quarterThree, `quarterFour]

private meta def aliasProof (name : Name) (proof : Expr) : MetaM Unit := do
  let args := (←inferType proof).getAppArgs
  -- A public quarter statement names its formula, including on fresh import.
  let formula := name ++ `formula
  addDecl <| .defnDecl {
    name:=formula, levelParams:=[], type:=mkConst ``Sat.Fmla,
    value:=args[6]!, hints:=.regular 0, safety:=.safe}
  let prop := mkAppN (mkConst ``Inputs) (args.set! 6 (mkConst formula))
  addDecl <| .thmDecl {name,levelParams:=[],type:=prop,value:=proof}

private meta def checkQuarter (q base : Nat) (projection : Name) : CommandElabM Unit := do
  unless q<4 do throwError "expected a quarter number below four"
  let ns := (←getCurrNamespace) ++ `ordinary
  Command.liftTermElabM do
    let f := (←getConstInfo (ns ++ `formula)).value!
    let n := rows f
    let xyz := mkConst (ns ++ `coords)
    let vars := mkConst (ns ++ `variables)
    let σ := mkConst projection
    let nz ← synthInstance (←mkAppM ``NeZero #[toExpr (33:Nat)])
    let name := ns ++ names[q]!
    if n≤65 then
      if q=0 then
        let (_,proof) ← E107NormalizedInsertion.blocks ns 33 base nz xyz vars σ 0 n f
        aliasProof name proof
      else
        aliasProof name (mkAppN (mkConst ``empty) #[toExpr (33:Nat),nz,toExpr base,xyz,vars,σ])
    else
      let half := n/2
      let (lo,hi,branch) := if q<2 then (0,half,f.appFn!.appArg!) else (half,n,f.appArg!)
      let mid := lo+(hi-lo)/2
      let (start,stop,subtree) := if q%2=0 then (lo,mid,branch.appFn!.appArg!) else (mid,hi,branch.appArg!)
      let (_,proof) ← E107NormalizedInsertion.blocks ns 33 base nz xyz vars σ start stop subtree
      aliasProof name proof

/-- Check a quarter using the standard mixed-sign data and twenty fixed labels. -/
elab "check_ordinary_quarter " q:num : command =>
  checkQuarter q.getNat 20 ``E107SingleCrossingInsertion.constants

/-- Select which triples enter the geometric source rows, and how their signs are projected. -/
elab "check_ordinary_quarter " q:num " at " base:num " using " projection:ident : command => do
  checkQuarter q.getNat base.getNat (←resolveGlobalConstNoOverload projection)

private meta def joinProofs (left right : Expr) : MetaM Expr := do
  let args := (←inferType left).getAppArgs
  let other := (←inferType right).getAppArgs
  return mkAppN (mkConst ``E107NormalizedInsertion.joinBlocks)
    (args.extract 0 6 ++ #[args[6]!,other[6]!,args[7]!,other[7]!,left,right])

/-- Export the same ordinary.sources proposition as the serial checker
without revisiting any checked leaf. -/
elab "join_ordinary_quarters" : command => do
  let ns := (←getCurrNamespace) ++ `ordinary
  Command.liftTermElabM do
    let f := mkConst (ns ++ `formula)
    let n := rows (←getConstInfo f.constName!).value!
    let quarters := names.map fun key => mkConst (ns ++ key)
    let proof ← if n≤65 then pure quarters[0]! else do
      joinProofs (←joinProofs quarters[0]! quarters[1]!) (←joinProofs quarters[2]! quarters[3]!)
    let args := (←inferType quarters[0]!).getAppArgs
    let type := mkAppN (mkConst ``Inputs) (args.extract 0 6 ++ #[f,mkConst (ns ++ `rules)])
    addDecl <| .thmDecl {name:=ns ++ `sources,levelParams:=[],type,value:=proof}

#print axioms E107NormalizedInsertion.Inputs.append
end E107OrdinarySourceQuarters
