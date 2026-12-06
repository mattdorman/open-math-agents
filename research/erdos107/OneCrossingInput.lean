import AffineCircuitRows
import NormalizedInsertionSource
import SingleCrossingInsertion

/-! # Reading the two physical blocks of a one-crossing certificate

Ordinary radial and cyclic rules precede the four-point affine clauses.
The counter has separate clauses in the full DIMACS formula. The geometric
reader takes `geometryCnf` when counter clauses follow. A purely geometric
capsule may instead supply its complete `cnf`.
-/
namespace E107OneCrossReader
open Lean Elab Command Meta
open E107JointInsertion (Rule)
open E107AffineCircuit (Cut)

private structure Blocks where
  ordinary : E107NormalizedInsertion.FileData 33
  cuts : Array (Cut 33)
  clauses : Array (Array Int)

private def label (i : ℕ) : Except String (Fin 33) :=
  if h : i<33 then .ok ⟨i,h⟩ else .error "invalid affine label"

private def circuit : List Nat → Except String (Cut 33)
  | [3,a,b,c,d,s] => do
    unless s<2 do throw "invalid affine sign"
    return ⟨←label a,←label b,←label c,←label d,s==1⟩
  | _ => .error "invalid affine source"

private meta def readBlocks (path : String) : CommandElabM Blocks := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / path)) | throwError "invalid insertion JSON"
  let .ok coords := data.getObjValAs? (Array (List Int)) "points" | throwError "missing coordinates"
  unless coords.size==20 && coords.all (fun p => p.length==2) do throwError "invalid fixed coordinates"
  let .ok input := data.getObjValAs? (Array (List Nat)) "rules" | throwError "missing geometric rules"
  let .ok text := (data.getObjValAs? String "geometryCnf" <|> data.getObjValAs? String "cnf")
    | throwError "missing geometric CNF"
  let .success _ (n,clauses) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,text.startPos⟩ | throwError "invalid geometric DIMACS"
  unless n==4316 && clauses.size==input.size do throwError "geometric DIMACS dimension mismatch"
  let count := (input.toList.takeWhile fun xs => xs.head? != some 3).length
  unless 0 < count do throwError "expected a nonempty ordinary source prefix"
  let .ok rs := (input.extract 0 count).mapM (E107NormalizedInsertion.readRule 33) | throwError "malformed ordinary source"
  let .ok cuts := (input.extract count input.size).mapM circuit | throwError "malformed affine source"
  return ⟨⟨coords.map (fun p => (p[0]!,p[1]!)),rs,clauses.extract 0 count⟩,cuts,clauses.extract count clauses.size⟩

private meta partial def pinTree (ns : Name) (cuts : Array (Cut 33)) (lo hi : Nat) : MetaM Expr := do
  let n := ((ns ++ `fixedAffineBlock).num lo).num hi
  if hi-lo ≤ 32 then
    E107MutationCertificate.addValue n ((cuts.extract lo hi).toList.flatMap (E107AffineCircuit.demandRules 20))
  else
    let mid := lo+(hi-lo)/2
    let l ← pinTree ns cuts lo mid
    let r ← pinTree ns cuts mid hi
    let e ← mkAppM ``List.append #[l,r]
    addDecl <| .defnDecl {name:=n,levelParams:=[],type:=(←inferType e),value:=e,hints:=.regular 0,safety:=.safe}
  return mkConst n

elab "load_one_crossing_data " path:str : command => do
  let d ← readBlocks path.getString
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    E107NormalizedInsertion.emitData (ns ++ `ordinary) 20 d.ordinary
    E107MutationCertificate.addValue (ns ++ `cuts) d.cuts.toList
    let f := if d.clauses.isEmpty then mkApp (mkConst ``List.nil [.zero]) (mkConst ``Sat.Clause)
      else Mathlib.Tactic.Sat.buildConj d.clauses 0 d.clauses.size
    addDecl <| .defnDecl {name:=ns ++ `affineFormula,levelParams:=[],type:=mkConst ``Sat.Fmla,value:=f,hints:=.regular 0,safety:=.safe}
    let p ← pinTree ns d.cuts 0 d.cuts.size
    addDecl <| .defnDecl {name:=ns ++ `affinePins,levelParams:=[],type:=(←inferType p),value:=p,hints:=.regular 0,safety:=.safe}

private meta def checkProjection (path : String) (name : Name) : CommandElabM Unit := do
  let d ← readBlocks path
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    E107NormalizedInsertion.emitChecks (ns ++ `ordinary) 20 d.ordinary (mkConst name)

elab "check_one_crossing_ordinary " path:str : command =>
  checkProjection path.getString ``E107SingleCrossingInsertion.constants

elab "check_one_crossing_ordinary " path:str " using " projection:ident : command => do
  checkProjection path.getString (←resolveGlobalConstNoOverload projection)

#print axioms E107NormalizedInsertion.Inputs.append
end E107OneCrossReader
