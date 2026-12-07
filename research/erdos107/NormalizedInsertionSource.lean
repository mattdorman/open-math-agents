import FastNormalizedRows

/-! # Reading and checking normalized geometric source clauses

Source verification is independent of the empty-clause proof. Each leaf
of the comparison has at most 32 geometric rules, so intermediate reductions
from one block can be released before the next is checked.
-/
namespace E107NormalizedInsertion
open Lean Elab Command Meta
open E107JointInsertion (Triple Rule)
open E107ManyWedgeCertificate (Atoms decode validInput)

private theorem checkedBlock {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ×ℤ))
    (vars : Atoms N) (σ : Substitution N) (f : Sat.Fmla) (rules : List (Rule N))
    (same : decodedFormula vars f = rules.map (fastRow σ base))
    (good : rules.all (fastCheck base coords) = true) : Inputs base coords vars σ f rules := by
  refine ⟨?_,?_⟩
  · rw [show fastRow σ base = reducedRow σ base from funext (fastRow_eq σ base)] at same
    exact same
  · rw [show fastCheck base coords = validInput base coords from funext (fastCheck_eq base coords)] at good
    exact good

private theorem joinBlocks {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ×ℤ))
    (vars : Atoms N) (σ : Substitution N) (f g : Sat.Fmla) (r s : List (Rule N))
    (left : Inputs base coords vars σ f r) (right : Inputs base coords vars σ g s) :
    Inputs base coords vars σ (f.and g) (r ++ s) := by
  constructor
  · calc
      decodedFormula vars (f.and g) = decodedFormula vars f ++ decodedFormula vars g :=
        @List.map_append Sat.Clause _ (fun c => (c : List Sat.Literal).map (fun x => Image.literal (decode vars x))) f g
      _ = r.map (reducedRow σ base) ++ s.map (reducedRow σ base) := congrArg₂ List.append left.rows right.rows
      _ = _ := (@List.map_append _ _ (reducedRow σ base) r s).symm
  · simp only [List.all_append, left.checked, right.checked, Bool.and_self]

/-- Join two verified consecutive ranges in the balanced source formula. -/
theorem Inputs.append {N : ℕ} [NeZero N] {base : ℕ} {coords : Array (ℤ×ℤ)}
    {vars : Atoms N} {σ : Substitution N} {f g : Sat.Fmla} {r s : List (Rule N)}
    (left : Inputs base coords vars σ f r) (right : Inputs base coords vars σ g s) :
    Inputs base coords vars σ (f.and g) (r ++ s) := joinBlocks base coords vars σ f g r s left right

private meta partial def blocks (ns : Name) (N base : Nat) (nz coords vars σ : Expr)
    (lo hi : Nat) (f : Expr) : MetaM (Expr × Expr) := do
  let args := #[toExpr N, nz, toExpr base, coords, vars, σ]
  let batch := ((ns ++ `sourceBlock).num lo).num hi
  let rname := batch ++ `rules
  let pname := batch ++ `checked
  let rdata := mkConst rname
  let prop := mkAppN (mkConst ``Inputs) (args ++ #[f,rdata])
  if hi-lo ≤ 32 then
    let decoded := mkAppN (mkConst ``decodedFormula) #[toExpr N,nz,vars,f]
    let proof := mkAppN (mkConst ``checkedBlock) (args ++ #[f,rdata,←mkEqRefl decoded,←mkEqRefl (toExpr true)])
    addDecl <| .thmDecl {name:=pname,levelParams:=[],type:=prop,value:=proof}
  else
    let mid := lo+(hi-lo)/2
    let l := f.appFn!.appArg!
    let r := f.appArg!
    let (ls,lp) ← blocks ns N base nz coords vars σ lo mid l
    let (rs,rp) ← blocks ns N base nz coords vars σ mid hi r
    let proof := mkAppN (mkConst ``joinBlocks) (args ++ #[l,r,ls,rs,lp,rp])
    addDecl <| .thmDecl {name:=pname,levelParams:=[],type:=prop,value:=proof}
  return (rdata,mkConst pname)

private def label (N i : Nat) : Except String (Fin N) :=
  if h : i<N then .ok ⟨i,h⟩ else .error s!"label {i} outside Fin {N}"

def readRule (N : Nat) : List Nat → Except String (Rule N)
  | [0,o,a,b,c,d,mask] => do
    unless mask < 64 do throw "invalid radial mask"
    return .radial (←label N o) (←label N a) (←label N b) (←label N c) (←label N d) mask
  | [1,a,b,c,d,e,f,g] => do
    return .cyclic (←label N a,←label N b,←label N c,←label N d,←label N e,←label N f,←label N g)
  | [2,a,b,z] => return .halfplane (←label N a) (←label N b) (←label N z)
  | _ => .error "invalid insertion rule"

private meta partial def ruleData {N : ℕ} (ns : Name) (rs : Array (Rule N)) (lo hi : Nat) : MetaM Expr := do
  let name := (((ns ++ `sourceBlock).num lo).num hi) ++ `rules
  if hi-lo ≤ 32 then
    E107MutationCertificate.addValue name (rs.extract lo hi).toList
  else
    let mid := lo+(hi-lo)/2
    let l ← ruleData ns rs lo mid
    let r ← ruleData ns rs mid hi
    let joined ← mkAppM ``List.append #[l,r]
    addDecl <| .defnDecl {name,levelParams:=[],type:=(← inferType joined),value:=joined,hints:=.regular 0,safety:=.safe}
  return mkConst name

structure FileData (N : ℕ) where
  coords : Array (ℤ×ℤ)
  rules : Array (Rule N)
  clauses : Array (Array Int)

private meta def readData (path : String) (N base : Nat) : CommandElabM (FileData N) := do
  unless 2 ≤ base && base < N do throwError "expected two fixed anchors and a free point"
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / path)) | throwError "invalid insertion JSON"
  let .ok coords := data.getObjValAs? (Array (List Int)) "points" | throwError "missing coordinates"
  unless coords.size == base && coords.all (fun p => p.length == 2) do throwError "invalid fixed coordinates"
  let .ok input := data.getObjValAs? (List (List Nat)) "rules" | throwError "missing rules"
  let .ok rules := input.mapM (readRule N) | throwError "malformed geometric rule"
  let .ok cnf := data.getObjValAs? String "cnf" | throwError "missing formula"
  let .success _ (_, clauses) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,cnf.startPos⟩ | throwError "invalid DIMACS"
  unless clauses.size == rules.length && clauses.size > 0 do throwError "inconsistent geometric rule count"
  return ⟨coords.map (fun p => (p[0]!,p[1]!)),rules.toArray,clauses⟩

/-- Introduce an ordinary block with its supplied physical interpretation of SAT variables. -/
meta def emitDataWithAtoms {N : Nat} (ns : Name) (atoms : Atoms N) (d : FileData N) : MetaM Unit := do
  E107MutationCertificate.addValue (ns ++ `coords) d.coords
  E107MutationCertificate.addValue (ns ++ `variables) atoms
  let f := Mathlib.Tactic.Sat.buildConj d.clauses 0 d.clauses.size
  addDecl <| .defnDecl {name:=ns ++ `formula,levelParams:=[],type:=mkConst ``Sat.Fmla,value:=f,hints:=.regular 0,safety:=.safe}
  let data ← ruleData ns d.rules 0 d.rules.size
  addDecl <| .defnDecl {name:=ns ++ `rules,levelParams:=[],type:=(← inferType data),value:=data,hints:=.regular 0,safety:=.safe}

/-- Introduce the standard table grouped by the number of inserted vertices. -/
meta def emitData {N : Nat} (ns : Name) (base : Nat) (d : FileData N) : MetaM Unit :=
  emitDataWithAtoms ns (E107ManyWedgeCertificate.atomTable (E107ManyWedgeCertificate.inputTriples N base)) d

/-- Kernel-check a previously introduced regular block against a substitution. -/
meta def emitChecks {N : Nat} (ns : Name) (base : Nat) (d : FileData N) (σ : Expr) : MetaM Unit := do
  let xyz := mkConst (ns ++ `coords)
  let vars := mkConst (ns ++ `variables)
  let f := Mathlib.Tactic.Sat.buildConj d.clauses 0 d.clauses.size
  let nz ← synthInstance (←mkAppM ``NeZero #[toExpr N])
  let (_,pf) ← blocks ns N base nz xyz vars σ 0 d.rules.size f
  let prop := mkAppN (mkConst ``Inputs) #[toExpr N,nz,toExpr base,xyz,vars,σ,
    mkConst (ns ++ `formula),mkConst (ns ++ `rules)]
  addDecl <| .thmDecl {name:=ns ++ `sources,levelParams:=[],type:=prop,value:=pf}

/-- Load the finite data independently, allowing other geometric checks to run while
source rows and the Boolean refutation are checked. -/
elab "load_normalized_wedge_data " path:str " fixed " k:num " of " n:num : command => do
  let N := n.getNat
  let base := k.getNat
  let d ← readData path.getString N base
  let ns ← getCurrNamespace
  Command.liftTermElabM (emitData ns base d)

elab "check_normalized_wedge " path:str " fixed " k:num " of " n:num " using " substName:ident : command => do
  let N := n.getNat
  let base := k.getNat
  let d ← readData path.getString N base
  let ns ← getCurrNamespace
  let σ := mkConst (←resolveGlobalConstNoOverload substName)
  Command.liftTermElabM (emitChecks ns base d σ)

#print axioms Inputs.append
end E107NormalizedInsertion
