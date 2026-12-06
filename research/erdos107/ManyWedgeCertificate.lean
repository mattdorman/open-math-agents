import JointInsertionRules
import MutationCertificate

/-! # Verifying geometric exclusions with any number of inserted vertices

The unknown triples are grouped by the number of inserted labels. Within
each group, enumerate the inserted combination first and then the fixed
combination, both in lexicographic order. A kernel comparison identifies
the decoded SAT inputs with the signed geometric rows.

Ordinary side clauses put a free label across the anchor chord. Optional
order clauses compare two free labels around the first anchor. All fixed
signs are checked against the supplied integer coordinates.
-/
namespace E107ManyWedgeCertificate
open Lean Elab Command Meta
open E107JointInsertion (Triple Rule)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

def inputTriples (N base : ℕ) : Array (Triple N) :=
  let fixed := (List.finRange N).filter (fun i => decide (i.val < base))
  let extra := (List.finRange N).filter (fun i => decide (base ≤ i.val))
  let one := do
    let z ← extra
    let i ← fixed
    let j ← fixed
    if i < j then [(i,j,z)] else []
  let two := do
    let u ← extra
    let v ← extra
    if u < v then fixed.map (fun i => (i,u,v)) else []
  let three := do
    let u ← extra
    let v ← extra
    let w ← extra
    if u < v ∧ v < w then [(u,v,w)] else []
  (one ++ two ++ three).toArray

/-- Two short array lookups bound the kernel reductions needed to decode a
variable of a large certificate. The table entries follow `inputTriples`. -/
abbrev Atoms (N : ℕ) := Array (Array (Triple N))

def atomTable {N : ℕ} (xs : Array (Triple N)) : Atoms N :=
  (Array.range ((xs.size+31)/32)).map fun k => xs.extract (32*k) (32*(k+1))

def atom {N : ℕ} [NeZero N] (vars : Atoms N) (i : ℕ) :=
  ((vars[i/32]?.getD #[])[i%32]?).getD (0,0,0)

def decode {N : ℕ} [NeZero N] (vars : Atoms N) : Sat.Literal → E107JointInsertion.Literal N
  | .pos i => (atom vars i,true)
  | .neg i => (atom vars i,false)

def coordinate {N : ℕ} (coords : Array (ℤ × ℤ)) (i : Fin N) : ℤ × ℤ :=
  coords[i.val]?.getD (0,0)

def referenceTurn {N : ℕ} (coords : Array (ℤ × ℤ)) (i j k : Fin N) : ℤ :=
  let a := coordinate coords i
  let b := coordinate coords j
  let c := coordinate coords k
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def correct {N : ℕ} (coords : Array (ℤ × ℤ)) (t : E107JointInsertion.Literal N) : Bool :=
  let value := referenceTurn coords t.1.1 t.1.2.1 t.1.2.2
  if t.2 then decide (0 < value) else decide (value < 0)

/-- The second alternative is the positive angular ordering of the extras,
written as a negative literal with its last two arguments exchanged. -/
def ranked {N : ℕ} (base : ℕ) : Rule N → Bool
  | .halfplane a b z => decide ((a.val=0 ∧ b.val=1 ∧ base ≤ z.val) ∨
      (a.val=0 ∧ base ≤ z.val ∧ z < b))
  | _ => true

structure Audit {N : ℕ} (base : ℕ) (coords : Array (ℤ × ℤ)) (rules : List (Rule N)) : Prop where
  sources_valid : ∀ r ∈ rules, E107JointInsertion.valid base r = true
  no_assignment : ∀ d : Triple N → Bool, ¬∀ r ∈ rules, ∃ l ∈ E107JointInsertion.row base r, d l.1=l.2
  reference_checks : ∀ r ∈ rules, ∀ t ∈ E107JointInsertion.demands base r,
    if t.2 then 0 < referenceTurn coords t.1.1 t.1.2.1 t.1.2.2
    else referenceTurn coords t.1.1 t.1.2.1 t.1.2.2 < 0
  ranked_halfplanes : ∀ {a b z : Fin N}, Rule.halfplane a b z ∈ rules →
    (a.val=0 ∧ b.val=1 ∧ base ≤ z.val) ∨ (a.val=0 ∧ base ≤ z.val ∧ z<b)

def decoded {N : ℕ} [NeZero N] (formula : Sat.Fmla) (vars : Atoms N) :=
  formula.map fun c => (c : List Sat.Literal).map (decode vars)

def validInput {N : ℕ} (base : ℕ) (coords : Array (ℤ × ℤ)) (r : Rule N) : Bool :=
  E107JointInsertion.valid base r && ranked base r &&
    (E107JointInsertion.demands base r).all (correct coords)

private theorem sat_of_member {N : ℕ} [NeZero N] (vars : Atoms N)
    (d : Triple N → Bool) {lit : Sat.Literal} {c : List Sat.Literal} (mem : lit ∈ c)
    (value : d (decode vars lit).1 = (decode vars lit).2) :
    Sat.Valuation.satisfies (fun i => d (atom vars i)=true) c := by
  induction c with
  | nil => cases mem
  | cons head tail ih =>
    intro neg
    rcases List.mem_cons.mp mem with eq|rest
    · subst head
      cases lit with
      | pos i =>
        change ¬(d (atom vars i)=true) at neg
        change d (atom vars i)=true at value
        exact (neg value).elim
      | neg i =>
        change d (atom vars i)=true at neg
        change d (atom vars i)=false at value
        simp [value] at neg
    · exact ih rest

/-- Reconcile a verified empty clause, the decoded source literals and
their reference orientations in a single reusable audit. -/
theorem of_refutation {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ × ℤ)) (rules : List (Rule N))
    (vars : Atoms N) (formula : Sat.Fmla) (certificate : formula.proof Sat.Clause.nil)
    (rows : decoded formula vars = rules.map (E107JointInsertion.row base))
    (checked : rules.all (validInput base coords) = true) : Audit base coords rules := by
  have ok (r : Rule N) (hr : r∈rules) := List.all_eq_true.mp checked r hr
  constructor
  · intro r hr
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok r hr)).1).1
  · intro d all
    apply certificate (fun i => d (atom vars i)=true)
    constructor
    intro c hc
    have belongs : (c : List Sat.Literal).map (decode vars) ∈ decoded formula vars :=
      List.mem_map.mpr ⟨c,hc,rfl⟩
    rw [rows] at belongs
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp belongs
    obtain ⟨l,hl,value⟩ := all r hr
    rw [eq] at hl
    obtain ⟨lit,hm,rfl⟩ := List.mem_map.mp hl
    exact sat_of_member vars d hm value
  · intro r hr t ht
    have cmp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ok r hr)).2 t ht
    cases bit : t.2 <;>
      simpa only [correct,bit,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq] using cmp
  · intro a b z hr
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok _ hr)).1).2

structure Inputs {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ × ℤ))
    (vars : Atoms N) (formula : Sat.Fmla) (rules : List (Rule N)) : Prop where
  rows : decoded formula vars = rules.map (E107JointInsertion.row base)
  checked : rules.all (validInput base coords) = true

private theorem checkedBlock {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ × ℤ))
    (vars : Atoms N) (f : Sat.Fmla) (rules : List (Rule N))
    (test : (decide (decoded f vars = rules.map (E107JointInsertion.row base)) &&
      rules.all (validInput base coords)) = true) : Inputs base coords vars f rules := by
  obtain ⟨rows, valid⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨of_decide_eq_true rows, valid⟩

private theorem joinBlocks {N : ℕ} [NeZero N] (base : ℕ) (coords : Array (ℤ × ℤ))
    (vars : Atoms N) (f g : Sat.Fmla) (r s : List (Rule N))
    (left : Inputs base coords vars f r) (right : Inputs base coords vars g s) :
    Inputs base coords vars (f.and g) (r ++ s) := by
  constructor
  · calc
      decoded (f.and g) vars = decoded f vars ++ decoded g vars :=
        @List.map_append Sat.Clause _ (fun c : Sat.Clause => (c : List Sat.Literal).map (decode vars)) f g
      _ = r.map (E107JointInsertion.row base) ++ s.map (E107JointInsertion.row base) :=
        congrArg₂ List.append left.rows right.rows
      _ = _ := (@List.map_append _ _ (E107JointInsertion.row base) r s).symm
  · simp only [List.all_append, left.checked, right.checked, Bool.and_self]

private meta partial def inputBlocks (ns : Name) (N base : Nat) (nz coords vars : Expr)
    (rules : Array (Rule N)) (lo hi : Nat) (f : Expr) : MetaM (Expr × Expr) := do
  let common :=  #[toExpr N, nz, toExpr base, coords, vars]
  let batch := ((ns ++ `sourceBlock).num lo).num hi
  let rname := batch ++ `rules
  let pname := batch ++ `checked
  let rulesExpr := mkConst rname
  let prop := mkAppN (mkConst ``Inputs) (common ++ #[f,rulesExpr])
  if hi-lo ≤ 32 then
    E107MutationCertificate.addValue rname (rules.extract lo hi).toList
    let proof := mkAppN (mkConst ``checkedBlock)
      (common ++ #[f,rulesExpr,←mkEqRefl (toExpr true)])
    addDecl <| .thmDecl {name:=pname,levelParams:=[],type:=prop,value:=proof}
  else
    let mid := lo+(hi-lo)/2
    let l := f.appFn!.appArg!
    let r := f.appArg!
    let (ls,lp) ← inputBlocks ns N base nz coords vars rules lo mid l
    let (rs,rp) ← inputBlocks ns N base nz coords vars rules mid hi r
    let joined ← mkAppM ``List.append #[ls,rs]
    addDecl <| .defnDecl {name:=rname,levelParams:=[],type := (← inferType joined),value:=joined, hints:=.regular 0,safety:=.safe}
    let proof := mkAppN (mkConst ``joinBlocks) (common ++ #[l,r,ls,rs,lp,rp])
    addDecl <| .thmDecl {name:=pname,levelParams:=[],type:=prop,value:=proof}
  return (rulesExpr,mkConst pname)

private meta def inputProof {N : Nat} (ns : Name) (base : Nat) (coords vars f : Expr)
    (rules : List (Rule N)) : MetaM Unit := do
  let nz ← synthInstance (←mkAppM ``NeZero #[toExpr N])
  let (data,proof) ← inputBlocks ns N base nz coords vars rules.toArray 0 rules.length f
  addDecl <| .defnDecl {name:=ns ++ `rules,levelParams:=[],type := (← inferType data),value:=data, hints:=.regular 0,safety:=.safe}
  let prop := mkAppN (mkConst ``Inputs) #[toExpr N,nz,toExpr base,coords,vars,
    mkConst (ns ++ `formula),mkConst (ns ++ `rules)]
  addDecl <| .thmDecl {name:=ns ++ `sources,levelParams:=[],type:=prop,value:=proof}

private def readLabel (N i : Nat) : Except String (Fin N) :=
  if h : i<N then .ok ⟨i,h⟩ else .error s!"label {i} outside Fin {N}"

private def readRule (N : Nat) : List Nat → Except String (Rule N)
  | [0,o,a,b,c,d,mask] => do
    unless mask < 64 do throw "invalid radial mask"
    return .radial (←readLabel N o) (←readLabel N a) (←readLabel N b) (←readLabel N c) (←readLabel N d) mask
  | [1,a,b,c,d,e,f,g] => do
    return .cyclic (←readLabel N a,←readLabel N b,←readLabel N c,←readLabel N d,
      ←readLabel N e,←readLabel N f,←readLabel N g)
  | [2,a,b,z] => return .halfplane (←readLabel N a) (←readLabel N b) (←readLabel N z)
  | _ => .error "invalid insertion rule"

/-- Name large subformula projections and individual source proofs so
reused deductions do not expand back into a single monolithic term. -/
private meta partial def sourceDB (ns : Name) (bases : Array (Array Int)) (ctx : Expr)
    (lo hi : Nat) (f projection : Expr) (db : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    MetaM (Std.HashMap Nat Mathlib.Tactic.Sat.Clause) := do
  if hi-lo=1 then
    let row := f.appArg!
    let name := (ns ++ `source).num (lo+1)
    let proof := mkApp3 (mkConst ``Sat.Fmla.proof_of_subsumes) ctx row projection
    addDecl <| .thmDecl {name,levelParams:=[],type:=mkApp2 (mkConst ``Sat.Fmla.proof) ctx row,value:=proof}
    return db.insert (lo+1) {lits:=bases[lo]!,expr:=row,proof:=mkConst name}
  let mut shared := projection
  if 8 ≤ hi-lo then
    let name := ((ns ++ `subformula).num lo).num hi
    addDecl <| .thmDecl {
      name, levelParams:=[], type:=mkApp2 (mkConst ``Sat.Fmla.subsumes) ctx f, value:=projection}
    shared := mkConst name
  let mid := lo+(hi-lo)/2
  let l := f.appFn!.appArg!
  let r := f.appArg!
  let db ← sourceDB ns bases ctx lo mid l (mkApp4 (mkConst ``Sat.Fmla.subsumes_left) ctx l r shared) db
  sourceDB ns bases ctx mid hi r (mkApp4 (mkConst ``Sat.Fmla.subsumes_right) ctx l r shared) db

register_option erdos107.traceReplay : Bool := {
  defValue := false
  descr := "Report the progress of checking a finite insertion certificate" }

private meta def report (msg : String) : MetaM Unit := do
  if (← getOptions).getBool `erdos107.traceReplay false then
    IO.eprintln msg
    (← IO.getStderr).flush

private meta def checkLRAT (ns : Name) (cnf lrat : String) : MetaM Unit := do
  let .success _ (_, bases) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,cnf.startPos⟩
    | throwError "invalid DIMACS formula"
  if bases.isEmpty then throwError "empty source formula"
  let src := Mathlib.Tactic.Sat.buildConj bases 0 bases.size
  addDecl <| .defnDecl {
    name:=ns ++ `formula,levelParams:=[],type:=mkConst ``Sat.Fmla, value:=src,hints:=.regular 0,safety:=.safe}
  let ctx := mkConst (ns ++ `formula)
  report s!"Checking {bases.size} source projections"
  let mut db ← sourceDB ns bases ctx 0 bases.size src (mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx) {}
  let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_,lrat.startPos⟩
    | throwError "invalid LRAT text"
  let mut count := 0
  report s!"Replaying {steps.size} clause steps"
  for step in steps do
    match step with
    | .del ids => db := ids.foldl (·.erase ·) db
    | .add id lits refs =>
      count := count + 1
      if count % 2000 == 0 then report s!"Checked {count-1} clause deductions"
      let row := Mathlib.Tactic.Sat.buildClause lits
      let .ok pf := Mathlib.Tactic.Sat.buildProofStep db lits refs ctx row
        | throwError "invalid unit-propagation deduction {id}"
      let name := if lits.isEmpty then ns ++ `certificate else (ns ++ `deduction).num id
      addDecl <| .thmDecl {name,levelParams:=[],type:=mkApp2 (mkConst ``Sat.Fmla.proof) ctx row,value:=pf}
      if lits.isEmpty then
        report s!"Verified the empty clause after {count} deductions"
        return
      db := db.insert id {lits,expr:=row,proof:=mkConst name}
  throwError "missing empty clause"

private meta def readFile (path : String) : CommandElabM Json := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / path)) | throwError "invalid insertion JSON"
  return data

/-- Check the propositional refutation separately, so replay and the coordinate
comparison can be compiled as independent modules when a certificate is large. -/
elab "verify_wedge_refutation " path:str : command => do
  let data ← readFile path.getString
  let .ok cnf := data.getObjValAs? String "cnf" | throwError "missing formula"
  let .ok lrat := data.getObjValAs? String "lrat" | throwError "missing refutation"
  let ns ← getCurrNamespace
  Command.liftTermElabM (checkLRAT ns cnf lrat)

elab "interpret_many_wedge " path:str " fixed " fixed:num " of " total:num : command => do
  let N := total.getNat
  let base := fixed.getNat
  unless 2 ≤ base && base < N do throwError "expected two fixed anchors and at least one inserted label"
  let data ← readFile path.getString
  let .ok coords := data.getObjValAs? (Array (List Int)) "points" | throwError "missing coordinates"
  unless coords.size == base && coords.all (fun p => p.length == 2) do
    throwError "incorrect number of fixed coordinate pairs"
  let .ok input := data.getObjValAs? (List (List Nat)) "rules" | throwError "missing rule list"
  let .ok rules := input.mapM (readRule N) | throwError "invalid rule in insertion proof"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    E107MutationCertificate.addValue (ns ++ `coords) (coords.map fun p => (p[0]!,p[1]!))
    E107MutationCertificate.addValue (ns ++ `variables) (atomTable (inputTriples N base))
    let .ok cnf := data.getObjValAs? String "cnf" | throwError "missing formula"
    let .success _ (_, rows) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,cnf.startPos⟩
      | throwError "invalid DIMACS formula"
    unless rows.size == rules.length && rows.size > 0 do throwError "inconsistent number of geometric rules"
    inputProof ns base (mkConst (ns ++ `coords)) (mkConst (ns ++ `variables))
      (Mathlib.Tactic.Sat.buildConj rows 0 rows.size) rules
  let nr := mkIdent (ns ++ `rules)
  let nc := mkIdent (ns ++ `coords)
  let nv := mkIdent (ns ++ `variables)
  let nf := mkIdent (ns ++ `formula)
  let np := mkIdent (ns ++ `certificate)
  let src := mkIdent (ns ++ `sources)
  let audit := mkIdent `audit
  elabCommand (←`(theorem $audit : E107ManyWedgeCertificate.Audit $fixed $nc $nr :=
    E107ManyWedgeCertificate.of_refutation $fixed $nc $nr $nv $nf $np
      (E107ManyWedgeCertificate.Inputs.rows $src) (E107ManyWedgeCertificate.Inputs.checked $src)))

elab "verify_many_wedge " path:str " fixed " k:num " of " n:num : command => do
  elabCommand (←`(verify_wedge_refutation $path))
  elabCommand (←`(interpret_many_wedge $path fixed $k of $n))

#print axioms of_refutation
end E107ManyWedgeCertificate
