import Mathlib.Tactic.Sat.FromLRAT
import Mathlib

/-! # A finite certificate for saturation of a mutated 32-point order type

The SAT variables compare an inserted point with an oriented pair of old
labels. Each source clause comes from a radial determinant identity or a
cyclically ordered hexagon. The LRAT elaborator produces a kernel proof
and the finite checks match its initial clauses to those geometric rules.
-/
namespace E107MutationCertificate
open Lean Elab Command

abbrev I := Fin 32
abbrev Pair := I × I
abbrev Triple := I × I × I
abbrev Six := I × I × I × I × I × I
abbrev Literal := Pair × Bool
abbrev Demand := Triple × Bool

inductive Rule where
  | radial (o a b c : I) (da db dc target : Bool)
  | cyclic (six : Six)
  deriving Inhabited, Lean.ToExpr

def vert (s : Six) : Fin 6→I := ![s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2]

def directed (i j : I) (b : Bool) : Literal :=
  if i<j then ((i,j),b) else ((j,i),!b)

def pairs (s : Six) : List Pair := do
  let i ← List.finRange 6
  let j ← List.finRange 6
  if i<j then [(vert s i,vert s j)] else []

def triples (s : Six) : List Triple := do
  let i ← List.finRange 6
  let j ← List.finRange 6
  let k ← List.finRange 6
  if i<j ∧ j<k then [(vert s i,vert s j,vert s k)] else []

def row : Rule → List Literal
  | .radial o a b c da db dc _ => [directed o a (!da),directed o b (!db),directed o c (!dc)]
  | .cyclic s => (pairs s).map fun (i,j) => directed i j false

def demands : Rule → List Demand
  | .radial o a b c da db dc t =>
    [((o,a,b),t==dc),((o,a,c),!(t==db)),((o,b,c),t==da)]
  | .cyclic s => (triples s).map fun t => (t,true)

meta def addValue (n : Name) {α : Type} [ToExpr α] (v : α) : MetaM Unit := do
  addDecl <| Declaration.defnDecl {
    name := n, levelParams := [], type := toTypeExpr α, value := toExpr v,
    hints := .regular 0, safety := .safe }

def parseRule (s : List Nat) : Except String Rule := do
  let label (k : Nat) : Except String I := if h:k<32 then .ok ⟨k,h⟩ else .error "bad label"
  match s with
  | [0,o,a,b,c,da,db,dc,t] =>
    return .radial (←label o) (←label a) (←label b) (←label c) (da==1) (db==1) (dc==1) (t==1)
  | [1,a,b,c,d,e,f] =>
    return .cyclic (←label a,←label b,←label c,←label d,←label e,←label f)
  | _ => throw "invalid geometric rule"

elab "verify_mutation" : command => do
  let d := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (d / "mutation_saturation.json")) | throwError "invalid JSON"
  let .ok coords := data.getObjValAs? (Array (List Int)) "points" | throwError "invalid coordinates"
  let .ok input := data.getObjValAs? (List (List Nat)) "rules" | throwError "invalid rules"
  let .ok rules := input.mapM parseRule | throwError "invalid geometric rule"
  let pc := coords.map fun l => (l[0]!,l[1]!)
  let .ok cnf := data.getObjValAs? String "cnf" | throwError "invalid clause list"
  let .ok rup := data.getObjValAs? String "lrat" | throwError "invalid proof"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let (_,ctx,_,pf) ← Mathlib.Tactic.Sat.fromLRATAux cnf rup (ns ++ `certificate)
    addDecl <| Declaration.defnDecl {
      name := ns ++ `formula, levelParams := [], type := mkConst ``Sat.Fmla, value := ctx,
      hints := .regular 0, safety := .safe }
    addDecl <| Declaration.thmDecl {
      name := ns ++ `certificate, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ `formula)) (mkConst ``Sat.Clause.nil),
      value := pf }
    addValue (ns ++ `rules) rules
    addValue (ns ++ `coords) pc

set_option maxRecDepth 30000
set_option maxHeartbeats 0
verify_mutation

def atoms : Array Pair := (do
  let i ← List.finRange 32
  let j ← List.finRange 32
  if i<j then [(i,j)] else []).toArray

def atom (i : Nat) : Pair := atoms[i]?.getD (0,0)

/-- Decode an LRAT literal with the pair indexing of its certificate. -/
def decodeFrom (input : ℕ→Pair) : Sat.Literal → Literal
  | .pos i => (input i,true)
  | .neg i => (input i,false)

noncomputable abbrev decode := decodeFrom atom

noncomputable def decodedClauses : List (List Literal) :=
  formula.map fun c => (c : List Sat.Literal).map decode

noncomputable def integerOrient (t : Triple) : Int :=
  let a := coords[t.1.val]!
  let b := coords[t.2.1.val]!
  let c := coords[t.2.2.val]!
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

noncomputable def ruleValid (r : Rule) : Bool :=
  (demands r).all fun (t,b) => if b then decide (0 < integerOrient t) else decide (integerOrient t < 0)

def distinctLabels : Rule → Bool
  | .radial o a b c _ _ _ _ => decide (o≠a ∧ o≠b ∧ o≠c)
  | .cyclic s => (pairs s).all fun (i,j) => decide (i≠j)

theorem same_rows : decodedClauses=rules.map row := by decide +kernel

theorem valid_rows : rules.all ruleValid=true := by decide +kernel

theorem distinct_rows : rules.all distinctLabels=true := by decide +kernel

/-- A satisfied geometric literal satisfies its containing SAT clause. -/
theorem sat_of_member_with (input : ℕ→Pair) (d : Pair→Bool) {lit : Sat.Literal} {c : List Sat.Literal}
    (mem : lit∈c) (value : d (decodeFrom input lit).1=(decodeFrom input lit).2) :
    Sat.Valuation.satisfies (fun i => d (input i)=true) c := by
  induction c with
  | nil => cases mem
  | cons head tail ih =>
    intro neg
    rcases List.mem_cons.mp mem with eq|rest
    · subst head
      cases lit with
      | pos i =>
        change ¬(d (input i)=true) at neg
        change d (input i)=true at value
        exact (neg value).elim
      | neg i =>
        change d (input i)=false at value
        change d (input i)=true at neg
        simp [value] at neg
    · exact ih rest

theorem no_assignment (d : Pair→Bool) :
    ¬∀r∈rules, ∃l∈row r, d l.1=l.2 := by
  intro all
  apply certificate (fun i => d (atom i)=true)
  constructor
  intro c hc
  have cm : (c : List Sat.Literal).map decode ∈ decodedClauses := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [same_rows] at cm
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp cm
  obtain ⟨l,hl,hit⟩ := all r hr
  rw [eq] at hl
  obtain ⟨lit,mem,rfl⟩ := List.mem_map.mp hl
  exact sat_of_member_with atom d mem hit

#print axioms certificate
#print axioms no_assignment
#print axioms valid_rows
end E107MutationCertificate
