import MutationGeometry

/-! # A geometric insertion certificate on the old side of an anchor chord

One SAT variable records the side of each of the 435 secants of the
30-point drawing. The unit clause fixes the open half-plane of the
insertion. The remaining clauses are radial identities and ordered
six-vertex extension tests from the same rule language as the mutation
certificate. The finite checks link every LRAT input to that geometry.
-/
namespace E107WedgeInsertion
open Lean Elab Command
open E107MutationCertificate (I Pair Rule Demand)

abbrev Label := Fin 30

/-- The SAT input uses the first thirty labels of the geometric rule language. -/
def label (i : I) : Label := ⟨i.val % 30, Nat.mod_lt _ (by decide)⟩

inductive Source where
  | halfplane (i j : I)
  | geometric (rule : Rule)
  deriving Inhabited, Lean.ToExpr

def sourceClause : Source → List E107MutationCertificate.Literal
  | .halfplane i j => [E107MutationCertificate.directed i j false]
  | .geometric r => E107MutationCertificate.row r

def sourceRule : Source → Option Rule
  | .halfplane .. => none
  | .geometric r => some r

abbrev anchorChord : Pair := (0,1)

def clause : Option Rule → List E107MutationCertificate.Literal
  | none => [E107MutationCertificate.directed anchorChord.1 anchorChord.2 false]
  | some r => E107MutationCertificate.row r

private def readSource (data : List Nat) : Except String Source :=
  match data with
  | [2,i,j] =>
    if hi : i < 30 then
      if hj : j < 30 then .ok (.halfplane ⟨i,by omega⟩ ⟨j,by omega⟩)
      else .error "invalid half-plane endpoint"
    else .error "invalid half-plane endpoint"
  | _ => do
    let r ← E107MutationCertificate.parseRule data
    let inRange := match r with
      | .radial o a b c .. => [o,a,b,c].all (fun i => i.val < 30)
      | .cyclic s => (List.finRange 6).all (fun k => (E107MutationCertificate.vert s k).val < 30)
    unless inRange do throw "geometric label outside the thirty-point drawing"
    return .geometric r

elab "verify_wedge_insertion" : command => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / "wedge_insertion.json"))
    | throwError "invalid wedge certificate JSON"
  let .ok points := data.getObjValAs? (Array (List Int)) "points"
    | throwError "missing integer coordinates"
  unless points.size == 30 && points.all (fun p => p.length == 2) do
    throwError "expected thirty coordinate pairs"
  let .ok input := data.getObjValAs? (List (List Nat)) "rules"
    | throwError "missing geometric rules"
  let .ok parsed := input.mapM readSource | throwError "invalid geometric rule"
  let .ok cnf := data.getObjValAs? String "cnf" | throwError "missing formula"
  let .ok rup := data.getObjValAs? String "lrat" | throwError "missing refutation"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let (_, formula, _, proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf rup (ns ++ `certificate)
    addDecl <| Declaration.defnDecl {
      name := ns ++ `formula, levelParams := [], type := mkConst ``Sat.Fmla,
      value := formula, hints := .regular 0, safety := .safe }
    addDecl <| Declaration.thmDecl {
      name := ns ++ `certificate, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ `formula)) (mkConst ``Sat.Clause.nil),
      value := proof }
    E107MutationCertificate.addValue (ns ++ `coords) (points.map fun p => (p[0]!,p[1]!))
    E107MutationCertificate.addValue (ns ++ `sources) parsed
    E107MutationCertificate.addValue (ns ++ `rules) (parsed.map sourceRule)

set_option maxHeartbeats 0
set_option maxRecDepth 30000

verify_wedge_insertion


private def vars : Array Pair := (do
  let i ← List.finRange 30
  let j ← List.finRange 30
  if i < j then [(Fin.castLE (by decide) i, Fin.castLE (by decide) j)] else []).toArray

private def inputPair (i : ℕ) := vars[i]?.getD (0,0)

private abbrev decode := E107MutationCertificate.decodeFrom inputPair

noncomputable def intOrient (i j k : Label) : ℤ :=
  let a := coords[i.val]!
  let b := coords[j.val]!
  let c := coords[k.val]!
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

noncomputable def signedDemand (d : Demand) : Bool :=
  let area := intOrient (label d.1.1) (label d.1.2.1) (label d.1.2.2)
  if d.2 then decide (0 < area) else decide (area < 0)

def distinct : Rule → Bool
  | .radial o a b c _ _ _ _ => decide (label o ≠ label a ∧ label o ≠ label b ∧ label o ≠ label c)
  | .cyclic s => (E107MutationCertificate.pairs s).all (fun t => decide (label t.1 ≠ label t.2))

/-- Three flank labels play no part in this geometric obstruction. -/
def Retained (i : Label) := i≠6 ∧ i≠7 ∧ i≠8
instance (i : Label) : Decidable (Retained i) := by unfold Retained; infer_instance

def retainedRule : Rule → Prop
  | .radial o a b c _ _ _ _ =>
    Retained (label o) ∧ Retained (label a) ∧ Retained (label b) ∧ Retained (label c)
  | .cyclic s => ∀ i, Retained (label (E107MutationCertificate.vert s i))

instance (r : Rule) : Decidable (retainedRule r) := by cases r <;> unfold retainedRule <;> infer_instance

private theorem in_support : rules.all (fun
    | none => true
    | some r => decide (retainedRule r)) = true := by decide +kernel

theorem retained_rule (r : Rule) (member : some r ∈ rules) : retainedRule r :=
  of_decide_eq_true (List.all_eq_true.mp in_support (some r) member)

private noncomputable def decoded :=
  formula.map fun c => (c : List Sat.Literal).map decode

private theorem same_rows : decoded = sources.map sourceClause := by decide +kernel

/-- This particular certificate uses a single negative-side assumption. -/
private theorem anchor_only : sources.map sourceClause = rules.map clause := by decide +kernel

private theorem checked : rules.all (fun
    | none => true
    | some r => distinct r && (E107MutationCertificate.demands r).all signedDemand) = true := by
  decide +kernel

theorem rule_checks (r : Rule) (member : some r ∈ rules) :
    distinct r = true ∧ ∀ d ∈ E107MutationCertificate.demands r, signedDemand d = true := by
  have h := List.all_eq_true.mp checked (some r) member
  exact ⟨(Bool.and_eq_true_iff.mp h).1, List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2⟩

/-- No assignment both lies across the anchor chord and satisfies every
hexagon exclusion and every radial clause in this certificate. -/
theorem no_assignment (d : Pair → Bool) :
    ¬∀ r ∈ rules, ∃ l ∈ clause r, d l.1 = l.2 := by
  intro all
  apply certificate (fun i => d (inputPair i) = true)
  constructor
  intro c hc
  have mem : (c : List Sat.Literal).map decode ∈ decoded := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [same_rows, anchor_only] at mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  obtain ⟨l,hl,value⟩ := all r hr
  rw [eq] at hl
  obtain ⟨lit,hm,rfl⟩ := List.mem_map.mp hl
  exact E107MutationCertificate.sat_of_member_with inputPair d hm value

#print axioms certificate
#print axioms rule_checks
#print axioms retained_rule
#print axioms no_assignment
end E107WedgeInsertion
