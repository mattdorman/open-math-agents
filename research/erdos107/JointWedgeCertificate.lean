import JointInsertionRules
import MutationCertificate

/-! # A verified two-observer exclusion across an anchor chord

The input triples are indexed by their increasing labels in three
blocks. The first two blocks pair each old secant with one of the two
new observers. The last block pairs each old vertex with both observers.
Every source clause is matched to a geometric rule and each fixed
orientation in that rule is checked against the reference integers.
-/
namespace E107JointWedgeCertificate
open Lean Elab Command
open E107JointInsertion (Triple Rule Seven Literal)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

abbrev Label := Fin 31
abbrev base := 29

private def readLabel (i : ℕ) : Except String Label :=
  if h : i < 31 then .ok ⟨i,h⟩ else .error "label outside the 31-point certificate"

private def readRule : List Nat → Except String (Rule 31)
  | [0,o,a,b,c,d,mask] => do
    unless mask < 64 do throw "invalid radial mask"
    return .radial (←readLabel o) (←readLabel a) (←readLabel b) (←readLabel c) (←readLabel d) mask
  | [1,a,b,c,d,e,f,g] => do
    return .cyclic (←readLabel a,←readLabel b,←readLabel c,←readLabel d,←readLabel e,←readLabel f,←readLabel g)
  | [2,a,b,z] => return .halfplane (←readLabel a) (←readLabel b) (←readLabel z)
  | _ => .error "invalid two-observer rule"

elab "verify_joint_wedge" : command => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / "wedge_two_insertions.json"))
    | throwError "invalid two-observer certificate JSON"
  let .ok points := data.getObjValAs? (Array (List Int)) "points"
    | throwError "missing seed coordinates"
  unless points.size == 29 && points.all (fun p => p.length == 2) do
    throwError "expected 29 integer coordinate pairs"
  let .ok rows := data.getObjValAs? (List (List Nat)) "rules" | throwError "missing rule list"
  let .ok parsed := rows.mapM readRule | throwError "invalid rule"
  let .ok cnf := data.getObjValAs? String "cnf" | throwError "missing clauses"
  let .ok lrat := data.getObjValAs? String "lrat" | throwError "missing refutation"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let (_, formula, _, pf) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat (ns ++ `certificate)
    addDecl <| Declaration.defnDecl {
      name := ns ++ `formula, levelParams := [],
      type := mkConst ``Sat.Fmla, value := formula, hints := .regular 0, safety := .safe}
    addDecl <| Declaration.thmDecl {
      name := ns ++ `certificate, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ `formula)) (mkConst ``Sat.Clause.nil), value := pf}
    E107MutationCertificate.addValue (ns ++ `coords) (points.map fun p=>(p[0]!,p[1]!))
    E107MutationCertificate.addValue (ns ++ `rules) parsed

set_option maxHeartbeats 0
set_option maxRecDepth 60000
verify_joint_wedge

private def pointPairs : List (Label × Label) := do
  let i ← List.finRange 29
  let j ← List.finRange 29
  if i<j then [(Fin.castLE (by decide) i,Fin.castLE (by decide) j)] else []

private def inputTriples : Array (Triple 31) :=
  let first : List (Triple 31) := pointPairs.map fun p => (p.1,p.2,29)
  let second : List (Triple 31) := pointPairs.map fun p => (p.1,p.2,30)
  let both : List (Triple 31) := (List.finRange 29).map (fun i => (Fin.castLE (by decide) i,29,30))
  (first ++ second ++ both).toArray

private def atom (i : ℕ) : Triple 31 := inputTriples[i]?.getD (0,0,0)

private def decode : Sat.Literal → Literal 31
  | .pos i => (atom i,true)
  | .neg i => (atom i,false)

noncomputable def coordinate (i : Label) : ℤ × ℤ := coords[i.val]?.getD (0,0)

noncomputable def referenceTurn (i j k : Label) : ℤ :=
  let a := coordinate i
  let b := coordinate j
  let c := coordinate k
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private noncomputable def correct (t : Literal 31) : Bool :=
  let x := referenceTurn t.1.1 t.1.2.1 t.1.2.2
  if t.2 then decide (0<x) else decide (x<0)

private def halfplaneOK : Rule 31 → Bool
  | .halfplane a b z => decide (a=0 ∧ b=1 ∧ (z=29 ∨ z=30))
  | _ => true

private noncomputable def decoded := formula.map fun c => (c : List Sat.Literal).map decode
private theorem sources_match : decoded = rules.map (E107JointInsertion.row base) := by decide +kernel

private theorem all_checked : rules.all (fun r => E107JointInsertion.valid base r &&
    halfplaneOK r && (E107JointInsertion.demands base r).all correct) = true := by decide +kernel

theorem sources_valid (r : Rule 31) (hr : r∈rules) : E107JointInsertion.valid base r = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked r hr)).1).1

theorem only_old_halfplanes {a b z : Label} (hr : Rule.halfplane a b z ∈ rules) :
    a=0 ∧ b=1 ∧ (z=29 ∨ z=30) := by
  apply of_decide_eq_true
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked _ hr)).1).2

theorem reference_checks (r : Rule 31) (hr : r∈rules) (t : Literal 31)
    (mem : t∈E107JointInsertion.demands base r) :
    if t.2 then 0<referenceTurn t.1.1 t.1.2.1 t.1.2.2 else referenceTurn t.1.1 t.1.2.1 t.1.2.2<0 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_checked r hr)).2 _ mem
  cases bit : t.2 <;> simpa only [correct,bit,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq] using h

private theorem sat_of_member (d : Triple 31 → Bool) {lit : Sat.Literal} {c : List Sat.Literal}
    (mem : lit∈c) (value : d (decode lit).1=(decode lit).2) :
    Sat.Valuation.satisfies (fun i=>d (atom i)=true) c := by
  induction c with
  | nil => cases mem
  | cons head tail ih =>
    intro neg
    rcases List.mem_cons.mp mem with eq|rest
    · subst head
      cases lit with
      | pos i =>
        change ¬(d (atom i)=true) at neg
        change d (atom i)=true at value
        exact (neg value).elim
      | neg i =>
        change d (atom i)=false at value
        change d (atom i)=true at neg
        simp [value] at neg
    · exact ih rest

theorem no_assignment (d : Triple 31 → Bool) :
    ¬∀ r ∈ rules, ∃ t ∈ E107JointInsertion.row base r, d t.1=t.2 := by
  intro all
  apply certificate (fun i=>d (atom i)=true)
  constructor
  intro c hc
  have belongs : (c : List Sat.Literal).map decode∈decoded := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [sources_match] at belongs
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp belongs
  obtain ⟨t,mem,hit⟩ := all r hr
  rw [eq] at mem
  obtain ⟨lit,hm,rfl⟩ := List.mem_map.mp mem
  exact sat_of_member d hm hit

#print axioms certificate
#print axioms sources_valid
#print axioms reference_checks
#print axioms no_assignment
end E107JointWedgeCertificate
