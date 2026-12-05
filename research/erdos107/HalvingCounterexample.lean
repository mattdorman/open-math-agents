import HalvingGeometry
import Mathlib.Tactic.Sat.FromLRAT

/-! No deletion and red/blue coloring of the inherited 15-point configuration meets both child bounds. -/
namespace NormalizedHalving
open Finset
open Lean Elab Command
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

elab "compile_halving_certificate" : command => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / "halving_certificate.json"))
    | throwError "invalid halving certificate"
  let .ok cnf := data.getObjValAs? String "cnf" | throwError "missing CNF"
  let .ok rup := data.getObjValAs? String "lrat" | throwError "missing LRAT"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let (_,ctx,_,proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf rup (ns ++ `colorProof)
    addDecl <| .defnDecl {
      name := ns ++ `formula, levelParams := [], type := mkConst ``Sat.Fmla,
      value := ctx, hints := .regular 0, safety := .safe }
    addDecl <| .thmDecl {
      name := ns ++ `refutation, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ `formula)) (mkConst ``Sat.Clause.nil),
      value := proof }
compile_halving_certificate

def clause : Rule → Sat.Clause
  | .omit i j => [.neg (15+i.val),.neg (15+j.val)]
  | .edge _ red xs => (xs.map fun i=>if red then .neg i.val else .pos i.val) ++
      xs.map fun i=>.pos (15+i.val)
deriving instance DecidableEq for Sat.Literal
private instance : DecidableEq Sat.Clause := inferInstanceAs (DecidableEq (List Sat.Literal))
set_option maxRecDepth 12000 in
private theorem row_agreement : formula=rules.map clause := by decide +kernel

def bucket (d:I) (color:I→Bool) (b:Bool) := univ.filter (fun i:I=>i≠d ∧ color i=b)
private def valuation (d:I) (color:I→Bool) : Sat.Valuation :=
  fun j=>if h:j<15 then color ⟨j,h⟩=true else j=15+d.val
private theorem bit_eq (d:I) (color:I→Bool) (i:I) :
  valuation d color i.val ↔ color i=true := by simp [valuation,i.isLt]
private theorem drop_eq (d:I) (color:I→Bool) (i:I) :
  valuation d color (15+i.val) ↔ i=d := by simp [valuation,Fin.ext_iff]

private def IsTrue (v:Sat.Valuation) : Sat.Literal → Prop
  | .pos k => v k
  | .neg k => ¬v k
private theorem hit {v:Sat.Valuation} {R:List Sat.Literal} {i:Sat.Literal}
    (m:i∈R) (h:IsTrue v i) : v.satisfies R := by
  induction R with
  | nil => cases m
  | cons a l ih =>
    intro no
    rcases List.mem_cons.mp m with rfl|mem
    · cases i with
      | pos k => exact (no h).elim
      | neg k => exact (h no).elim
    · exact ih mem

private theorem true_row (d:I) (color:I→Bool) (g:∀b,Good 5 (bucket d color b)) (r:Rule)
    (checked:valid r=true) : (valuation d color).satisfies (clause r) := by
  classical
  cases r with
  | «omit» a b =>
    have ne : a≠b := by simpa [valid] using checked
    by_cases eq:a=d
    · have bd:b≠d:=by intro h;exact ne (eq.trans h.symm)
      apply hit (i:=.neg (15+b.val)) (by simp [clause])
      exact fun h=>bd ((drop_eq ..).mp h)
    · apply hit (i:=.neg (15+a.val)) (by simp [clause])
      exact fun h=>eq ((drop_eq ..).mp h)
  | edge k b xs =>
    by_cases skipped:d∈xs
    · apply hit (i:=.pos (15+d.val))
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨d,skipped,rfl⟩
      · exact (drop_eq ..).mpr rfl
    · have mixed : ¬∀i∈xs,color i=b := by
        intro all
        apply excludes_member checked (g b)
        intro i hi; apply mem_filter.mpr
        exact ⟨mem_univ _,fun e=>skipped (e ▸ hi),all i hi⟩
      push Not at mixed
      obtain ⟨i,mem,diff⟩:=mixed
      let lit:Sat.Literal:=if b then .neg i.val else .pos i.val
      apply hit (i:=lit)
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨i,mem,rfl⟩
      · cases b with
        | true =>
          show ¬valuation d color i.val
          exact fun h=>diff ((bit_eq ..).mp h)
        | false =>
          show valuation d color i.val
          apply (bit_eq ..).mpr
          cases hi:color i <;> simp_all

theorem no_coloring (d:I) (color:I→Bool) : ¬∀ b,Good 5 (bucket d color b) := by
  intro g
  apply refutation (valuation d color)
  constructor
  intro c hc
  rw [row_agreement] at hc
  obtain ⟨r,member,rfl⟩:=List.mem_map.mp hc
  exact true_row d color g r (correct r member)

theorem good_mono {k:Nat} {S T:Finset I} (h:Good k S) (ts:T⊆S) : Good k T :=
  ⟨fun U hu=>h.1 U (hu.trans ts),fun U hu=>h.2 U (hu.trans ts)⟩

/-- The complement of two good children has at least two points, even when the children overlap. -/
theorem leaves_two (R B:Finset I) (red:Good 5 R) (blue:Good 5 B) :
    2≤(univ \ (R∪B)).card := by
  classical
  by_contra! small
  let D:=univ \ (R∪B)
  have le:D.card≤1:=by simpa [D] using (show (univ \ (R∪B)).card≤1 by omega)
  have exists_d : ∃ d:I, ∀ i∈D,i=d := by
    by_cases h:D.Nonempty
    · obtain ⟨d,hd⟩:=h
      exact ⟨d,fun i hi=>card_le_one.mp le i hi d hd⟩
    · exact ⟨0,fun i hi=>(h ⟨i,hi⟩).elim⟩
  obtain ⟨d,only⟩:=exists_d
  let color:I→Bool:=fun i=>decide (i∈R)
  apply no_coloring d color
  intro b
  cases b with
  | true =>
    apply good_mono red
    intro i hi
    exact of_decide_eq_true (mem_filter.mp hi).2.2
  | false =>
    apply good_mono blue
    intro i hi
    have m: i∉R := by simpa [color] using (mem_filter.mp hi).2.2
    by_contra no
    have inD:i∈D:=mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_union.mp h).elim m no⟩
    exact (mem_filter.mp hi).2.1 (only i inD)

/-- Geometric predicates for any labeled integer configuration in horizontal order. -/
def turnZ {m : Nat} (p : Fin m → ℤ × ℤ) (a b c : Fin m) : ℤ :=
  ((p b).1-(p a).1)*((p c).2-(p a).2)-((p b).2-(p a).2)*((p c).1-(p a).1)
def normalizedAt {m : Nat} (p : Fin m → ℤ × ℤ) (k : Nat) (S : Finset (Fin m)) : Prop :=
  (∀ T⊆S, T.card=k → ¬(∀ a∈T, ∀ b∈T, ∀ c∈T, ∀ d∈T,
    0 ≤ turnZ p a b c * turnZ p a b d * turnZ p a c d * turnZ p b c d)) ∧
  (∀ T⊆S, T.card=k-1 → ¬(∀ a∈T, ∀ b∈T, ∀ c∈T, a<b → b<c → 0 < turnZ p a b c))
def DiscardOne (n : Nat) : Prop :=
  ∀ m (p : Fin m → ℤ × ℤ), StrictMono (fun i => (p i).1) →
    (∀ a b c, a≠b → a≠c → b≠c → turnZ p a b c≠0) →
    normalizedAt p n univ → ∃ R B : Finset (Fin m), Disjoint R B ∧
      (univ \ (R∪B)).card ≤ 1 ∧ normalizedAt p (n-1) R ∧ normalizedAt p (n-1) B

theorem discard_one_fails_at_six : ¬DiscardOne 6 := by
  intro universal
  let p : I → ℤ × ℤ := fun i => (xx i,yy i)
  obtain ⟨R,B,_,small,red,blue⟩ := universal 15 p ordered general admissible
  have lower := leaves_two R B red blue
  omega

#print axioms no_coloring
#print axioms leaves_two
#print axioms discard_one_fails_at_six
end NormalizedHalving
