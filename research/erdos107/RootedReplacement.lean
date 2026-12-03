import Mathlib.Tactic.Sat.FromLRAT
import RootedPacket

/-! # An ordered repair pattern forcing a heptagon

The input JSON records the source labels, signed quadruple clauses, semantic
tags, and all 163 RUP additions. The elaborator passes the literal and hint
arrays to mathlib's proof-producing LRAT checker. Finite kernel calculations
also match each source-labeled clause to its geometric interpretation.
-/

namespace E107RootedReplacement

open Lean Elab Command E107AdjacentHull E107RootedPacket Finset

abbrev Quad := Nat × Nat × Nat × Nat
abbrev Selector := Fin 5 × Bool

private inductive Rule where
  | seed (hex : List Nat) (q : Quad)
  | packet (q : Quad) (lits : List Selector)
  | denied (seven : List Nat)
  deriving Inhabited, Lean.ToExpr

def quadLabels (q : Quad) : List Nat := [q.1,q.2.1,q.2.2.1,q.2.2.2]

private def packetQuad (q : Quad) (i : Fin 5) : Quad :=
  let (a,b,c,d) := q
  match i.val with
  | 0 => (b,c,d,62)
  | 1 => (a,c,d,62)
  | 2 => (a,b,d,62)
  | 3 => (a,b,c,62)
  | _ => (a,b,c,d)

private def bit (w : Word) (i : Fin 5) : Bool :=
  match i.val with
  | 0 => w.1
  | 1 => w.2.1
  | 2 => w.2.2.1
  | 3 => w.2.2.2
  | _ => parity w

private def quads (s : List Nat) : List Quad := do
  let a ← s
  let b ← s
  let c ← s
  let d ← s
  if a<b ∧ b<c ∧ c<d then [(a,b,c,d)] else []

private def row : Rule → List (Quad × Bool)
  | .seed _ q => [(q,false)]
  | .packet q ls => ls.map fun (i,b) => (packetQuad q i,b)
  | .denied s => (quads s).map fun q => (q,true)

private structure Input where
  atoms : Array Quad
  rules : List Rule
  sources : List (List Nat)
  targets : List (List Nat)
  support : List Nat
  cnf : String
  rup : String

private def quartet : List Nat → Except String Quad
  | [a,b,c,d] => .ok (a,b,c,d)
  | _ => .error "expected four labels"

private def decodeInput (text : String) : Except String Input := do
  let data ← Json.parse text
  let get (e : Json) (i : Nat) := e.getArrVal? i
  let ns (e : Json) := fromJson? (α:=List Nat) e
  let ints (e : Json) := fromJson? (α:=List Int) e
  let atomLists ← data.getObjValAs? (Array (List Nat)) "atoms"
  let atoms ← atomLists.mapM quartet
  let inputs ← (←data.getObjVal? "initial").getArr?
  let learned ← (←data.getObjVal? "learned").getArr?
  let mut cnf := s!"p cnf {atoms.size} {inputs.size}\n"
  let mut rules := #[]
  let mut src := #[]
  let mut dest := #[]
  for entry in inputs do
    let tag ← get entry 0
    let lits ← ints (←get entry 1)
    cnf := cnf ++ String.intercalate " " (lits.map toString ++ ["0"]) ++ "\n"
    let kind ← (←get tag 0).getStr?
    match kind with
    | "source" =>
      let hex ← ns (←get tag 1)
      let q ← quartet (←ns (←get tag 2))
      src := src.push hex
      rules := rules.push (.seed hex q)
    | "no_seven" =>
      let s ← ns (←get tag 1)
      dest := dest.push s
      rules := rules.push (.denied s)
    | "packet" | "parity" =>
      let labels ← if kind="packet" then ns (←get tag 2) else ns (←get tag 1)
      let q ← quartet (labels.erase 62)
      let keys := List.ofFn (packetQuad q)
      let sels ← lits.mapM fun l => do
        let some atom := atoms[l.natAbs-1]? | throw "invalid atom"
        let i := keys.idxOf atom
        if bound : i<5 then return (⟨i,bound⟩,decide (0<l)) else throw "literal outside packet"
      rules := rules.push (.packet q sels)
    | _ => throw "unknown clause role"
  let mut rup := ""
  for entry in learned do
    let i ← (←get entry 0).getNat?
    let ls ← ints (←get entry 1)
    let hs ← ns (←get entry 2)
    rup := rup ++ String.intercalate " " ([toString i] ++ ls.map toString ++ ["0"] ++ hs.map toString ++ ["0"]) ++ "\n"
  return ⟨atoms,rules.toList,src.toList.eraseDups,dest.toList.eraseDups,
    (atoms.toList.flatMap quadLabels).eraseDups.mergeSort,cnf,rup⟩

private meta def addValue (n : Name) {α : Type} [ToExpr α] (v : α) : MetaM Unit := do
  addDecl <| Declaration.defnDecl {
    name := n
    levelParams := []
    type := toTypeExpr α
    value := toExpr v
    hints := .regular 0
    safety := .safe
  }

elab "verify_replacement " source:str : command => do
  let ns ← getCurrNamespace
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let text ← IO.FS.readFile (dir / source.getString)
  Command.liftTermElabM do
    let .ok data := decodeInput text | throwError "invalid rooted repair certificate"
    let (_,ctx,_,pf) ← Mathlib.Tactic.Sat.fromLRATAux data.cnf data.rup (ns ++ `certificate)
    addDecl <| Declaration.defnDecl {
      name := ns ++ `formula
      levelParams := []
      type := mkConst ``Sat.Fmla
      value := ctx
      hints := .regular 0
      safety := .safe
    }
    addDecl <| Declaration.thmDecl {
      name := ns ++ `certificate
      levelParams := []
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ `formula)) (mkConst ``Sat.Clause.nil)
      value := pf
    }
    addValue (ns ++ `atoms) data.atoms
    addValue (ns ++ `rules) data.rules
    addValue (ns ++ `sources) data.sources
    addValue (ns ++ `targets) data.targets
    addValue (ns ++ `support) data.support

set_option maxRecDepth 5000 in
verify_replacement "replacement_packet_certificate.json"

set_option maxRecDepth 5000

noncomputable def quadAt (i : Nat) : Quad := atoms[i]?.getD (0,0,0,0)

noncomputable def decode : Sat.Literal → Quad × Bool
  | .pos i => (quadAt i,true)
  | .neg i => (quadAt i,false)

noncomputable def decodedClauses : List (List (Quad × Bool)) :=
  formula.map fun c => (c : List Sat.Literal).map decode

def Satisfies (d : Quad → Bool) (c : List (Quad × Bool)) : Prop :=
  ∃l∈c, d l.1=l.2

private theorem sat_of_member (d : Quad → Bool) {lit : Sat.Literal} {c : List Sat.Literal}
    (mem : lit∈c) (realized : d (decode lit).1 = (decode lit).2) :
    Sat.Valuation.satisfies (fun i => d (quadAt i)=true) c := by
  induction c with
  | nil => cases mem
  | cons head tail ih =>
    intro neg
    rcases List.mem_cons.mp mem with eq|rest
    · subst head
      cases lit with
      | pos i =>
        change ¬(d (quadAt i)=true) at neg
        change d (quadAt i)=true at realized
        exact (neg realized).elim
      | neg i =>
        change d (quadAt i)=false at realized
        change d (quadAt i)=true at neg
        simp [realized] at neg
    · exact ih rest

theorem no_assignment (d : Quad → Bool) : ¬∀c∈decodedClauses, Satisfies d c := by
  intro all
  apply certificate (fun i => d (quadAt i)=true)
  constructor
  intro c hc
  obtain ⟨lit,hl,value⟩ := all ((c : List Sat.Literal).map decode) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  obtain ⟨sourceLit,hs,rfl⟩ := List.mem_map.mp hl
  exact sat_of_member d hs value

private noncomputable def valid : Rule → Bool
  | .seed s q => sources.contains s && (quadLabels q).all s.contains
  | .packet (a,b,c,d) ls => decide (a<b ∧ b<c ∧ c<d ∧ d<62) &&
      [a,b,c,d].all support.contains &&
      allowed.all (fun w => ls.any fun (i,x) => bit w i == x)
  | .denied s => targets.contains s && decide (s.Nodup ∧ s.length=7) && s.all support.contains

set_option maxRecDepth 30000 in
private theorem same_rows : decodedClauses=rules.map row := by decide +kernel

set_option maxRecDepth 30000 in
private theorem valid_rows : rules.all valid = true := by decide +kernel

#print axioms certificate
#print axioms no_assignment


/-- The finite set of points carrying a list of public labels. -/
def placement (f : Nat→Point) (s : List Nat) : Finset Point := s.toFinset.image f

private def physical (f : Nat→Point) (q : Quad) : Bool :=
  defect (f q.1) (f q.2.1) (f q.2.2.1) (f q.2.2.2)

private theorem image_mem {f : Nat→Point} {s : List Nat} {i : Nat} (hi : i∈s) :
    f i ∈ placement f s := mem_image_of_mem _ (List.mem_toFinset.mpr hi)

private theorem reverse_defect (a b c d : Point) : defect d c b a = defect a b c d := by
  simp only [defect,quad_swap12,quad_swap23,quad_swap34]

private theorem angular_values (f : Nat→Point) (gp : GP (placement f support))
    (rays : ∀ i∈support, ∀ j∈support, i<j → j<62 → 0 < area (f 62) (f j) (f i))
    {a b c d : Nat} (asc : a<b ∧ b<c ∧ c<d ∧ d<62)
    (labels : [a,b,c,d].all support.contains = true) :
    ∃w∈allowed, ∀i, physical f (packetQuad (a,b,c,d) i)=bit w i := by
  have all (u) (hu : u∈[a,b,c,d]) : u∈support := List.contains_iff_mem.mp (List.all_eq_true.mp labels u hu)
  have ha := all a (by simp)
  have hb := all b (by simp)
  have hc := all c (by simp)
  have hd := all d (by simp)
  have packet := rooted_constraints gp (image_mem hd) (image_mem hc) (image_mem hb) (image_mem ha)
    (rays c hc d hd (by omega) (by omega)) (rays b hb d hd (by omega) (by omega))
    (rays a ha d hd (by omega) (by omega)) (rays b hb c hc (by omega) (by omega))
    (rays a ha c hc (by omega) (by omega)) (rays a ha b hb (by omega) (by omega))
  refine ⟨_,packet.1,?_⟩
  intro i
  fin_cases i
  · exact reverse_defect (f 62) (f d) (f c) (f b)
  · exact reverse_defect (f 62) (f d) (f c) (f a)
  · exact reverse_defect (f 62) (f d) (f b) (f a)
  · exact reverse_defect (f 62) (f c) (f b) (f a)
  · exact (reverse_defect (f d) (f c) (f b) (f a)).trans packet.2

private theorem sorted_quartets {ι : Type*} [LinearOrder ι] (f : ι→Point)
    (all : ∀a b c d, a≤b → b≤c → c≤d → 0≤four (f a) (f b) (f c) (f d))
    (a b c d : ι) : 0≤four (f a) (f b) (f c) (f d) := by
  have last (w x y z : ι) (wx : w≤x) (xy : x≤y) : 0≤four (f w) (f x) (f y) (f z) := by
    rcases le_total y z with yz|zy
    · exact all w x y z wx xy yz
    rcases le_total x z with xz|zx
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using all w x z y wx xz zy
    rcases le_total w z with wz|zw
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using all w z x y wz zx xy
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using all z w x y zw wx xy
  wlog ab : a≤b generalizing a b
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using this b a (le_of_not_ge ab)
  rcases le_total b c with bc|cb
  · exact last a b c d ab bc
  rcases le_total a c with ac|ca
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using last a c b d ac cb
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using last c a b d ca ab

private theorem convex_of_quads {f : Nat→Point} {s : List Nat}
    (good : ∀q∈quads s, physical f q=false) : E107AdjacentHull.Poly (placement f s) := by
  intro p hp q hq r hr t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
  let X := {i : Nat // i∈s}
  apply sorted_quartets (fun x : X => f x.val) _ ⟨i,List.mem_toFinset.mp hi⟩ ⟨j,List.mem_toFinset.mp hj⟩
    ⟨k,List.mem_toFinset.mp hk⟩ ⟨l,List.mem_toFinset.mp hl⟩
  intro a b c d ab bc cd
  rcases ab.eq_or_lt with rfl|ab
  · simp [four,area]
  rcases bc.eq_or_lt with rfl|bc
  · simp [four,area,mul_comm]
  rcases cd.eq_or_lt with rfl|cd
  · simp [four,area,mul_comm]
  have qab : a.val < b.val := ab
  have qbc : b.val < c.val := bc
  have qcd : c.val < d.val := cd
  have mem : (a.val,b.val,c.val,d.val) ∈ quads s := by
    simp only [quads,List.bind_eq_flatMap,List.mem_flatMap]
    exact ⟨a.val,a.property,b.val,b.property,c.val,c.property,d.val,d.property,by simp [qab,qbc,qcd]⟩
  simpa only [physical,defect,decide_eq_false_iff_not,not_lt] using good _ mem

/-- For any rational placement of the 21 labels in general position, the
67 indicated convex hexagons and the specified angular order at 62 force
at least one of the six listed seven-sets to be convex. -/
theorem replacement_forces_heptagon (f : Nat→Point) (gp : GP (placement f support))
    (injective : Set.InjOn f (support.toFinset : Set Nat))
    (rays : ∀ i∈support, ∀ j∈support, i<j → j<62 → 0 < area (f 62) (f j) (f i))
    (seeds : ∀s∈sources, E107AdjacentHull.Poly (placement f s)) :
    ∃s∈targets, (placement f s).card=7 ∧ E107AdjacentHull.Poly (placement f s) := by
  by_contra none
  apply no_assignment (physical f)
  rw [same_rows]
  intro clause hcl
  obtain ⟨rule,hrule,rfl⟩ := List.mem_map.mp hcl
  have ok := List.all_eq_true.mp valid_rows rule hrule
  cases rule with
  | seed s q =>
    obtain ⟨a,b,c,d⟩ := q
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem] at ok
    have inS (i) (hi : i∈[a,b,c,d]) : f i∈placement f s :=
      image_mem (List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 i hi))
    have nonneg := seeds _ ok.1 _ (inS a (by simp)) _ (inS b (by simp))
      _ (inS c (by simp)) _ (inS d (by simp))
    exact ⟨_,List.mem_singleton_self _,decide_eq_false nonneg.not_gt⟩
  | packet q ls =>
    obtain ⟨a,b,c,d⟩ := q
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨w,hw,law⟩ := angular_values f gp rays ok.1.1 ok.1.2
    obtain ⟨⟨i,x⟩,mem,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.2 w hw)
    exact ⟨(packetQuad (a,b,c,d) i,x),List.mem_map.mpr ⟨(i,x),mem,rfl⟩,(law i).trans (beq_iff_eq.mp hx)⟩
  | denied s =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
    have incl {i : Nat} (hi : i∈s.toFinset) : i∈support.toFinset :=
      List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 i (List.mem_toFinset.mp hi)))
    have size : (placement f s).card=7 := by
      rw [placement,card_image_of_injOn (injective.mono (fun _ hi => incl hi)),
        List.toFinset_card_of_nodup ok.1.2.1,ok.1.2.2]
    by_contra all
    apply none
    refine ⟨s,ok.1.1,size,convex_of_quads ?_⟩
    intro q hq
    apply Bool.eq_false_iff.mpr
    intro h
    exact all ⟨(q,true),List.mem_map.mpr ⟨q,hq,rfl⟩,h⟩

set_option maxRecDepth 30000 in
/-- Dimensions and source sizes of the public replacement certificate. -/
theorem certificate_sizes :
    atoms.size=410 ∧ formula.length=417 ∧ support.length=21 ∧
    sources.length=67 ∧ targets.length=6 ∧
    (sources.all (fun s => decide (s.Nodup ∧ s.length=6) && s.all support.contains))=true := by
  decide +kernel

#print axioms certificate_sizes
#print axioms replacement_forces_heptagon

end E107RootedReplacement
