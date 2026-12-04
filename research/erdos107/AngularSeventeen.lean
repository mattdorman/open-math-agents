import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Sat.FromLRAT

/-! # Four consecutive positives or a seven-vertex polygon pattern

This file verifies the 17-label instance of Jineon Baek's four-cap theorem,
with the two signs exchanged (arXiv:2206.04260). The coloring of increasing
triples is arbitrary. The alternatives are two consecutive positive turns,
five consecutive negative turns, or four consecutive negative turns plus a
positive triple with the same extremities. The intermediate point in the
last alternative may belong to the negative path in an abstract coloring.

The accompanying binary certificate lists the interpreted source clauses
and their unit-propagation deductions. The kernel checks each source and
each inference. The terminal clause is empty. The generator reproduces the
certificate with the CaDiCaL distributed with the pinned toolchain.
-/

namespace E107AngularSeventeen

abbrev I := Fin 17

/-- The signs along successive triples of an ordered path. -/
def Consecutive {k : Nat} (w : I → I → I → Prop) (f : Fin (k+2) → I) : Prop :=
  ∀ i : Fin k, w (f i.castSucc.castSucc) (f i.succ.castSucc) (f i.succ.succ)

def Alternative (w : I → I → I → Prop) : Prop :=
  (∃ f : Fin 4 ↪o I, Consecutive w f) ∨
  (∃ f : Fin 7 ↪o I, Consecutive (fun i j k => ¬w i j k) f) ∨
  ∃ (f : Fin 6 ↪o I) (m : I), Consecutive (fun i j k => ¬w i j k) f ∧
    f 0 < m ∧ m < f 5 ∧ w (f 0) m (f 5)

inductive Atom where
  | red (a b c : I)
  | into (b c : I)
  | reach (k : Nat) (a b c : I)
  deriving DecidableEq, Inhabited, Lean.ToExpr

inductive Rule where
  | entering (a b c : I)
  | consecutive (a b c : I)
  | extend (k : Nat) (a b c d : I)
  | opposite (a b c m : I)
  deriving DecidableEq, Inhabited, Lean.ToExpr

abbrev Lit := Atom × Bool
def capLiteral (k : Nat) (a b c : I) : Lit :=
  if k=0 then (.red a b c,false) else (.reach k a b c,true)
def complement (l : Lit) : Lit := (l.1,!l.2)

def Rule.row : Rule → List Lit
  | .entering a b c => [(.red a b c,false),(.into b c,true)]
  | .consecutive a b c => [(.red a b c,false),(.into a b,false)]
  | .extend k a b c d =>
    let first := complement (capLiteral k a b c)
    if k=3 then [first,(.red b c d,true)] else [first,(.red b c d,true),capLiteral (k+1) a c d]
  | .opposite a b c m => [complement (capLiteral 3 a b c),(.red a m c,false)]

def Rule.valid : Rule → Prop
  | .entering a b c | .consecutive a b c => a<b ∧ b<c
  | .extend k a b c d => k≤3 ∧ a<b ∧ b<c ∧ c<d
  | .opposite a b c m => a<b ∧ b<c ∧ a<m ∧ m<c
instance (r : Rule) : Decidable r.valid := by cases r <;> unfold Rule.valid <;> infer_instance

def Accepts (assignment : Atom → Prop) (l : Lit) : Prop :=
  if l.2 then assignment l.1 else ¬assignment l.1

/-- Reachability by k+3 increasing vertices with negative successive turns,
recording the first vertex and the final pair. -/
def CapEnd (w : I → I → I → Prop) : Nat → I → I → I → Prop
  | 0, a, b, c => a<b ∧ b<c ∧ ¬w a b c
  | k+1, a, b, c => ∃ u, CapEnd w k a u b ∧ b<c ∧ ¬w u b c

def meaning (w : I → I → I → Prop) : Atom → Prop
  | .red a b c => w a b c
  | .into b c => ∃ a, a<b ∧ w a b c
  | .reach k a b c => CapEnd w k a b c

private theorem accept_complement {d : Atom → Prop} {l : Lit} :
    Accepts d (complement l) ↔ ¬Accepts d l := by
  rcases l with ⟨a,b⟩
  cases b <;> simp [Accepts,complement]

private theorem accept_cap (w) (k : Nat) (a b c : I) (ab : a<b) (bc : b<c) :
    Accepts (meaning w) (capLiteral k a b c) ↔ CapEnd w k a b c := by
  cases k <;> simp [capLiteral,Accepts,meaning,CapEnd,ab,bc]

private theorem four {w} {a b c d : I} (ab:a<b) (bc:b<c) (cd:c<d)
    (h : w a b c) (g : w b c d) : Alternative w := by
  let f : Fin 4 → I := ![a,b,c,d]
  have mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> first | exact ab | exact bc | exact cd)
  refine Or.inl ⟨OrderEmbedding.ofStrictMono f mono,?_⟩
  intro i
  fin_cases i <;> first | exact h | exact g

private theorem six {w} {a b c m : I} (p : CapEnd w 3 a b c)
    (am:a<m) (mc:m<c) (red:w a m c) : Alternative w := by
  obtain ⟨t,earlier,bc,tbc⟩ := p
  obtain ⟨s,earlier,tb,stb⟩ := earlier
  obtain ⟨r,initial,st,rst⟩ := earlier
  obtain ⟨ar,rs,ars⟩ := initial
  let f : Fin 6 → I := ![a,r,s,t,b,c]
  have mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> first | exact ar | exact rs | exact st | exact tb | exact bc)
  refine Or.inr (Or.inr ⟨OrderEmbedding.ofStrictMono f mono,m,?_,am,mc,red⟩)
  intro i
  fin_cases i <;> first | exact ars | exact rst | exact stb | exact tbc

private theorem seven {w} {a b c : I} (p : CapEnd w 4 a b c) : Alternative w := by
  obtain ⟨u,earlier,bc,ubc⟩ := p
  obtain ⟨t,earlier,ub,tub⟩ := earlier
  obtain ⟨s,earlier,tu,stu⟩ := earlier
  obtain ⟨r,initial,st,rst⟩ := earlier
  obtain ⟨ar,rs,ars⟩ := initial
  let f : Fin 7 → I := ![a,r,s,t,u,b,c]
  have mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> first | exact ar | exact rs | exact st | exact tu | exact ub | exact bc)
  refine Or.inr (Or.inl ⟨OrderEmbedding.ofStrictMono f mono,?_⟩)
  intro i
  fin_cases i <;> first | exact ars | exact rst | exact stu | exact tub | exact ubc

/-- Every input clause is satisfied by its chain interpretation if the three
desired alternatives are all absent. -/
theorem valid_rule {w : I → I → I → Prop} (avoid : ¬Alternative w) (r : Rule) (valid : r.valid) :
    ∃ l ∈ r.row, Accepts (meaning w) l := by
  classical
  cases r with
  | entering a b c =>
    obtain ⟨ab,_⟩ := valid
    by_cases h : w a b c
    · exact ⟨(.into b c,true),by simp [Rule.row],⟨a,ab,h⟩⟩
    · exact ⟨(.red a b c,false),by simp [Rule.row],h⟩
  | consecutive a b c =>
    obtain ⟨ab,bc⟩ := valid
    by_cases h : w a b c
    · refine ⟨(.into a b,false),by simp [Rule.row],?_⟩
      rintro ⟨i,ia,pos⟩
      exact avoid (four ia ab bc pos h)
    · exact ⟨(.red a b c,false),by simp [Rule.row],h⟩
  | extend k a b c d =>
    obtain ⟨_,ab,bc,cd⟩ := valid
    by_cases endHere : CapEnd w k a b c
    · by_cases positive : w b c d
      · exact ⟨(.red b c d,true),by simp [Rule.row]; split <;> simp,positive⟩
      · have next : CapEnd w (k+1) a c d := ⟨b,endHere,cd,positive⟩
        by_cases final : k=3
        · subst k; exact (avoid (seven next)).elim
        · exact ⟨capLiteral (k+1) a c d,by simp [Rule.row,final],(accept_cap w _ _ _ _ (ab.trans bc) cd).mpr next⟩
    · exact ⟨complement (capLiteral k a b c),by simp [Rule.row]; split <;> simp,
        accept_complement.mpr (fun h => endHere ((accept_cap w _ _ _ _ ab bc).mp h))⟩
  | opposite a b c m =>
    obtain ⟨ab,bc,am,mc⟩ := valid
    by_cases reachable : CapEnd w 3 a b c
    · exact ⟨(.red a m c,false),by simp [Rule.row],fun h => avoid (six reachable am mc h)⟩
    · exact ⟨complement (capLiteral 3 a b c),by simp [Rule.row],
        accept_complement.mpr (fun h => reachable ((accept_cap w _ _ _ _ ab bc).mp h))⟩


open Lean Lean.Meta Elab Command
open Std.Internal

private abbrev Reader := StateT Nat (Except String)
private partial def varint (data : ByteArray) (value shift : Nat := 0) : Reader Nat := do
  let i ← get
  let some b := data[i]? | throw "incomplete integer"
  set (i+1)
  let n := b.toNat
  let v := value ||| ((n%128) <<< shift)
  if n < 128 then return v
  varint data v (shift+7)

private def sequence (data : ByteArray) : Reader (Array Nat) := do
  let count ← varint data
  if count > data.size then throw "invalid record length"
  let mut out := #[]
  for _ in [:count] do out := out.push (← varint data)
  return out

private def finLabel (n : Nat) : Except String I :=
  if h:n<17 then return ⟨n,h⟩ else throw "invalid point label"

private def parseAtom (xs : List Nat) : Except String Atom := do
  match xs with
  | [0,a,b,c] => return .red (← finLabel a) (← finLabel b) (← finLabel c)
  | [1,b,c] => return .into (← finLabel b) (← finLabel c)
  | [2,k,a,b,c] => return .reach k (← finLabel a) (← finLabel b) (← finLabel c)
  | _ => throw "invalid atom"

private def parseRule (xs : List Nat) : Except String Rule := do
  match xs with
  | [0,a,b,c] => return .entering (← finLabel a) (← finLabel b) (← finLabel c)
  | [1,a,b,c] => return .consecutive (← finLabel a) (← finLabel b) (← finLabel c)
  | [2,k,a,b,c,d] => return .extend k (← finLabel a) (← finLabel b) (← finLabel c) (← finLabel d)
  | [3,a,b,c,m] => return .opposite (← finLabel a) (← finLabel b) (← finLabel c) (← finLabel m)
  | _ => throw "invalid source rule"

private structure Trace where
  atoms : Array Atom
  rules : Array Rule
  bases : Array (Array Int)
  learned : Array (Array Int × Array Int)

private def readTrace (data : ByteArray) : Reader Trace := do
  for byte in [69,49,55,1] do
    if (← varint data) != byte then throw "invalid certificate header"
  let na ← varint data
  let nr ← varint data
  let n ← varint data
  if na != 1563 || nr != 5868 || n != 24412 then throw "unexpected certificate size"
  let mut atoms := #[]
  let mut rules := #[]
  let mut bases := #[]
  let mut learned := #[]
  for _ in [:na] do atoms := atoms.push (← liftM (parseAtom (← sequence data).toList))
  for _ in [:nr] do rules := rules.push (← liftM (parseRule (← sequence data).toList))
  for i in [:n] do
    let codes ← sequence data
    let mut row := #[]
    for code in codes do
      if code ≥ 2*na then throw "invalid literal"
      let x : Int := code/2+1
      row := row.push (if code%2=0 then x else -x)
    let hints ← sequence data
    if i < nr then
      if !hints.isEmpty then throw "unexpected input hints"
      bases := bases.push row
    else
      if hints.any (· ≥ i) then throw "forward reference"
      learned := learned.push (row,hints.map fun j => ((j+1 : Nat) : Int))
  if (← get) != data.size then throw "unexpected trailing data"
  return ⟨atoms,rules,bases,learned⟩

def unpackLiteral (a : Nat → Atom) : Sat.Literal → Lit
  | .pos i => (a i,true)
  | .neg i => (a i,false)

def Interpreted (a : Nat → Atom) (f : Sat.Fmla) : Prop :=
  ∀ c ∈ f, ∃ r : Rule, r.valid ∧ (c : List Sat.Literal).map (unpackLiteral a) = r.row

theorem one_rule (a : Nat → Atom) (c : Sat.Clause) (r : Rule)
    (ok : (decide r.valid && decide ((c : List Sat.Literal).map (unpackLiteral a)=r.row)) = true) :
    Interpreted a (Sat.Fmla.one c) := by
  intro cl member
  obtain rfl : cl=c := List.mem_singleton.mp member
  exact ⟨r,by simpa only [Bool.and_eq_true,decide_eq_true_eq] using ok⟩

theorem combine_rules (a : Nat → Atom) (f g : Sat.Fmla) (left : Interpreted a f) (right : Interpreted a g) :
    Interpreted a (f.and g) := by
  intro c member
  exact (List.mem_append.mp member).elim (left c) (right c)

private theorem sat_member {v : Sat.Valuation} {l c} (hl : l∈(c : List Sat.Literal)) (truth : ¬v.neg l) :
    v.satisfies c := by
  induction c with
  | nil => cases hl
  | cons head tail ih =>
    intro neg
    rcases List.mem_cons.mp hl with rfl|rest
    · exact (truth neg).elim
    · exact ih rest

private theorem actual {w : I → I → I → Prop} {a : Nat → Atom} {f : Sat.Fmla}
    (avoid : ¬Alternative w) (supported : Interpreted a f) :
    Sat.Valuation.satisfies_fmla (fun i => meaning w (a i)) f := by
  classical
  constructor
  intro c hc
  obtain ⟨r,valid,eq⟩ := supported c hc
  obtain ⟨l,hl,yes⟩ := valid_rule avoid _ valid
  rw [←eq] at hl
  obtain ⟨lit,hit,rfl⟩ := List.mem_map.mp hl
  apply sat_member hit
  cases lit with
  | pos i => exact fun no => no yes
  | neg i => exact yes

/-- A numerical lookup assembled from closed functions; only the selected
half of each comparison is reduced. -/
def branchAtom (mid : Nat) (l r : Nat → Atom) (i : Nat) : Atom := if i<mid then l i else r i
def fixedAtom (v : Atom) (_ : Nat) : Atom := v

private meta partial def mapAtoms (data : Array Atom) (lo hi : Nat) : Expr :=
  if hi-lo ≤ 1 then mkApp (mkConst ``fixedAtom) (toExpr data[lo]!)
  else
    let mid := (lo+hi)/2
    mkApp3 (mkConst ``branchAtom) (mkNatLit mid) (mapAtoms data lo mid) (mapAtoms data mid hi)

private meta partial def interpretRows (a : Expr) (rules : Array Rule) (formula : Expr) (lo hi : Nat) : MetaM Expr := do
  if hi-lo = 1 then
    return mkApp4 (mkConst ``one_rule) a formula.appArg! (toExpr rules[lo]!) (← mkEqRefl (mkConst ``Bool.true))
  let mid := lo+(hi-lo)/2
  let left := formula.appFn!.appArg!
  let right := formula.appArg!
  let value := mkAppN (mkConst ``combine_rules) #[a,left,right,
    ← interpretRows a rules left lo mid, ← interpretRows a rules right mid hi]
  if 12 ≤ hi-lo && hi-lo < 32 then
    let nm := ((`E107AngularSeventeen.sourceBlock).num lo).num hi
    addDecl <| Declaration.thmDecl {
      name := nm, levelParams := [], type := mkApp2 (mkConst ``Interpreted) a formula, value }
    return mkConst nm
  return value

private meta def checkTrace (t : Trace) : MetaM Unit := do
  let ns := `E107AngularSeventeen
  addDecl <| Declaration.defnDecl {
    name := ns ++ `atomAt, levelParams := [],
    type := mkForall `i .default (mkConst ``Nat) (mkConst ``Atom), value := mapAtoms t.atoms 0 t.atoms.size,
    hints := .regular 0, safety := .safe }
  let a := mkConst (ns ++ `atomAt)
  let f := Mathlib.Tactic.Sat.buildConj t.bases 0 t.bases.size
  addDecl <| Declaration.defnDecl {
    name := ns ++ `formula,levelParams := [],type := mkConst ``Sat.Fmla,
    value := f,hints := .regular 0,safety := .safe }
  let ctx := mkConst (ns ++ `formula)
  let meaningProof ← interpretRows a t.rules f 0 t.bases.size
  addDecl <| Declaration.thmDecl {
    name := ns ++ `all_sources,levelParams := [],type := mkApp2 (mkConst ``Interpreted) a ctx,
    value := meaningProof }
  let p := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
  let mut db := (Mathlib.Tactic.Sat.buildClauses t.bases ctx 0 t.bases.size f p default).2
  for j in [:t.bases.size] do
    let i := j+1
    let some c := db[i]? | throwError "missing source"
    let name := (ns ++ `input).num i
    addDecl <| Declaration.thmDecl {
      name, levelParams := [],type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx c.expr,value := c.proof }
    db := db.insert i {c with proof := mkConst name}
  for j in [:t.learned.size] do
    let (lits,hints) := t.learned[j]!
    let i := t.bases.size+j+1
    let cl := Mathlib.Tactic.Sat.buildClause lits
    let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits hints ctx cl | throwError "invalid deduction"
    let name := if lits.isEmpty then ns ++ `certificate else (ns ++ `deduction).num i
    addDecl <| Declaration.thmDecl {
      name, levelParams := [], type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx cl, value := proof }
    if lits.isEmpty then return
    db := db.insert i {lits := lits,expr := cl,proof := mkConst name}
  throwError "empty clause missing"

elab "check_ordered_seventeen" : command => do
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let bytes ← IO.FS.readBinFile (folder / "angular_seventeen.rup")
  let .ok (input,_) := (readTrace bytes).run 0 | throwError "invalid certificate data"
  Command.liftTermElabM <| checkTrace input

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false in
check_ordered_seventeen

theorem alternatives (w : I → I → I → Prop) : Alternative w := by
  classical
  by_contra avoid
  exact certificate (fun i => meaning w (atomAt i)) (actual avoid all_sources)

#print axioms alternatives
end E107AngularSeventeen
