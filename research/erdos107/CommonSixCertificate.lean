import CommonSixCap

/-! # Kernel refutation for a cap outside both swap labels

The file stores interpreted input-rule indices and reverse unit propagation
deductions. The kernel checks the validity and projection to literals of each
input before checking the refutation. The same contradiction covers all
twelve interior positions of the exchanged pair.
-/
namespace E107CommonSixCap
open Lean Elab Command Meta
open E107MutationSaturation E107StationaryChains

private abbrev Reader := StateT Nat (Except String)
private partial def uint (bytes : ByteArray) (acc shift : Nat := 0) : Reader Nat := do
  let n ← get
  let some b := bytes[n]? | throw "incomplete number"
  set (n+1)
  let k := b.toNat
  let next := acc ||| ((k%128) <<< shift)
  if k<128 then return next
  uint bytes next (shift+7)
private def sequence (bytes : ByteArray) : Reader (Array Nat) := do
  let count ← uint bytes
  if count>bytes.size then throw "invalid record length"
  let mut xs := #[]
  for _ in [:count] do xs := xs.push (←uint bytes)
  return xs
private def label (n : Nat) : Except String I := if h:n<17 then .ok ⟨n,h⟩ else .error "invalid point label"
private def gap (n : Nat) : Except String Gap := if h:n<16 then .ok ⟨n,h⟩ else .error "invalid gap label"
private def rule (xs : List Nat) : Except String Rule := do
  match xs with
  | [0] => return .pick
  | [1,i,j] => return .distinct (←gap i) (←gap j)
  | [2,j,i] => return .before (←gap j) (←label i)
  | [3,j,i] => return .after (←gap j) (←label i)
  | [4,a,b,c,d] => return .four (←label a) (←label b) (←label c) (←label d)
  | [5,a,b,c,d] => return .stop (←label a) (←label b) (←label c) (←label d)
  | [6,k,a,b,c,d] => return .extend k (←label a) (←label b) (←label c) (←label d)
  | [7,a,b,c,m] => return .threeSix (←label a) (←label b) (←label c) (←label m)
  | [8,a,b,c,i,j] => return .fourFive (←label a) (←label b) (←label c) (←label i) (←label j)
  | [9,a,b,c,d,e,f] => return .common (←label a) (←label b) (←label c) (←label d) (←label e) (←label f)
  | _ => throw "unknown rule"

private structure Trace where
  rules : Array Rule
  bases : Array (Array Int)
  learned : Array (Array Int × Array Int)

private def literal : Sat.Literal → Int
  | .pos i => (i+1:Nat)
  | .neg i => -((i+1:Nat):Int)
private def readTrace (bytes : ByteArray) : Reader Trace := do
  for k in [67,83,54,1] do
    if (←uint bytes) != k then throw "invalid header"
  let nr ← uint bytes
  let nd ← uint bytes
  if nr==0 || nd==0 || nr+nd>bytes.size then throw "invalid counts"
  let mut rs := #[]
  let mut rows := #[]
  let mut learned := #[]
  for _ in [:nr] do
    let r ← liftM (rule (←sequence bytes).toList)
    rs := rs.push r
    rows := rows.push ((r.row.map literal).toArray)
  for j in [:nd] do
    let lits ← sequence bytes
    let refs ← sequence bytes
    if refs.any (· ≥ nr+j) then throw "forward reference"
    let row := lits.map fun (code : Nat) =>
      let v : Int := ((code/2+1 : Nat) : Int)
      if code%2=0 then v else -v
    learned := learned.push (row,refs.map fun i=>((i+1:Nat):Int))
  if (←get) != bytes.size then throw "trailing data"
  return ⟨rs,rows,learned⟩

def Interpreted (f : Sat.Fmla) : Prop := ∀ c∈f, ∃r : Rule, r.valid ∧ c=r.row

theorem input_rule (c : Sat.Clause) (r : Rule) (h : decide r.valid=true) (eq : c=r.row) :
    Interpreted (Sat.Fmla.one c) := by
  intro x hx
  obtain rfl : x=c := List.mem_singleton.mp hx
  exact ⟨r,of_decide_eq_true h,eq⟩
theorem add_rules (f g : Sat.Fmla) (left : Interpreted f) (right : Interpreted g) : Interpreted (f.and g) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (left x) (right x)

private meta partial def inputs (rs : Array Rule) (f : Expr) (lo hi : Nat) : MetaM Expr := do
  if hi-lo=1 then
    let row := f.appArg!
    return mkApp4 (mkConst ``input_rule) row (toExpr rs[lo]!) (←mkEqRefl (mkConst ``Bool.true)) (←mkEqRefl row)
  let mid := lo+(hi-lo)/2
  let left := f.appFn!.appArg!
  let right := f.appArg!
  let value := mkApp4 (mkConst ``add_rules) left right
    (←inputs rs left lo mid) (←inputs rs right mid hi)
  if 12≤hi-lo && hi-lo<32 then
    let name := ((`E107CommonSixCap.inputBlock).num lo).num hi
    addDecl <| .thmDecl { name, levelParams:=[], type:=mkApp (mkConst ``Interpreted) f, value }
    return mkConst name
  return value

private meta partial def sourceDB (bases : Array (Array Int)) (ctx : Expr)
    (lo hi : Nat) (f p : Expr) (db : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    MetaM (Std.HashMap Nat Mathlib.Tactic.Sat.Clause) := do
  if hi-lo=1 then
    let row := f.appArg!
    let name := (`E107CommonSixCap.source).num (lo+1)
    let proof := mkApp3 (mkConst ``Sat.Fmla.proof_of_subsumes) ctx row p
    addDecl <| .thmDecl {name,levelParams:=[],type:=mkApp2 (mkConst ``Sat.Fmla.proof) ctx row,value:=proof}
    return db.insert (lo+1) {lits:=bases[lo]!,expr:=row,proof:=mkConst name}
  let mut use := p
  if 8 ≤ hi-lo then
    let name := ((`E107CommonSixCap.subformula).num lo).num hi
    addDecl <| .thmDecl {name,levelParams:=[],type:=mkApp2 (mkConst ``Sat.Fmla.subsumes) ctx f,value:=p}
    use := mkConst name
  let mid := lo+(hi-lo)/2
  let l := f.appFn!.appArg!
  let r := f.appArg!
  let db ← sourceDB bases ctx lo mid l (mkApp4 (mkConst ``Sat.Fmla.subsumes_left) ctx l r use) db
  sourceDB bases ctx mid hi r (mkApp4 (mkConst ``Sat.Fmla.subsumes_right) ctx l r use) db

private meta def compileTrace (t : Trace) : MetaM Unit := do
  let ns := `E107CommonSixCap
  let src := Mathlib.Tactic.Sat.buildConj t.bases 0 t.bases.size
  addDecl <| Declaration.defnDecl {
    name:=ns ++ `formula, levelParams:=[], type:=mkConst ``Sat.Fmla,
    value:=src, hints:=.regular 0, safety:=.safe }
  let ctx := mkConst (ns ++ `formula)
  let sound ← inputs t.rules src 0 t.rules.size
  addDecl <| .thmDecl { name:=ns ++ `all_sources, levelParams:=[], type:=mkApp (mkConst ``Interpreted) ctx, value:=sound }
  let self := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
  let mut db ← sourceDB t.bases ctx 0 t.bases.size src self {}
  for j in [:t.learned.size] do
    let (lits,refs) := t.learned[j]!
    let n := t.bases.size+j+1
    let clause := Mathlib.Tactic.Sat.buildClause lits
    let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits refs ctx clause | throwError "invalid deduction {j}"
    let name := if lits.isEmpty then ns ++ `refutation else (ns ++ `deduction).num n
    addDecl <| .thmDecl { name,levelParams:=[],type:=mkApp2 (mkConst ``Sat.Fmla.proof) ctx clause,value:=proof }
    if lits.isEmpty then return
    db := db.insert n {lits,expr:=clause,proof:=mkConst name}
  throwError "no empty clause"

elab "check_shared_six" : command => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let bytes ← IO.FS.readBinFile (dir / "common_six_cap.rup")
  let .ok (trace,_) := (readTrace bytes).run 0 | throwError "invalid shared-cap certificate"
  Command.liftTermElabM <| compileTrace trace

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false in
check_shared_six

/-- A single six-cap serves both sixteen-point deletions. No realizability
assumption is needed once the stationary chain model supplies its bounds. -/
theorem shared_six (s : Gap) (w : Word 17) (M : ChainModel w) (hs : 2 ≤ s.val ∧ s.val ≤ 13)
    (left : ∀ i, i < s.castSucc → w i s.castSucc s.succ=false)
    (right : ∀ i, s.succ < i → w s.castSucc s.succ i=true) (avoidFour : EveryFour w s) :
    SharedSix w s := by
  by_contra no
  apply refutation (valuation s w M)
  constructor
  intro c hc
  obtain ⟨r,valid,rfl⟩ := all_sources c hc
  exact valid_row M hs left right avoidFour no r valid

/-- In any ordered real chart with a single interior descent, either some
seven labels are in convex position or the two dropouts share a strict six-cap,
provided every four-cup uses both members of the descent. -/
theorem ordered_plane (p : I → Point) (hx : StrictMono fun i=>(p i).1)
    (nz : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (s : Gap) (hs : 2 ≤ s.val ∧ s.val ≤ 13)
    (left : ∀ i, i < s.castSucc → orient (p i) (p s.castSucc) (p s.succ) < 0)
    (right : ∀ i, s.succ < i → 0 < orient (p s.castSucc) (p s.succ) (p i))
    (four : EveryFour (word p) s) :
    HasSeven p ∨ ∃ f : Fin 6 ↪o I, (∀i, f i ≠ s.castSucc ∧ f i ≠ s.succ) ∧ Negative (p ∘ f) := by
  by_cases yes : HasSeven p
  · exact Or.inl yes
  obtain ⟨model⟩ := model_of_avoidance p hx nz yes
  obtain ⟨f,away,steps⟩ := shared_six s _ model hs
    (fun i hi=>decide_eq_false (left i hi).not_gt) (fun i hi=>decide_eq_true (right i hi)) four
  refine Or.inr ⟨f,away,?_⟩
  have all := all_turns (packet p hx) f.strictMono steps
  intro i j k ij jk
  exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (all i j k ij jk)))
    (nz _ _ _ (f.strictMono ij) (f.strictMono jk))

#print axioms shared_six
#print axioms ordered_plane
end E107CommonSixCap
