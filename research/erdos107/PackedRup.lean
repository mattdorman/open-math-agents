import ManyWedgeCertificate

/-! # Kernel replay of packed reverse-unit-propagation certificates

A RUP1 part begins with ASCII RUP1, a last-part byte (0 or 1), and
the previous clause ID. Each record gives the literal count, ZigZag
literals, the positive hint count, and ZigZag differences of hint IDs,
starting from the current clause ID. All integers following the flag
are canonical unsigned base-128 varints below 2^63. The next part
appends .1, .2, and so on to the original name. The last record of the
last part must derive the empty clause.

The verifier retains one part at a time and submits every decoded
addition to the same kernel proof builder as the text LRAT reader. -/
open private E107ManyWedgeCertificate.sourceDB E107ManyWedgeCertificate.report from ManyWedgeCertificate

namespace E107PackedRup
open Lean Elab Command Meta

private abbrev Reader := StateT Nat (Except String)

private def octet (data : ByteArray) : Reader Nat := do
  let pos ← get
  let some byte := data[pos]? | throw "unexpected end of part"
  set (pos+1)
  return byte.toNat

private def uint (data : ByteArray) : Reader Nat := do
  let mut value := 0
  for k in [:9] do
    let b ← octet data
    value := value ||| ((b%128) <<< (7*k))
    if b<128 then
      if k>0 && b==0 then throw "noncanonical varint"
      return value
  throw "oversized varint"

private def signed (value : Nat) : Int :=
  if value%2=0 then (value/2 : Nat) else -((value/2 : Nat) : Int)-1

private def header (data : ByteArray) (previous : Nat) : Reader Bool := do
  for b in [82,85,80,49] do
    unless (←octet data)==b do throw "bad RUP1 magic"
  let flag ← octet data
  if flag>1 then throw "invalid final-part flag"
  unless (←uint data)==previous do throw "part starts at the wrong clause ID"
  if (←get)==data.size then throw "empty part"
  return flag==1

private def record (data : ByteArray) (id varCount : Nat) : Reader (Array Int × Array Int) := do
  if id≥2^63 then throw "oversized clause ID"
  let nl ← uint data
  if nl > data.size-(←get) then throw "invalid literal count"
  let mut lits := #[]
  for _ in [:nl] do
    let v := signed (←uint data)
    unless 0<v.natAbs && v.natAbs≤varCount do throw "literal outside the DIMACS variables"
    lits := lits.push v
  let nh ← uint data
  unless 0<nh && nh≤data.size-(←get) do throw "invalid hint count"
  let mut hints := #[]
  let mut previous : Int := id
  for _ in [:nh] do
    previous := previous + signed (←uint data)
    unless 0<previous && previous<(id:Int) do throw "hint must refer to a previous positive clause ID"
    hints := hints.push previous
  return (lits,hints)

private def partPath (base : System.FilePath) (index : Nat) : System.FilePath :=
  if index=0 then base else System.FilePath.mk s!"{base}.{index}"

private meta def replay (ns : Name) (cnf : String) (path : System.FilePath) : MetaM Unit := do
  let .success _ (varCount, bases) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,cnf.startPos⟩
    | throwError "invalid DIMACS formula"
  if bases.isEmpty then throwError "empty source formula"
  let source := Mathlib.Tactic.Sat.buildConj bases 0 bases.size
  let ctx := mkConst (ns ++ `formula)
  addDecl <| .defnDecl {
    name := ns ++ `formula, levelParams := [], type := mkConst ``Sat.Fmla,
    value := source, hints := .regular 0, safety := .safe }
  E107ManyWedgeCertificate.report s!"Checking {bases.size} source projections"
  let mut db ← E107ManyWedgeCertificate.sourceDB ns bases ctx 0 bases.size source
    (mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx) {}
  let mut previous := bases.size
  let mut part := 0
  while true do
    let file := partPath path part
    let data ← IO.FS.readBinFile file
    let (last,initial) ← match (header data previous).run 0 with
      | .ok pair => pure pair
      | .error why => throwError "packed RUP part {part}: {why}"
    let mut pos := initial
    while pos<data.size do
      let id := previous+1
      let ((lits,hints),next) ← match (record data id varCount).run pos with
        | .ok pair => pure pair
        | .error why => throwError "packed RUP clause {id} in part {part}: {why}"
      pos := next
      if lits.isEmpty && (!last || pos != data.size) then
        throwError "empty clause before the end of the final part"
      let row := Mathlib.Tactic.Sat.buildClause lits
      let .ok proof := Mathlib.Tactic.Sat.buildProofStep db lits hints ctx row
        | throwError "invalid unit-propagation deduction {id}"
      let name := if lits.isEmpty then ns ++ `certificate else (ns ++ `deduction).num id
      addDecl <| .thmDecl {name,levelParams:=[],type:=mkApp2 (mkConst ``Sat.Fmla.proof) ctx row,value:=proof}
      previous := id
      if lits.isEmpty then
        E107ManyWedgeCertificate.report s!"Verified the empty clause after {id-bases.size} packed deductions"
        return
      db := db.insert id {lits,expr:=row,proof:=mkConst name}
      if (id-bases.size)%2000==0 then
        E107ManyWedgeCertificate.report s!"Checked {id-bases.size} packed deductions"
    if last then throwError "missing final empty clause"
    part := part+1

/-- Read DIMACS from the JSON field cnf and replay a sibling packed RUP proof.
The generated formula and certificate have the text verifier's types. -/
elab "verify_packed_rup " capsule:str " proof " binary:str : command => do
  let folder := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok doc := Json.parse (←IO.FS.readFile (folder/capsule.getString)) | throwError "invalid certificate JSON"
  let .ok cnf := doc.getObjValAs? String "cnf" | throwError "missing DIMACS formula"
  let ns ← getCurrNamespace
  let original ← getEnv
  try
    Command.liftTermElabM <| replay ns cnf (folder/binary.getString)
  catch error =>
    setEnv original
    throw error

#print axioms Sat.Fmla.proof_of_subsumes
end E107PackedRup
