import GuardedSeedProjection
import OneCrossingInput

/-! # Reading geometric clauses with independent stationary signs

The DIMACS coordinates keep the usual 4,316 physical slots. The nine
replacement entries name actual stationary orientations. The ordinary rule
tree retains its original labels and the affine block follows it directly.
-/
open private E107OneCrossReader.readBlocks E107OneCrossReader.Blocks.ordinary
  E107OneCrossReader.Blocks.cuts E107OneCrossReader.Blocks.clauses from OneCrossingInput

namespace E107GuardedSeedReader
open Lean Elab Command Meta

elab "load_guarded_seed_data " path:str : command => do
  let d ← E107OneCrossReader.readBlocks path.getString
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    E107NormalizedInsertion.emitDataWithAtoms (ns ++ `ordinary) E107GuardedSeedProjection.physicalTable
      (E107OneCrossReader.Blocks.ordinary d)
    E107MutationCertificate.addValue (ns ++ `cuts) (E107OneCrossReader.Blocks.cuts d).toList
    let cs := E107OneCrossReader.Blocks.clauses d
    let f := if cs.isEmpty then mkApp (mkConst ``List.nil [.zero]) (mkConst ``Sat.Clause)
      else Mathlib.Tactic.Sat.buildConj cs 0 cs.size
    addDecl <| .defnDecl {name:=ns ++ `affineFormula,levelParams:=[],type:=mkConst ``Sat.Fmla,value:=f,hints:=.regular 0,safety:=.safe}

#print axioms E107GuardedSeedProjection.free_identity
end E107GuardedSeedReader
