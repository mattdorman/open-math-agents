import SeedTurnClosure
import SeedFamilySourceAudit
import SeedFamilyTransfer

/-! # Exact fixed-sign content of the family certificate

The source demands specify 931 stationary triple signs. Nineteen four-point
and sixteen five-point determinant inferences recover the other 35 signs
outside the three permitted triangles. Conversely, any realization of those
966 signs supplies every fixed source demand.
-/
open private E107JointInsertion.normalize_sign from JointInsertionRules
open private E107OneCrossReader.readBlocks E107OneCrossReader.Blocks.ordinary E107OneCrossReader.Blocks.cuts from OneCrossingInput

namespace E107SeedFamilyExact
open Lean Elab Command Meta
open E107JointInsertion (turn)
open E107MutationSaturation (Point Signed orient)
open E107ZeroCrossing (Label FixedRows)
open E107SeedFamily (I large ref omitted Agrees)
open E107SeedTurnClosure (Step Sound key literalMask demandsMask seen advance)

set_option maxRecDepth 180000
set_option maxHeartbeats 0

private def steps : List Step := [
  .affine 1 3 11 4 true,
  .affine 1 5 11 4 true,
  .affine 1 6 16 9 true,
  .affine 1 7 15 8 true,
  .affine 1 7 16 8 true,
  .affine 1 10 15 11 true,
  .radial 3 5 10 0 2 false true true false true true,
  .radial 3 5 18 0 2 false true true false true true,
  .affine 3 7 15 6 false,
  .affine 3 7 16 6 false,
  .affine 3 9 11 10 true,
  .radial 5 6 11 0 12 false false true true false true,
  .radial 5 6 15 0 9 false false true true false true,
  .radial 5 6 17 0 9 false false true true false true,
  .affine 5 7 16 6 false,
  .affine 5 8 11 7 false,
  .radial 5 8 16 0 6 false false true true false true,
  .radial 9 5 10 0 2 false true false true true true,
  .radial 5 10 13 0 14 false false true true false true,
  .radial 5 10 15 0 16 false false true true false true,
  .radial 6 8 16 0 2 false true true false true true,
  .radial 14 6 16 0 2 false true false true true true,
  .radial 15 6 16 0 2 false true false true true true,
  .affine 7 10 12 11 true,
  .affine 7 13 16 14 true,
  .radial 15 7 16 0 2 false true false true true true,
  .affine 7 16 18 17 true,
  .affine 8 11 16 9 false,
  .radial 15 8 16 0 2 false true false true true true,
  .affine 9 13 16 14 true,
  .radial 15 9 16 0 2 false true false true true true,
  .radial 15 10 16 0 2 false true false true true true,
  .affine 10 15 18 17 true,
  .affine 11 14 16 15 true,
  .affine 11 14 17 15 true]

/-- Produce a compact numeral from the nineteen input points. The equality
with the actual demands, the replay of every inference, and the final coverage
are separately checked by the kernel. -/
elab "seed_family_reference_mask" : term => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok json := Json.parse (←IO.FS.readFile (dir / "seed_family_ranked.json")) | throwError "invalid seed data"
  let .ok p := json.getObjValAs? (Array (List Int)) "points" | throwError "missing seed coordinates"
  unless p.size==20 && p.all (fun xy => xy.length==2) do throwError "invalid seed coordinates"
  let xy := p.map fun v => (v[0]!,v[1]!)
  let mut mask := 0
  for i in List.finRange 19 do
    for j in List.finRange 19 do
      for k in List.finRange 19 do
        let t := (large i,large j,large k)
        if i<j && j<k && !omitted t then
          let a := xy[i.val]!
          let b := xy[j.val]!
          let c := xy[k.val]!
          let area := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
          mask := mask ||| (1 <<< key (t,decide (0<area)))
  return mkRawNatLit mask

private def complete : ℕ := seed_family_reference_mask
private def initial : ℕ := complete ^^^ literalMask (steps.map E107SeedTurnClosure.target)

private noncomputable def coversFamily (m : ℕ) :=
  (List.finRange 19).all fun i => (List.finRange 19).all fun j => (List.finRange 19).all fun k =>
    let t := (large i,large j,large k)
    if omitted t then !seen m (t,true) && !seen m (t,false)
    else ref i j k == 0 || seen m (t,decide (0<ref i j k))

private def signCount (m : ℕ) : ℕ := Id.run do
  let mut n := 0
  for i in List.finRange 19 do
    for j in List.finRange 19 do
      for k in List.finRange 19 do
        let t := (large i,large j,large k)
        if i<j && j<k && (m.testBit (key (t,true)) || m.testBit (key (t,false))) then n := n+1
  return n

private theorem mask_append (l r : List (E107JointInsertion.Rule 33)) :
    demandsMask (l ++ r) = demandsMask l ||| demandsMask r := by
  induction l with
  | nil => simp [demandsMask]
  | cons h t ih =>
    change literalMask (E107JointInsertion.demands 20 h) ||| demandsMask (t++r) =
      (literalMask (E107JointInsertion.demands 20 h) ||| demandsMask t) ||| demandsMask r
    rw [ih,Nat.or_assoc]

private theorem mask_join {l r : List (E107JointInsertion.Rule 33)} {a b : ℕ}
    (left : demandsMask l=a) (right : demandsMask r=b) : demandsMask (l++r)=a|||b := by
  rw [mask_append,left,right]

/-- Each leaf contains at most 32 source rules. Freeze its mask before
combining it with the sibling so the kernel can release its reductions. -/
private meta partial def maskNode (nodeName : Nat → Nat → Name)
    (leaf : Nat → Nat → List (E107JointInsertion.Rule 33)) (lo hi : Nat) : MetaM (Nat × Expr) := do
  let node := mkConst (nodeName lo hi)
  let (m,pf) ← if hi-lo ≤ 32 then do
    let m := demandsMask (leaf lo hi)
    pure (m,←mkEqRefl (mkRawNatLit m))
  else do
    let mid := lo+(hi-lo)/2
    let (a,pa) ← maskNode nodeName leaf lo mid
    let (b,pb) ← maskNode nodeName leaf mid hi
    pure (a|||b,←mkAppM ``mask_join #[pa,pb])
  let name ← mkAuxDeclName `maskBlock
  let claim ← mkEq (mkApp (mkConst ``demandsMask) node) (mkRawNatLit m)
  addDecl <| .thmDecl {name,levelParams:=[],type:=claim,value:=pf}
  return (m,mkConst name)

elab "check_family_input_mask" : command => do
  let d ← E107OneCrossReader.readBlocks "seed_family_ranked.json"
  let rules := (E107OneCrossReader.Blocks.ordinary d).rules
  let cuts := E107OneCrossReader.Blocks.cuts d
  let root := `E107SeedFamilySources
  Command.liftTermElabM do
    let (_,ordinary) ← maskNode (fun l r => ((((root ++ `ordinary) ++ `sourceBlock).num l).num r) ++ `rules)
      (fun l r => (rules.extract l r).toList) 0 rules.size
    let (_,pins) ← maskNode (fun l r => ((root ++ `fixedAffineBlock).num l).num r)
      (fun l r => (cuts.extract l r).toList.flatMap (E107AffineCircuit.demandRules 20)) 0 cuts.size
    let pf ← mkAppM ``mask_join #[ordinary,pins]
    let claim ← mkEq (mkApp (mkConst ``demandsMask) (mkConst ``E107SeedFamilySources.demandRules)) (mkConst ``initial)
    addDecl <| .thmDecl {name:=(←getCurrNamespace) ++ `exact_input,levelParams:=[],type:=claim,value:=pf}

set_option Elab.async false in
check_family_input_mask

theorem completed : steps.foldl advance initial = complete := by decide +kernel
theorem coverage : coversFamily complete = true := by decide +kernel
theorem sign_counts : signCount initial=931 ∧ steps.length=35 ∧ signCount complete=966 := by decide +kernel

private theorem agrees_of_coverage {p : Label → Point} {m : ℕ} (h : Sound p m) (all : coversFamily m=true) :
    Agrees (p ∘ large) := by
  intro i j k kept nz
  have ck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_finRange i))
    j (List.mem_finRange j)) k (List.mem_finRange k)
  change (if omitted (large i,large j,large k) then _ else
    ref i j k == 0 || seen m ((large i,large j,large k),decide (0<ref i j k)))=true at ck
  simp only [kept,Bool.false_eq_true,if_false] at ck
  have used := (Bool.or_eq_true_iff.mp ck).resolve_left (fun eq => nz (eq_of_beq eq))
  have signed := (E107JointInsertion.normalize_sign p ((large i,large j,large k),decide (0<ref i j k))).mp (h _ used)
  rcases lt_or_gt_of_ne nz with neg|pos
  · have realneg : (ref i j k : ℝ)<0 := by exact_mod_cast neg
    exact mul_pos_of_neg_of_neg realneg (by simpa [neg.not_gt,Signed,turn] using signed)
  · have realpos : (0:ℝ)<ref i j k := by exact_mod_cast pos
    exact mul_pos realpos (by simpa [pos,Signed,turn] using signed)

/-- The stationary sign premises are exactly agreement with the reference
away from the three allowed triangles. -/
theorem fixed_iff_agreement (p : Label → Point) :
    FixedRows E107SeedFamilySources.demandRules p ↔ Agrees (p ∘ large) := by
  refine ⟨fun given => ?_, E107SeedFamily.fixed_rows E107SeedFamilySources.checked_seed.facts.1
    E107SeedFamilySources.avoids_mover (fun _ hr _ hl => E107SeedFamilySources.unused hr hl)⟩
  have start := E107SeedTurnClosure.demands_sound _ given
  rw [exact_input] at start
  have closed := E107SeedTurnClosure.replay start steps
  rw [completed] at closed
  exact agrees_of_coverage closed coverage

#print axioms exact_input
#print axioms completed
#print axioms sign_counts
#print axioms coverage
#print axioms fixed_iff_agreement
end E107SeedFamilyExact
