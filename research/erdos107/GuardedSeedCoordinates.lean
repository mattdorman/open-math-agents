import SeedGuardRepair
import SeedGuardCandidates
import SeedFamilyCoordinates

/-! # Integer realizations of all 200 avoiding guarded seed profiles

The small data file stores changes from the normalized reference points.
Only 35 different point choices occur across all nineteen positions. For
most triples, every combination of the three local choices has the same
strict sign. Twenty-eight triples are checked on each actual row instead,
so these checks retain correlations among changes to different points.
-/
open private E107SeedRepair.changed_iff E107SeedRepair.product_canonical from SeedGuardRepair
open private E107SeedFamily.reference_regular from SeedFamilyCube

namespace E107GuardedModels
open Finset Lean Elab Term
open E107MutationSaturation (Point orient Signed)
open E107SeedFamily (I IntegerSeed ref basePoints)
open E107SeedRepair (SeedTriple Word Fits expected changed guard canonical OrdinarySeed)
open E107SeedGuardCensus (decode independent triggerFree avoidingCodes)

abbrev Row := Fin 200
abbrev ZPoint := ℤ×ℤ

def zdet (a b c : ZPoint) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private structure Table where
  codes : Array ℕ
  choices : Array (Array ZPoint)
  poses : Array ℕ
  positive : Array ℕ
  deriving Inhabited,Lean.ToExpr

elab "guardedDrawings%" : term => do
  let folder := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok file := Json.parse (←IO.FS.readFile (folder / "guarded_seed_realizations.json")) | throwError "invalid guarded coordinates"
  let .ok rows := file.getObjValAs? (Array Json) "realizations" | throwError "missing realizations"
  let .ok guards := file.getObjValAs? (Array (List Nat)) "free" | throwError "missing guard labels"
  unless rows.size=200 && guards.size=14 do throwError "unexpected family size"
  for g in List.finRange 14 do
    let t:=guard g
    unless guards[g.val]! == [t.1.val,t.2.1.val,t.2.2.val] do throwError "guard order mismatch"
  let mut selected := Array.replicate 19 (#[] : Array ZPoint)
  let mut codes := #[]
  let mut poses := #[]
  for row in rows do
    let .ok n := row.getObjValAs? Nat "word" | throwError "missing word"
    let .ok delta := row.getObjValAs? (Array (List Int)) "delta" | throwError "missing deltas"
    let mut ps := basePoints
    for move in delta do
      let [j,x,y] := move | throwError "bad coordinate change"
      unless 0 ≤ j && j < 19 do throwError "bad point index"
      let a:=ps[j.toNat]!
      ps:=ps.set! j.toNat (a.1+x,a.2+y)
    let mut encoded := 0
    for i in [:19] do
      let values:=selected[i]!
      let here:=ps[i]!
      let k:=values.toList.idxOf here
      if k=values.size then selected:=selected.set! i (values.push here)
      unless k < 8 do throwError "point-choice index exceeds three bits"
      encoded:=encoded ||| (k <<< (3*i))
    poses:=poses.push encoded
    codes:=codes.push n
  let mut positive:=#[]
  for i in [:19] do
    for j in [:19] do
      let mut bits:=0
      for k in [:19] do
        if 0 < zdet basePoints[i]! basePoints[j]! basePoints[k]! then bits:=bits ||| (1 <<< k)
      positive:=positive.push bits
  return toExpr (Table.mk codes selected poses positive)

private def table : Table := guardedDrawings%
def code (r : Row) : ℕ := table.codes[r.val]!
def options (i : I) := table.choices[i.val]!.toList
private def localChoice (r : Row) (i : I) := (table.poses[r.val]! >>> (3*i.val)) % 8
def integerSeed (r : Row) (i : I) : ZPoint := (table.choices[i.val]!)[localChoice r i]!
noncomputable def plane (r : Row) (i : I) : Point := ((integerSeed r i).1,(integerSeed r i).2)

def baseBit (i j k : I) := (table.positive[19*i.val+j.val]!).testBit k.val

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem origin_bits : ∀i j k : I,i < j → j < k → baseBit i j k=decide (0 < ref i j k) := by decide +kernel
theorem chosen_option : ∀r i,integerSeed r i∈options i := by decide +kernel
private theorem codes_ok :
    (∀ i : Fin 199,code i.castSucc < code i.succ) ∧
    ∀ r, code r < 16384 ∧ independent (decode (code r))=true ∧ triggerFree (decode (code r))=true := by decide +kernel

theorem codes_exact : (univ : Finset Row).image code = avoidingCodes := by
  have inc : StrictMono code := Fin.strictMono_iff_lt_succ.mpr codes_ok.1
  apply eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨r,_,rfl⟩:=mem_image.mp hn
    obtain ⟨bound,edge,free⟩:=codes_ok.2 r
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr bound,edge⟩,free⟩
  · rw [card_image_of_injective _ inc.injective,card_univ,Fintype.card_fin,E107SeedGuardCensus.avoiding_count]

private def checkSign (b : Bool) (z : ℤ) := if b then decide (0 < z) else decide (z < 0)

-- Guard indices 0..13 and a sentinel 14 for the further correlated triples.
private def exceptions : Array (SeedTriple × ℕ) := #[
  ((2,3,5),0),
  ((2,3,7),14),
  ((2,3,8),1),
  ((2,7,8),2),
  ((2,9,10),14),
  ((2,11,12),3),
  ((2,17,18),4),
  ((3,9,10),14),
  ((3,11,12),14),
  ((4,6,11),14),
  ((4,6,12),5),
  ((4,9,10),14),
  ((4,11,12),14),
  ((5,9,10),14),
  ((5,11,12),14),
  ((6,7,8),6),
  ((6,9,10),14),
  ((6,11,12),14),
  ((7,9,10),14),
  ((7,11,12),14),
  ((8,9,18),7),
  ((9,10,11),8),
  ((9,10,12),14),
  ((10,11,12),9),
  ((13,14,15),10),
  ((14,15,16),11),
  ((15,16,17),12),
  ((16,17,18),13)
]
private def tri (h : Fin 28) := exceptions[h.val]!.1
private def bit (h : Fin 28) := exceptions[h.val]!.2
private def bitAt (w : Word) (n : ℕ) := if h:n < 14 then w ⟨n,h⟩ else false

private theorem exception_labels : ∀ h g, guard g=canonical (tri h) ↔ g.val=bit h := by decide +kernel
private theorem exception_values : ∀h : Fin 28,∀r : Row,
    let t:=tri h
    checkSign ((baseBit t.1 t.2.1 t.2.2).xor (bitAt (decode (code r)) (bit h)))
      (zdet (integerSeed r t.1) (integerSeed r t.2.1) (integerSeed r t.2.2))=true := by decide +kernel

private theorem other_triples : ∀ i j k : I,i < j → j < k →
    (∃ h, tri h=(i,j,k)) ∨
    ((∀g, guard g≠canonical (i,j,k)) ∧ ∀a∈options i,∀b∈options j,∀c∈options k,
      checkSign (baseBit i j k) (zdet a b c)=true) := by decide +kernel

private theorem exception_bit (w : Word) (h : Fin 28) :
    changed w (tri h)=bitAt w (bit h) := by
  apply Bool.eq_iff_iff.mpr
  rw [E107SeedRepair.changed_iff]
  by_cases inside : bit h < 14
  · rw [bitAt,dif_pos inside]
    constructor
    · rintro ⟨g,hg,yes⟩
      have eq : g=⟨bit h,inside⟩ := Fin.ext ((exception_labels h g).mp hg)
      exact eq ▸ yes
    · intro yes
      exact ⟨⟨bit h,inside⟩,(exception_labels h _).mpr rfl,yes⟩
  · rw [bitAt,dif_neg inside]
    simp only [Bool.false_eq_true,iff_false]
    rintro ⟨g,hg,_⟩
    have eq:=(exception_labels h g).mp hg
    have lim:=g.isLt
    omega

theorem cast_turn (r : Row) (i j k : I) :
    orient (plane r i) (plane r j) (plane r k) =
      (zdet (integerSeed r i) (integerSeed r j) (integerSeed r k) : ℝ) := by simp [orient,plane,zdet]

private theorem signed_value (b : Bool) (z : ℤ) (val : checkSign b z=true) : Signed b (z:ℝ) := by
  cases b <;> simp [checkSign,Signed] at * <;> exact_mod_cast val

private theorem sorted_fits (r : Row) {i j k : I} (ij : i < j) (jk : j < k) :
    Signed (expected (decode (code r)) i j k) (orient (plane r i) (plane r j) (plane r k)) := by
  rw [cast_turn,expected,←origin_bits i j k ij jk]
  rcases other_triples i j k ij jk with ⟨h,eq⟩|⟨unlisted,all⟩
  · have val:=exception_values h r
    rw [eq] at val
    have changeBit:=exception_bit (decode (code r)) h
    rw [eq] at changeBit
    rw [changeBit]
    exact signed_value _ _ val
  · have off : changed (decode (code r)) (i,j,k)=false := by
      apply Bool.eq_false_iff.mpr
      rintro hit
      obtain ⟨g,eq,_⟩:=E107SeedRepair.changed_iff _ _ |>.mp hit
      exact unlisted _ eq
    rw [off,Bool.xor_false]
    exact signed_value _ _ (all _ (chosen_option r i) _ (chosen_option r j) _ (chosen_option r k))

private theorem signed_product (r : ℤ) (v : ℝ) (b : Bool) (nz : r≠0) :
    Signed ((decide (0 < r)).xor b) v ↔ if b then (r:ℝ)*v < 0 else 0 < (r:ℝ)*v := by
  rcases lt_or_gt_of_ne nz with n|p
  · have neg : (r:ℝ) < 0 := by exact_mod_cast n
    cases b <;> simp [Signed,n.not_gt,mul_pos_iff,mul_neg_iff,neg,neg.not_gt]
  · have pos : (0:ℝ) < r := by exact_mod_cast p
    cases b <;> simp [Signed,p,mul_neg_iff,pos,pos.not_gt]

private theorem normalized : ∀i j k : I,i≠j → i≠k → j≠k →
    let u:=canonical (i,j,k)
    u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧ canonical u=u := by decide +kernel

set_option linter.constructorNameAsVariable false in
/-- The ordered checks on all 969 increasing triples determine every
permutation as well. The determinant product is invariant under sorting. -/
theorem fits (r : Row) : Fits (plane r) (decode (code r)) := by
  intro i j k nz
  let t : SeedTriple := (i,j,k)
  let u:=canonical t
  have neq : i≠j ∧ i≠k ∧ j≠k := by
    constructor
    · rintro rfl;apply nz;unfold ref E107ManyWedgeCertificate.referenceTurn;ring
    constructor
    · rintro rfl;apply nz;unfold ref E107ManyWedgeCertificate.referenceTurn;ring
    · rintro rfl;apply nz;unfold ref E107ManyWedgeCertificate.referenceTurn;ring
  obtain ⟨ab,bc,canon⟩:=normalized i j k neq.1 neq.2.1 neq.2.2
  change u.1 < u.2.1 at ab
  change u.2.1 < u.2.2 at bc
  change canonical u=u at canon
  have nz' := E107SeedFamily.reference_regular _ _ _ ab.ne (ab.trans bc).ne bc.ne
  have good := (signed_product _ _ _ nz').mp (sorted_fits r ab bc)
  change (if changed (decode (code r)) u then E107SeedRepair.product (plane r) u < 0 else 0 < E107SeedRepair.product (plane r) u) at good
  have bits : changed (decode (code r)) u=changed (decode (code r)) t := by
    simp only [changed,canon];rfl
  rw [bits,E107SeedRepair.product_canonical (plane r) t] at good
  exact (signed_product _ _ _ nz).mpr good

theorem general_of_fits {p : I→Point} {w : Word} (fit : Fits p w) : OrdinarySeed p := by
  intro i j k ij ik jk
  have sign:=E107SeedRepair.signed_of_fits fit i j k ij ik jk
  cases value : expected w i j k <;> simp only [value,Signed,Bool.false_eq_true,if_false,if_true] at sign <;> first | exact sign.ne | exact sign.ne'

theorem real_examples (n : ℕ) (allowed : n∈avoidingCodes) :
    ∃ r : Row, code r=n ∧ OrdinarySeed (plane r) ∧ Fits (plane r) (decode n) := by
  obtain ⟨r,_,eq⟩:=mem_image.mp (codes_exact.symm ▸ allowed)
  exact ⟨r,eq,general_of_fits (fits r),eq ▸ fits r⟩

#print axioms chosen_option
#print axioms codes_exact
#print axioms fits
#print axioms real_examples
end E107GuardedModels
