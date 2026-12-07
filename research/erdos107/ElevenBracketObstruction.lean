import BalancedBracketRows

/-! # A deletion-minimal eleven-label bracket obstruction

The thirty rows refer to the eleven labels of the saved sign table. Their
small and large factors cancel with unit multiplicity. Every placement in
the plane therefore disagrees with at least one of its recorded turns. -/
namespace E107ElevenBracketObstruction
open E107BalancedBracketRows (Point Triple Row det key small large SameSign)
open Lean Elab Term
abbrev I := Fin 11

private meta def contents : TermElabM Json := do
  let parent := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok obj := Json.parse (←IO.FS.readFile (parent / "eleven_bracket_obstruction.json"))
    | throwError "invalid bracket certificate JSON"
  return obj

private meta def rowArray : TermElabM Expr := do
  let .ok rs := (←contents).getObjValAs? (Array (List Nat)) "rows" | throwError "missing bracket rows"
  unless rs.size=30 && rs.all (fun xs => xs.length==5 && xs.all (·<11)) do throwError "invalid five-label row"
  return toExpr rs
elab "elevenBracketRows%" : term => rowArray

private def rowOf (xs : List ℕ) : Row 11 :=
  ⟨Fin.ofNat 11 xs[0]!,Fin.ofNat 11 xs[1]!,Fin.ofNat 11 xs[2]!,Fin.ofNat 11 xs[3]!,Fin.ofNat 11 xs[4]!⟩
def rows : List (Row 11) := ((elevenBracketRows% : Array (List ℕ)).map rowOf).toList

/-- Read the little-endian packed signs on increasing triples. -/
private meta def bits : TermElabM Expr := do
  let .ok str := (←contents).getObjValAs? String "minorSignsLE" | throwError "missing minor signs"
  let hex := "0123456789abcdef".toList
  let digits := str.toList.map hex.idxOf
  unless digits.length=42 && digits.all (·<16) do throwError "expected 21 hexadecimal bytes"
  let packed := (List.range 21).foldl (fun acc i =>
    acc + (16*digits[2*i]! + digits[2*i+1]!) * 256^i) 0
  unless packed < 2^165 do throwError "sign bits beyond 165 triples"
  return toExpr packed
elab "elevenPackedSigns%" : term => bits
private def packed : ℕ := elevenPackedSigns%

def triples : List (Triple 11) := (List.finRange 11).flatMap fun i =>
  (List.finRange 11).flatMap fun j => (List.finRange 11).filterMap fun k =>
    if i<j ∧ j<k then some (i,j,k) else none

/-- The orientation bit with the parity of the requested ordering restored. -/
def sign (i j k : I) : Bool :=
  let b := packed.testBit (triples.idxOf (key i j k))
  let odd := (decide (i>j) != decide (i>k)) != decide (j>k)
  b != odd

def rowAgrees (r : Row 11) : Bool :=
  decide (r.o≠r.a ∧ r.o≠r.b ∧ r.o≠r.c ∧ r.o≠r.d ∧ r.a≠r.b ∧ r.a≠r.c ∧ r.a≠r.d ∧
    r.b≠r.c ∧ r.b≠r.d ∧ r.c≠r.d) &&
  ((sign r.o r.a r.b == sign r.o r.c r.d) == (sign r.o r.a r.d == sign r.o r.b r.c))

set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem dimensions : triples.length=165 ∧ rows.length=30 := by decide +kernel
theorem balance : (rows.flatMap small).Perm (rows.flatMap large) := by decide +kernel
theorem sign_check : rows.all rowAgrees=true := by decide +kernel

/-- The obstruction applies to any placement of these eleven labels. -/
theorem forbidden (p : I → Point) : ¬∀ r∈rows, SameSign p r :=
  E107BalancedBracketRows.forbidden rows (by decide +kernel) balance p

def Signed (positive : Bool) (v : ℝ) : Prop := if positive then 0<v else v<0

def Realizes (p : I → Point) : Prop :=
  ∀ i j k : I, i≠j → i≠k → j≠k → Signed (sign i j k) (det p i j k)

private theorem sign_product {u v w z : Bool} {a b c d : ℝ}
    (h : ((u==v)==(w==z))=true) (ha : Signed u a) (hb : Signed v b) (hc : Signed w c) (hd : Signed z d) :
    0 < (a*b)*(c*d) := by
  cases u <;> cases v <;> cases w <;> cases z <;> simp [Signed] at * <;>
    first | exact mul_pos (mul_pos ha hb) (mul_pos hc hd)
          | exact mul_pos (mul_pos_of_neg_of_neg ha hb) (mul_pos hc hd)
          | exact mul_pos (mul_pos ha hb) (mul_pos_of_neg_of_neg hc hd)
          | exact mul_pos (mul_pos_of_neg_of_neg ha hb) (mul_pos_of_neg_of_neg hc hd)
          | apply mul_pos_of_neg_of_neg <;>
            first | exact mul_neg_of_pos_of_neg ha hb | exact mul_neg_of_neg_of_pos ha hb
                  | exact mul_neg_of_pos_of_neg hc hd | exact mul_neg_of_neg_of_pos hc hd

/-- No real planar point configuration realizes the complete observed table. -/
theorem not_realizable (p : I → Point) : ¬Realizes p := by
  intro fits
  apply forbidden p
  intro r hr
  obtain ⟨distinct,chk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sign_check r hr)
  obtain ⟨oa,ob,oc,od,ab,_,ad,bc,_,cd⟩ := of_decide_eq_true distinct
  exact sign_product chk (fits _ _ _ oa ob ab) (fits _ _ _ oc od cd) (fits _ _ _ oa od ad) (fits _ _ _ ob oc bc)

#print axioms balance
#print axioms forbidden
#print axioms not_realizable
end E107ElevenBracketObstruction
