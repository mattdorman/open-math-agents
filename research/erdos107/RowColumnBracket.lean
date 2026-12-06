import NineBracketCut
import MutationGeometry

/-! # A nonrealizable row-and-column avoidance table

The byte array gives the signs of the increasing triples on 32 labels,
in lexicographic order and least-significant-bit first. The depicted table
has nineteen crossings concentrated on one row and one column.
A nine-label minor violates a product of real determinant inequalities.
-/

namespace E107RowColumnBracket
open Lean Elab Term
open E107NineBracketCut (rows value area)
open E107MutationSaturation (Point orient)
abbrev I := Fin 32

private meta def digit (c : Char) : TermElabM Nat := do
  if '0' ≤ c && c ≤ '9' then return c.toNat-'0'.toNat
  if 'a' ≤ c && c ≤ 'f' then return 10+c.toNat-'a'.toNat
  throwError "invalid hex digit in sign table"

private meta def input : TermElabM (Array Nat × Array Nat) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok obj := Json.parse (← IO.FS.readFile (dir / "stationary_row_column_word.json")) | throwError "invalid sign file"
  let .ok hex := obj.getObjValAs? String "littleEndianSigns" | throwError "absent sign table"
  let .ok nine := obj.getObjValAs? (Array Nat) "minor" | throwError "absent minor"
  let digits := hex.toList.toArray
  unless digits.size=1240 && nine.size=9 && nine.all (·<32) do throwError "unexpected dimensions"
  let mut bytes := #[]
  for i in [:620] do bytes := bytes.push (16*(← digit digits[2*i]!) + (← digit digits[2*i+1]!))
  let mut masks := Array.replicate 1024 0
  let mut n := 0
  for i in [:32] do
    for j in [i+1:32] do
      for k in [j+1:32] do
        let pos := (bytes[n/8]!).testBit (n%8)
        let idx := if pos then [i,j,k] else [j,i,k]
        for u in [:3] do
          let a := idx[u]!
          let b := idx[(u+1)%3]!
          let c := idx[(u+2)%3]!
          masks := masks.modify (32*a+b) (· ||| (1 <<< c))
        n := n+1
  return (masks,nine)

elab "rowColumnBracketData%" : term => return toExpr (← input)
private def data : Array Nat × Array Nat := rowColumnBracketData%
def color (i j k : I) : Bool := data.1[32*i.val+j.val]!.testBit k.val
def minor (i : Fin 9) : I := ⟨data.2[i.val]!%32,by omega⟩
private def bit (t : E107NineBracketCut.Triple) : Bool :=
  color (minor t.1) (minor t.2.1) (minor t.2.2)
private def proper (t : E107NineBracketCut.Triple) : Prop :=
  minor t.1≠minor t.2.1 ∧ minor t.1≠minor t.2.2 ∧ minor t.2.1≠minor t.2.2
private instance (t : E107NineBracketCut.Triple) : Decidable (proper t) := by unfold proper;infer_instance
private def termBit (t : E107NineBracketCut.Term) : Bool := ((bit t.x == bit t.y) != t.negative)

private theorem circuit : ∀r : Fin 9,
    proper (rows r).small.x ∧ proper (rows r).small.y ∧ proper (rows r).other.x ∧ proper (rows r).other.y ∧
    termBit (rows r).small=termBit (rows r).other := by decide +kernel

/-- The sign mismatch corresponding to an open crossing. The 32-point
indexing puts the first opposite-side point at 19. -/
def hit (r z : I) : Prop := 2≤r.val ∧ r.val<19 ∧ 19≤z.val ∧ color 0 r z=false ∧ color 1 r z=true
private instance (r z : I) : Decidable (hit r z) := by unfold hit;infer_instance

theorem nineteen_hits : ∀ r z : I, hit r z ↔
    (r=4 ∧ (z=20 ∨ z=21 ∨ z=22 ∨ z=23)) ∨ (4≤r.val ∧ r.val<19 ∧ z=31) := by
  decide +kernel

private def HasSign (b : Bool) (x : ℝ) : Prop := if b then 0<x else x<0

private theorem product {a b n : Bool} {x y : ℝ} (hx : HasSign a x) (hy : HasSign b y) :
    HasSign ((a==b) != n) (if n then -(x*y) else x*y) := by
  cases a <;> cases b <;> cases n
  all_goals simp only [HasSign,Bool.false_eq_true,if_false,if_true,Bool.true_beq,Bool.false_beq] at *
  all_goals first | exact mul_pos hx hy | exact mul_pos_of_neg_of_neg hx hy |
    exact mul_neg_of_neg_of_pos hx hy | exact mul_neg_of_pos_of_neg hx hy |
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hx hy) | exact neg_pos.mpr (mul_neg_of_pos_of_neg hx hy) |
    exact neg_lt_zero.mpr (mul_pos hx hy) | exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg hx hy)

private theorem same {b : Bool} {x y : ℝ} (hx : HasSign b x) (hy : HasSign b y) : 0<x*y := by
  cases b
  · exact mul_pos_of_neg_of_neg hx hy
  · exact mul_pos hx hy

/-- No real point set realizes the order type recorded by this word. -/
theorem no_realization (p : I → Point)
    (matchSign : ∀i j k, i≠j → i≠k → j≠k →
      if color i j k then 0<orient (p i) (p j) (p k) else orient (p i) (p j) (p k)<0) : False := by
  have sign (t : E107NineBracketCut.Triple) (dist : proper t) : HasSign (bit t) (area (p ∘ minor) t) :=
    matchSign _ _ _ dist.1 dist.2.1 dist.2.2
  have mul (t : E107NineBracketCut.Term) (x : proper t.x) (y : proper t.y) :
      HasSign (termBit t) (value (area (p ∘ minor)) t) := product (sign t.x x) (sign t.y y)
  apply E107NineBracketCut.forbidden (p ∘ minor)
  intro r
  obtain ⟨a,b,c,d,e⟩ := circuit r
  exact same (mul (rows r).small a b) (e.symm ▸ mul (rows r).other c d)

#print axioms nineteen_hits
#print axioms no_realization
end E107RowColumnBracket
