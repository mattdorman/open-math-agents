import Mathlib

/-! # A nine-label cut for geometric sign searches

Every row is a three-term determinant identity. Its first and second
signed products cannot have the same sign simultaneously in all nine
rows: otherwise the third products strictly dominate the first, but the
two columns contain the same factors in total. The incidence pattern
was first used in the Erdős 107 five-transversal order calculation.
-/
namespace E107NineBracketCut
open Finset
open scoped BigOperators
abbrev Label := Fin 9
abbrev Triple := Label × Label × Label
structure Term where
  x : Triple
  y : Triple
  negative : Bool
structure Row where
  small : Term
  other : Term
  large : Term

def rows : Fin 9 → Row := ![
  ⟨⟨(0,1,3),(0,2,6),true⟩,⟨(0,1,2),(0,3,6),false⟩,⟨(0,1,6),(0,2,3),false⟩⟩,
  ⟨⟨(0,1,6),(2,6,7),true⟩,⟨(0,6,7),(1,2,6),true⟩,⟨(0,2,6),(1,6,7),false⟩⟩,
  ⟨⟨(0,3,8),(1,3,7),false⟩,⟨(0,3,7),(1,3,8),true⟩,⟨(0,1,3),(3,7,8),false⟩⟩,
  ⟨⟨(0,2,3),(3,4,8),false⟩,⟨(0,3,4),(2,3,8),true⟩,⟨(0,3,8),(2,3,4),false⟩⟩,
  ⟨⟨(1,5,6),(2,3,5),true⟩,⟨(1,2,5),(3,5,6),true⟩,⟨(1,3,5),(2,5,6),false⟩⟩,
  ⟨⟨(1,3,5),(1,6,7),false⟩,⟨(1,3,6),(1,5,7),true⟩,⟨(1,3,7),(1,5,6),false⟩⟩,
  ⟨⟨(2,3,4),(2,5,6),false⟩,⟨(2,3,6),(2,4,5),false⟩,⟨(2,3,5),(2,4,6),true⟩⟩,
  ⟨⟨(2,4,8),(3,7,8),true⟩,⟨(2,3,8),(4,7,8),false⟩,⟨(2,7,8),(3,4,8),false⟩⟩,
  ⟨⟨(2,4,6),(2,7,8),false⟩,⟨(2,4,7),(2,6,8),true⟩,⟨(2,4,8),(2,6,7),false⟩⟩]

def value (b : Triple → ℝ) (t : Term) : ℝ :=
  if t.negative then -(b t.x * b t.y) else b t.x * b t.y

def area (p : Label → ℝ × ℝ) (t : Triple) : ℝ :=
  let a := p t.1
  let b := p t.2.1
  let c := p t.2.2
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private theorem identity (p : Label → ℝ × ℝ) (r : Fin 9) :
    value (area p) (rows r).small + value (area p) (rows r).other + value (area p) (rows r).large = 0 := by
  fin_cases r <;> norm_num [value,rows,area] <;> ring

private theorem strict_abs {a b c : ℝ} (sum : a+b+c=0) (same : 0<a*b) : |a| < |c| := by
  rcases mul_pos_iff.mp same with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have neg : c<0 := by linarith
    rw [abs_of_pos ha,abs_of_neg neg]; linarith
  · have pos : 0<c := by linarith
    rw [abs_of_neg ha,abs_of_pos pos]; linarith

/-- Cancellation uses only the factor multiset and holds for any bracket values. -/
private theorem balanced (b : Triple → ℝ) :
    (∏ r, |value b (rows r).small|) = ∏ r, |value b (rows r).large| := by
  simp [Fin.prod_univ_succ,value,rows,abs_mul]
  ring

/-- In every real placement at least one of the nine proposed equal signs
fails. This cut is invariant under relabeling and homogeneous reorientation. -/
theorem forbidden (p : Label → ℝ × ℝ) :
    ¬ ∀ r : Fin 9, 0 < value (area p) (rows r).small * value (area p) (rows r).other := by
  intro all
  have strict (r : Fin 9) := strict_abs (identity p r) (all r)
  have pos (r : Fin 9) : 0 < |value (area p) (rows r).small| :=
    abs_pos.mpr ((mul_ne_zero_iff.mp (all r).ne').1)
  have cmp := prod_lt_prod_of_nonempty (s := (univ : Finset (Fin 9))) (fun r _ => pos r)
    (fun r _ => strict r) univ_nonempty
  exact (ne_of_lt cmp) (balanced (area p))

#print axioms forbidden
end E107NineBracketCut
