import Mathlib

/-! # Finite certificates of incompatible planar bracket products

Each input row is a three-term Grassmann–Plücker identity. If its two
summands have the same strict sign, the magnitude of their sum exceeds
the magnitude of the first summand. Any nonempty collection in which the
smaller and larger columns use the same triples with the same multiplicities
therefore excludes their simultaneous sign pattern in the real plane. -/
namespace E107BalancedBracketRows
abbrev Point := ℝ × ℝ
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

structure Row (n : ℕ) where
  o : Fin n
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  deriving DecidableEq, Repr

def det {n} (p : Fin n → Point) (i j k : Fin n) : ℝ :=
  ((p j).1-(p i).1)*((p k).2-(p i).2) - ((p j).2-(p i).2)*((p k).1-(p i).1)

def key {n} (i j k : Fin n) : Triple n :=
  if i≤j then
    if j≤k then (i,j,k) else if i≤k then (i,k,j) else (k,i,j)
  else
    if i≤k then (j,i,k) else if j≤k then (j,k,i) else (k,j,i)

def magnitude {n} (p : Fin n → Point) (t : Triple n) : ℝ := (det p t.1 t.2.1 t.2.2)^2

private theorem magnitude_key {n} (p : Fin n → Point) (i j k : Fin n) :
    magnitude p (key i j k)=(det p i j k)^2 := by
  unfold key
  split <;> split <;> (try split) <;> unfold magnitude det <;> dsimp only <;> ring

def small {n} (r : Row n) := [key r.o r.a r.b, key r.o r.c r.d]
def large {n} (r : Row n) := [key r.o r.a r.c, key r.o r.b r.d]

def SameSign {n} (p : Fin n → Point) (r : Row n) : Prop :=
  0 < (det p r.o r.a r.b * det p r.o r.c r.d) * (det p r.o r.a r.d * det p r.o r.b r.c)

private theorem one_row {n} (p : Fin n → Point) (r : Row n) (positive : SameSign p r) :
    0 < ((small r).map (magnitude p)).prod ∧
    ((small r).map (magnitude p)).prod < ((large r).map (magnitude p)).prod := by
  let u := det p r.o r.a r.b * det p r.o r.c r.d
  let v := det p r.o r.a r.d * det p r.o r.b r.c
  let w := det p r.o r.a r.c * det p r.o r.b r.d
  have relation : w=u+v := by dsimp [u,v,w,det];ring
  change 0<u*v at positive
  have first : 0 < u^2 := sq_pos_of_ne_zero (mul_ne_zero_iff.mp positive.ne').1
  have larger : u^2<w^2 := by rw [relation];nlinarith only [positive,sq_nonneg v]
  simpa only [small,large,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    magnitude_key,u,w,mul_pow] using And.intro first larger

private theorem grow {n} (p : Fin n → Point) (rs : List (Row n)) (used : rs≠[])
    (positive : ∀ r∈rs, SameSign p r) :
    0 < ((rs.flatMap small).map (magnitude p)).prod ∧
    ((rs.flatMap small).map (magnitude p)).prod < ((rs.flatMap large).map (magnitude p)).prod := by
  induction rs with
  | nil => exact (used rfl).elim
  | cons r rest ih =>
    obtain ⟨head,strict⟩ := one_row p r (positive r (by simp))
    simp only [List.flatMap_cons,List.map_append,List.prod_append]
    by_cases empty : rest=[]
    · subst rest
      simpa only [List.flatMap_nil,List.map_nil,List.prod_nil,mul_one] using And.intro head strict
    · obtain ⟨tail,smaller⟩ := ih empty (fun x hx => positive x (List.mem_cons_of_mem r hx))
      exact ⟨mul_pos head tail,(mul_lt_mul_of_pos_right strict tail).trans
        (mul_lt_mul_of_pos_left smaller (head.trans strict))⟩

/-- Multiplication cancels every squared determinant in a balanced nonempty certificate. -/
theorem forbidden {n} (rs : List (Row n)) (used : rs≠[])
    (balanced : (rs.flatMap small).Perm (rs.flatMap large)) (p : Fin n → Point) :
    ¬∀ r∈rs, SameSign p r := by
  intro all
  have compare := (grow p rs used all).2
  exact (ne_of_lt compare) ((balanced.map (magnitude p)).prod_eq)

#print axioms forbidden
end E107BalancedBracketRows
