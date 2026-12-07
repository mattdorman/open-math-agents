import SeedGuardRepair
import SeedGuardCandidates

/-! # Nine pairs of stationary mutations cannot coexist

Each pair has a determinant witness involving exactly its two guard
triangles and fixed reference triangles. One uses the signed-area
identity on four points. The other eight use the three-term
Grassmann–Plücker identity for five points with a common center.
-/
open private E107JointInsertion.sign_mul from JointInsertionRules

namespace E107SeedGuardCensus
open E107MutationSaturation (Point Signed orient)
open E107SeedFamily (I ref)
open E107SeedRepair (Word Fits expected)

private def affineOK (x y z w : Bool) := !((x != y) && (x == z) && (x != w))
private def radialOK (x y z w u v : Bool) := !(((x==y) != (z==w)) && ((x==y) == (u==v)))

private theorem affine_real {a b c d : Point} {x y z w : Bool}
    (p : Signed x (orient a b c)) (q : Signed y (orient a b d))
    (r : Signed z (orient a c d)) (s : Signed w (orient b c d)) : affineOK x y z w = true := by
  have eq : orient a b c - orient a b d + orient a c d - orient b c d=0 := by unfold orient;ring
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all [affineOK,Signed] <;> linarith

private theorem radial_real {o a b c d : Point} {x y z w u v : Bool}
    (p : Signed x (orient o a b)) (q : Signed y (orient o c d))
    (r : Signed z (orient o a c)) (s : Signed w (orient o b d))
    (t : Signed u (orient o a d)) (l : Signed v (orient o b c)) : radialOK x y z w u v=true := by
  have px := E107JointInsertion.sign_mul p q
  have py := E107JointInsertion.sign_mul r s
  have pz := E107JointInsertion.sign_mul t l
  have eq : orient o a b * orient o c d - orient o a c * orient o b d + orient o a d * orient o b c=0 := by
    unfold orient;ring
  cases xy : x==y <;> cases zw : z==w <;> cases uv : u==v <;>
    simp [radialOK,xy,zw,uv,Signed] at px py pz ⊢ <;> linarith

private inductive Test where
  | affine (a b c d : I)
  | radial (o a b c d : I)

private def test : Fin 9 → Test := ![
  .radial 2 0 3 5 8, .affine 2 3 7 8,
  .radial 7 0 2 6 8, .radial 11 0 2 10 12, .radial 17 0 2 16 18,
  .radial 10 0 9 11 12, .radial 14 0 13 15 16, .radial 15 0 14 16 17, .radial 16 0 15 17 18]

private def edgeAt (i : Fin 9) : Fin 14 × Fin 14 := edges[i.val]'(i.isLt)

private def triples : Test → List (I × I × I)
  | .affine a b c d => [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]
  | .radial o a b c d => [(o,a,b),(o,c,d),(o,a,c),(o,b,d),(o,a,d),(o,b,c)]

private def law (sign : I → I → I → Bool) : Test → Bool
  | .affine a b c d => affineOK (sign a b c) (sign a b d) (sign a c d) (sign b c d)
  | .radial o a b c d => radialOK (sign o a b) (sign o c d) (sign o a c) (sign o b d) (sign o a d) (sign o b c)

private theorem sound {w : Word} {p : I → Point} (fits : Fits p w) (c : Test)
    (nz : ∀ t ∈ triples c, ref t.1 t.2.1 t.2.2 ≠ 0) : law (expected w) c=true := by
  cases c with
  | affine a b c d =>
    exact affine_real (fits a b c (nz (a,b,c) (by simp [triples]))) (fits a b d (nz (a,b,d) (by simp [triples])))
      (fits a c d (nz (a,c,d) (by simp [triples]))) (fits b c d (nz (b,c,d) (by simp [triples])))
  | radial o a b c d =>
    exact radial_real (fits o a b (nz (o,a,b) (by simp [triples]))) (fits o c d (nz (o,c,d) (by simp [triples])))
      (fits o a c (nz (o,a,c) (by simp [triples]))) (fits o b d (nz (o,b,d) (by simp [triples])))
      (fits o a d (nz (o,a,d) (by simp [triples]))) (fits o b c (nz (o,b,c) (by simp [triples])))

private def both (w : Word) (e : Fin 14 × Fin 14) (i : Fin 14) : Bool := if i=e.1 ∨ i=e.2 then true else w i

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem admissible : ∀ i : Fin 9, (triples (test i)).all (fun t => decide (ref t.1 t.2.1 t.2.2≠0))=true := by
  decide +kernel

/-- This calculation touches only the signs in the individual determinant witness. -/
private theorem incompatible (w : Word) (i : Fin 9) : law (expected (both w (edgeAt i))) (test i) = false := by
  fin_cases i <;> rfl

private theorem not_both {p : I → Point} {w : Word} (fit : Fits p w) (i : Fin 9) :
    ¬(w (edgeAt i).1 = true ∧ w (edgeAt i).2=true) := by
  rintro ⟨a,b⟩
  have eq : both w (edgeAt i)=w := by
    funext k
    unfold both
    split
    · rename_i h;rcases h with rfl|rfl <;> first | exact a.symm | exact b.symm
    · rfl
  have yes := sound fit (test i) (fun t ht => of_decide_eq_true (List.all_eq_true.mp (admissible i) _ ht))
  have no := incompatible w i
  rw [eq,yes] at no
  contradiction

/-- All real drawings with the specified fourteen-bit profile avoid simultaneous flips across each of the nine edges. -/
theorem independent_of_fits {p : I → Point} {w : Word} (fit : Fits p w) : independent w = true := by
  apply List.all_eq_true.mpr
  intro e he
  have all : ∀ e : Fin 14 × Fin 14, e∈edges → ∃ i : Fin 9, edgeAt i=e := by decide +kernel
  obtain ⟨i,rfl⟩ := all e he
  have h := not_both fit i
  cases ha : w (edgeAt i).1 <;> cases hb : w (edgeAt i).2 <;> simp_all

#print axioms independent_of_fits
end E107SeedGuardCensus
