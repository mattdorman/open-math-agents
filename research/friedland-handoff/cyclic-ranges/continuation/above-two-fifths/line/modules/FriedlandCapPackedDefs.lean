import FriedlandPackedDefs

/-! Packed left-inverse certificates with a generic selector spreading function. -/

namespace FriedlandCapPacked
open FriedlandPackedRows

private def stages (s n : Nat) : Nat → Nat → Nat
  | 0,w => w
  | d+1,w =>
    let h:=2^d
    let next:=(w ||| (w <<< ((s-1)*h))) &&& (geom (s*h) ((n+h-1)/h) * (2^h-1))
    stages s n d next

def spread (s n w : Nat) : Nat :=
  (stages s n ((n-1).log2+1) w) &&& geom s n

theorem spread_mask (s n w : Nat) : spread s n w &&& geom s n=spread s n w := by
  unfold spread
  rw [Nat.and_assoc,Nat.and_self]

def Full (n m : Nat) (rows : Nat → Nat) : Prop :=
  (∀ i : Fin m,rows i.val < 2^n) ∧ ∃ sel : Nat → Nat,
    (∀ i : Fin m,sel i.val &&& geom n n = sel i.val) ∧ acc rows sel m=geom (n+1) n

def Slice (n m off len : Nat) (rows : Nat → Nat) : Prop :=
  ∃ sel : Nat → Nat, (∀ i : Fin m,sel i.val &&& geom n len = sel i.val) ∧
    acc rows sel m=2^off*geom (n+1) len

end FriedlandCapPacked
