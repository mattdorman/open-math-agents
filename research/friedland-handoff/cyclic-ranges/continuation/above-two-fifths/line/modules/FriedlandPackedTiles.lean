import FriedlandCapPackedDefs

/-! Concatenation of bounded binary left-inverse certificate pieces. -/

namespace FriedlandCapPacked
open FriedlandPackedRows

theorem acc_add (rows sel : Nat → Nat) (a b : Nat) :
    acc rows sel (a+b) = acc rows sel a ^^^ acc (fun i=>rows (a+i)) (fun i=>sel (a+i)) b := by
  induction b with
  | zero => simp [acc]
  | succ b ih => rw [Nat.add_succ,acc,acc,ih,Nat.xor_assoc]

theorem append_val {rows sel : Nat → Nat} {a b x y : Nat}
    (previous : acc rows sel a=x)
    (part : x ^^^ acc (fun i=>rows (a+i)) (fun i=>sel (a+i)) b=y) :
    acc rows sel (a+b)=y := by
  rw [acc_add,previous,part]

end FriedlandCapPacked

#print axioms FriedlandCapPacked.append_val
