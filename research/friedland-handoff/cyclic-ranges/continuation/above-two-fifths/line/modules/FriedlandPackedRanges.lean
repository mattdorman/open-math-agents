import FriedlandPackedTiles

/-! Finite natural-number intervals for bounded packed-word readbacks. -/

namespace FriedlandCapPacked

abbrev Range (P : Nat → Prop) (off len : Nat) : Prop := ∀ i : Fin len, P (off+i.val)

theorem range_add {P : Nat → Prop} {o a b : Nat}
    (left : Range P o a) (right : Range P (o+a) b) : Range P o (a+b) := by
  intro i
  by_cases ha : i.val<a
  · exact left ⟨i.val,ha⟩
  · have within := i.isLt
    let j : Fin b := ⟨i.val-a,by omega⟩
    have eq : o+i.val=o+a+j.val := by dsimp only [j]; omega
    rw [eq]
    exact right j

end FriedlandCapPacked

#print axioms FriedlandCapPacked.range_add
