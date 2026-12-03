import FriedlandCapPackedDefs
import FriedlandPackedDiagonal

/-! Transport and blockwise soundness for positive characteristic-two cap certificates. -/

namespace FriedlandCapPacked
open FriedlandPackedRows FriedlandBinaryRows

theorem kill {n m : ℕ} {rows : ℕ → ℕ} (h : Full n m rows)
    (v : Fin n → ZMod 2) (van : ∀ i : Fin m,(∑ j : Fin n, bit (rows i.val) j.val*v j)=0) : v=0 := by
  obtain ⟨bound,sel,mask,ok⟩:=h
  exact kernel_of_diagonal rows sel (Nat.le_refl n) bound mask ok v van

theorem kill_at {n m off len : ℕ} {rows : ℕ → ℕ} (positive : 0 < n)
    (bound : ∀ i : Fin m,rows i.val < 2^n) (h : Slice n m off len rows) (fit : off+len ≤ n)
    (v : Fin n → ZMod 2) (van : ∀ i : Fin m,(∑ j : Fin n, bit (rows i.val) j.val*v j)=0)
    (i : Fin n) (lo : off ≤ i.val) (hi : i.val < off+len) : v i=0 := by
  obtain ⟨sel,mask,ok⟩:=h
  let j : Fin len := ⟨i.val-off,by omega⟩
  have unit:=offset_diagonal_digit fit j
  have add : off+j.val=i.val := by dsimp only [j];omega
  rw [add] at unit
  exact component_zero rows sel positive bound mask ok j i unit v van

private theorem acc_same (x y sel : ℕ → ℕ) (m : ℕ) (eq : ∀ k<m,x k=y k) :
    acc x sel m=acc y sel m := by
  induction m with
  | zero => rfl
  | succ n ih => rw [acc,acc,ih (fun k hk=>eq k (by omega)),eq n (by omega)]

theorem transfer {n m : ℕ} {x y : ℕ → ℕ} (eq : ∀ i : Fin m,x i.val=y i.val)
    (cert : Full n m x) : Full n m y := by
  obtain ⟨bound,sel,mask,ok⟩:=cert
  refine ⟨fun i=> (eq i) ▸ bound i,sel,mask,?_⟩
  rwa [←acc_same x y sel m (fun k hk=>eq ⟨k,hk⟩)]

end FriedlandCapPacked

#print axioms FriedlandCapPacked.kill
#print axioms FriedlandCapPacked.kill_at
#print axioms FriedlandCapPacked.transfer
