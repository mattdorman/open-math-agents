import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! A reflected binary row-rank test with a proof of injectivity.
Each row is represented by the natural number whose bits are its entries. -/

namespace FriedlandBinaryRows

def bit (w j : ℕ) : ZMod 2 := if w.testBit j then 1 else 0

private def value {n : ℕ} (v : Fin n → ZMod 2) (w : ℕ) : ZMod 2 :=
  ∑ j : Fin n, bit w j.val * v j

private theorem bit_xor (x y k : ℕ) : bit (x ^^^ y) k = bit x k + bit y k := by
  simp only [bit, Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> decide

private theorem value_xor {n : ℕ} (v : Fin n → ZMod 2) (x y : ℕ) :
    value v (x ^^^ y) = value v x + value v y := by
  simp only [value, bit_xor, add_mul, Finset.sum_add_distrib]

private theorem value_zero {n : ℕ} (v : Fin n → ZMod 2) : value v 0 = 0 := by
  simp [value, bit]

private def insert (bank : Array ℕ) : ℕ → ℕ → Array ℕ
  | 0, _ => bank
  | fuel+1, w =>
    if w = 0 then bank else
      let j := w.log2
      let old := bank[j]?.getD 0
      if old = 0 then bank.setIfInBounds j w else insert bank fuel (w ^^^ old)

private def echelon (n : ℕ) (rows : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate n 0
  | k+1 => insert (echelon n rows k) (n+1) (rows k)

/-- The elimination produced a leading row at every column. -/
def full (n m : ℕ) (rows : ℕ → ℕ) : Bool :=
  let bank := echelon n rows m
  (List.range n).all fun i =>
    let w := bank[i]?.getD 0
    decide (2^i ≤ w ∧ w < 2^(i+1))

private def Vanishes {n : ℕ} (v : Fin n → ZMod 2) (bank : Array ℕ) : Prop :=
  ∀ i : ℕ, value v (bank[i]?.getD 0) = 0

private theorem insert_sound {n : ℕ} (v : Fin n → ZMod 2) (bank : Array ℕ)
    (good : Vanishes v bank) (fuel w : ℕ) (zero : value v w = 0) :
    Vanishes v (insert bank fuel w) := by
  induction fuel generalizing w with
  | zero => exact good
  | succ fuel ih =>
    unfold insert
    split
    · exact good
    · dsimp only
      split
      · intro i
        rw [Array.getElem?_setIfInBounds]
        split
        · split <;> simp [zero, value_zero]
        · exact good i
      · exact ih _ (by rw [value_xor, zero, good, zero_add])

private theorem echelon_sound {n : ℕ} (v : Fin n → ZMod 2) (rows : ℕ → ℕ) (m : ℕ)
    (van : ∀ i < m, value v (rows i) = 0) : Vanishes v (echelon n rows m) := by
  induction m with
  | zero =>
    intro i
    simp only [echelon, Array.getElem?_replicate]
    split <;> exact value_zero v
  | succ m ih =>
    exact insert_sound v _ (ih (fun i hi => van i (by omega))) _ _ (van m (by omega))

/-- A vector orthogonal to every row of a matrix passing the test is zero. -/
theorem rowZero {n m : ℕ} (rows : ℕ → ℕ) (ok : full n m rows = true)
    (v : Fin n → ZMod 2)
    (van : ∀ i : Fin m, (∑ j : Fin n, bit (rows i.val) j.val * v j) = 0) : v = 0 := by
  let bank := echelon n rows m
  have rowsZero : Vanishes v bank := echelon_sound v rows m fun i hi => van ⟨i,hi⟩
  have bounds (i : Fin n) :
      2^i.val ≤ bank[i.val]?.getD 0 ∧ bank[i.val]?.getD 0 < 2^(i.val+1) := by
    have h := (List.all_eq_true.mp ok) i.val (List.mem_range.mpr i.isLt)
    exact of_decide_eq_true h
  have cleared (k : ℕ) (hk : k<n) : v ⟨k,hk⟩=0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      let i : Fin n := ⟨k,hk⟩
      let w := bank[k]?.getD 0
      have bnd : 2^k ≤ w ∧ w < 2^(k+1) := bounds i
      have ⟨lo,hi⟩ := bnd
      have own : bit w k=1 := by
        simp only [bit, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lo hi, if_true]
      have only : value v w = bit w i.val * v i := by
        apply Finset.sum_eq_single i
        · intro j _ jne
          by_cases lt : j.val < k
          · rw [show v j = 0 from ih j.val lt j.isLt, mul_zero]
          · have dif : j.val ≠ k := fun same => jne (Fin.ext same)
            have upper : w < 2^j.val := hi.trans_le (Nat.pow_le_pow_of_le (by decide) (by omega))
            simp [bit, Nat.testBit_lt_two_pow upper]
        · simp
      have z : value v w=0 := rowsZero k
      rw [only, show bit w i.val=1 from own, one_mul] at z
      exact z
  funext j
  exact cleared j.val j.isLt

end FriedlandBinaryRows

#print axioms FriedlandBinaryRows.rowZero
