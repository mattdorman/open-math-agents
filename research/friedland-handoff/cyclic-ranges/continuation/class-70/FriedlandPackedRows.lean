import FriedlandBinaryRows
import FriedlandPackedDefs

/-! Carry-free selector lanes for reflected binary matrix row combinations. -/

namespace FriedlandPackedRows

open FriedlandBinaryRows (bit)

private def series (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b*series b k+1

private theorem geometric_identity {b : ℕ} (hb : 1 < b) (n : ℕ) :
    (b-1)*series b n+1=b^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,pow_succ,←ih]
    have he : b-1+1=b := by omega
    calc (b-1)*(b*series b n+1)+1 = (b-1)*series b n*b+(b-1+1) := by ring
         _ = ((b-1)*series b n+1)*b := by rw [he];ring

private theorem base_big {s : ℕ} (hs : 0 < s) : 1 < 2^s := by
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s by omega)
  rw [Nat.pow_one] at step
  omega

private theorem geom_eq {s : ℕ} (hs : 0 < s) (n : ℕ) : geom s n=series (2^s) n := by
  have big := base_big hs
  have eq := geometric_identity big n
  unfold geom
  rw [Nat.pow_mul,←eq,Nat.add_sub_cancel,Nat.mul_comm (2^s-1),Nat.mul_div_cancel _ (by omega)]

theorem geom_succ {s : ℕ} (hs : 0 < s) (n : ℕ) :
    geom s (n+1) = 2^s*geom s n+1 := by
  rw [geom_eq hs,geom_eq hs,series]

private theorem digit_next (s i w : ℕ) : digit s (i+1) w = digit s i (w/(2^s)) := by
  unfold digit
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [show s*(i+1)=s+s*i by ring,Nat.pow_add]

private theorem digit_xor (s i x y : ℕ) :
    digit s i (x ^^^ y) = digit s i x ^^^ digit s i y := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
  simp only [Nat.shiftRight_eq_div_pow]

/-- A selected copy of a row never produces a carry into the next lane. -/
theorem selector_digit {s row : ℕ} (hs : 0 < s) (bound : row < 2^s)
    (lanes selector : ℕ) (mask : selector &&& geom s lanes = selector) (i : ℕ) :
    digit s i (selector*row)=0 ∨ digit s i (selector*row)=row := by
  induction lanes generalizing selector i with
  | zero =>
    have gz : geom s 0=0 := by rw [geom_eq hs,series]
    rw [gz,Nat.and_zero] at mask
    subst selector
    simp [digit]
  | succ lanes ih =>
    have big := base_big hs
    have pos : 0 < 2^s := by omega
    have low := congrArg (· % (2^s)) mask
    simp only [Nat.and_mod_two_pow,geom_succ hs,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt big,Nat.and_one_is_mod] at low
    have twice := Nat.mod_lt (selector%(2^s)) (by decide : 0 < 2)
    have options : selector%2^s=0 ∨ selector%2^s=1 := by omega
    have high := congrArg (· / (2^s)) mask
    simp only [Nat.and_div_two_pow,geom_succ hs,Nat.mul_add_div pos,
      Nat.div_eq_of_lt big,Nat.add_zero] at high
    have small : (selector%2^s)*row < 2^s := by
      rcases options with z|one
      · simpa only [z,Nat.zero_mul] using pos
      · simpa only [one,Nat.one_mul] using bound
    have split : selector*row = 2^s*((selector/2^s)*row)+(selector%2^s)*row := by
      calc selector*row = (2^s*(selector/2^s)+selector%2^s)*row :=
             congrArg (· * row) (Nat.div_add_mod selector (2^s)).symm
           _ = _ := by ring
    cases i with
    | zero =>
      have atZero : digit s 0 (selector*row) = (selector%2^s)*row := by
        simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,split,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]
      rw [atZero]
      rcases options with z|one
      · exact Or.inl (by rw [z,Nat.zero_mul])
      · exact Or.inr (by rw [one,Nat.one_mul])
    | succ i =>
      have next : (selector*row)/(2^s)=(selector/(2^s))*row := by
        rw [split,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]
      rw [digit_next,next]
      exact ih (selector/(2^s)) high i

private def dotRow {n : ℕ} (v : Fin n → ZMod 2) (w : ℕ) : ZMod 2 :=
  ∑ j : Fin n, bit w j.val * v j

private theorem dot_xor {n : ℕ} (v : Fin n → ZMod 2) (x y : ℕ) :
    dotRow v (x ^^^ y)=dotRow v x+dotRow v y := by
  have entry (j : ℕ) : bit (x ^^^ y) j=bit x j+bit y j := by
    simp only [bit,Nat.testBit_xor]
    cases x.testBit j <;> cases y.testBit j <;> decide
  simp only [dotRow,entry,add_mul,Finset.sum_add_distrib]

private theorem dot_zero {n : ℕ} (v : Fin n → ZMod 2) : dotRow v 0=0 := by
  simp [dotRow,bit]

private theorem lane_vanishes {s n lanes : ℕ} (hs : 0 < s) (rows selectors : ℕ → ℕ)
    (v : Fin n → ZMod 2) (i m : ℕ) (bound : ∀ k<m, rows k<2^s)
    (mask : ∀ k<m, selectors k &&& geom s lanes=selectors k)
    (van : ∀ k<m, dotRow v (rows k)=0) : dotRow v (digit s i (acc rows selectors m))=0 := by
  induction m with
  | zero => simpa [acc,digit] using dot_zero v
  | succ k ih =>
    rw [acc,digit_xor,dot_xor,ih (fun j h => bound j (by omega))
      (fun j h => mask j (by omega)) (fun j h => van j (by omega)),zero_add]
    obtain no|yes := selector_digit hs (bound k (by omega)) lanes (selectors k) (mask k (by omega)) i
    · rw [no,dot_zero]
    · rw [yes,van k (by omega)]

/-- A verified unit in one packed lane kills the corresponding coordinate
of every vector orthogonal to the original rows. -/
theorem component_zero {s n m lanes target : ℕ} (rows selectors : ℕ → ℕ)
    (hs : 0 < s) (bound : ∀ k : Fin m, rows k.val < 2^s)
    (mask : ∀ k : Fin m, selectors k.val &&& geom s lanes = selectors k.val)
    (checked : acc rows selectors m=target) (lane : Fin lanes) (coord : Fin n)
    (unit : digit s lane.val target=2^coord.val)
    (v : Fin n → ZMod 2)
    (van : ∀ k : Fin m, (∑ j : Fin n, bit (rows k.val) j.val * v j)=0) : v coord=0 := by
  have z:=lane_vanishes hs rows selectors v lane.val m (fun k hk => bound ⟨k,hk⟩)
    (fun k hk => mask ⟨k,hk⟩) (fun k hk => van ⟨k,hk⟩)
  rw [checked,unit] at z
  simpa [dotRow,bit,Nat.testBit_two_pow,←Fin.ext_iff] using z

/-- Unit lanes covering every column certify trivial right kernel. -/
theorem kernel_of_packed {s n m lanes target : ℕ} (rows selectors : ℕ → ℕ)
    (hs : 0 < s) (bound : ∀ k : Fin m, rows k.val < 2^s)
    (mask : ∀ k : Fin m, selectors k.val &&& geom s lanes = selectors k.val)
    (checked : acc rows selectors m=target) (lane : Fin n → Fin lanes)
    (units : ∀ i, digit s (lane i).val target=2^i.val)
    (v : Fin n → ZMod 2)
    (van : ∀ k : Fin m, (∑ j : Fin n, bit (rows k.val) j.val * v j)=0) : v=0 := by
  funext i
  exact component_zero rows selectors hs bound mask checked (lane i) i (units i) v van

end FriedlandPackedRows

#print axioms FriedlandPackedRows.selector_digit
#print axioms FriedlandPackedRows.component_zero
#print axioms FriedlandPackedRows.kernel_of_packed
