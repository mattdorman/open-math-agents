import FriedlandPackedRows

/-! The closed-form packed identity word has the corresponding unit in every lane. -/

namespace FriedlandPackedRows

private theorem shift_digit (s i w : ℕ) : digit s (i+1) w = digit s i (w/(2^s)) := by
  unfold digit
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [show s*(i+1)=s+s*i by ring,Nat.pow_add]

/-- Multiplying the geometric word of stride s+1 by an offset power of two
places unit number off+i in lane i, provided that each unit fits in s bits. -/
theorem offset_diagonal_digit {s off n : ℕ} (fit : off+n ≤ s) (i : Fin n) :
    digit s i.val (2^off * geom (s+1) n) = 2^(off+i.val) := by
  induction n generalizing off with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have small : 2^off < 2^s := Nat.pow_lt_pow_right (by decide) (by omega)
    have pos : 0 < 2^s := Nat.two_pow_pos _
    have split : 2^off * geom (s+1) (n+1) =
        2^s * (2^(off+1)*geom (s+1) n) + 2^off := by
      rw [geom_succ (by omega : 0<s+1),pow_succ,pow_succ]
      ring
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,digit,Nat.mul_zero,Nat.shiftRight_zero,
        split,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]
    · have drop : (2^off*geom (s+1) (n+1))/(2^s)=2^(off+1)*geom (s+1) n := by
        rw [split,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]
      rw [Fin.val_succ,shift_digit,drop,ih (off:=off+1) (by omega) j]
      congr 1
      omega

theorem diagonal_digit {s n : ℕ} (hs : n ≤ s) (i : Fin n) :
    digit s i.val (geom (s+1) n) = 2^i.val := by
  simpa only [Nat.zero_add,Nat.pow_zero,Nat.one_mul] using
    (offset_diagonal_digit (off:=0) (s:=s) (n:=n) (by omega) i)

/-- A single equality between the packed row combination and the closed-form
identity word suffices to certify linear independence of all n columns. -/
theorem kernel_of_diagonal {s n m : ℕ} (rows selectors : ℕ → ℕ)
    (hs : n ≤ s) (bound : ∀ k : Fin m, rows k.val < 2^s)
    (mask : ∀ k : Fin m, selectors k.val &&& geom s n = selectors k.val)
    (checked : acc rows selectors m = geom (s+1) n)
    (v : Fin n → ZMod 2)
    (van : ∀ k : Fin m, (∑ j : Fin n, FriedlandBinaryRows.bit (rows k.val) j.val * v j)=0) :
    v = 0 := by
  by_cases ns : n=0
  · subst n
    funext j
    exact Fin.elim0 j
  · exact kernel_of_packed rows selectors (by omega) bound mask checked id (diagonal_digit hs) v van

end FriedlandPackedRows

#print axioms FriedlandPackedRows.diagonal_digit
#print axioms FriedlandPackedRows.kernel_of_diagonal
