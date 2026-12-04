import InteriorPattern

/-! # Presence masks for the marked interior-swap pattern

A marked type is present if it occurs at least once. The two anchors and
the swapped pair occur at most once each. Counts of the other three types
are allowed to be arbitrary.
-/

namespace E107MarkedPresence
open E107MarkedCut

private def pack (a b c d e f g : Bool) : ℕ :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat

private theorem pack_spec : ∀ a b c d e f g : Bool, pack a b c d e f g < 128 ∧
    ∀ i : Mark, (pack a b c d e f g).testBit i.val = ![a,b,c,d,e,f,g] i := by decide +kernel

def mask (n : Counts) : ℕ :=
  pack (decide (0<n 0)) (decide (0<n 1)) (decide (0<n 2)) (decide (0<n 3))
    (decide (0<n 4)) (decide (0<n 5)) (decide (0<n 6))

theorem mask_lt (n : Counts) : mask n < 128 := (pack_spec _ _ _ _ _ _ _).1

theorem mask_bit (n : Counts) (i : Mark) : (mask n).testBit i.val = decide (0 < n i) := by
  unfold mask
  rw [(pack_spec _ _ _ _ _ _ _).2 i]
  fin_cases i <;> rfl

theorem mask_pos {n : Counts} (pos : 0 < ∑ i, n i) : 0 < mask n := by
  by_contra! h
  have zero : mask n=0 := by omega
  have all (i : Mark) : n i=0 := by
    have b := mask_bit n i
    simp only [zero,Nat.zero_testBit] at b
    exact Nat.eq_zero_of_not_pos (of_decide_eq_false b.symm)
  simp [all] at pos

def Singles (n : Counts) : Prop := ∀ i : Mark, i.val < 4 → n i ≤ 1

private theorem high_bit {m i : ℕ} (small : m < 128) (large : 7 ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) large))

theorem combine_masks {left right n : Counts} (total : ∀ i, left i + right i = n i) :
    mask left ||| mask right = mask n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases h : i<7
  · let j : Mark := ⟨i,h⟩
    change ((mask left).testBit j.val || (mask right).testBit j.val) = (mask n).testBit j.val
    rw [mask_bit,mask_bit,mask_bit,←total j]
    by_cases a : 0<left j <;> by_cases b : 0<right j <;> simp [a,b]
  · rw [high_bit (mask_lt _) (by omega), high_bit (mask_lt _) (by omega), high_bit (mask_lt _) (by omega)]
    rfl

theorem exclusive {left right n : Counts} (total : ∀ i, left i + right i = n i) (single : Singles n) :
    mask left &&& mask right &&& 15 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases h : i<4
  · let j : Mark := ⟨i,by omega⟩
    have either : left j=0 ∨ right j=0 := by
      have := single j h
      have := total j
      omega
    change ((mask left).testBit j.val && (mask right).testBit j.val && (15 : ℕ).testBit i) = false
    rw [mask_bit,mask_bit]
    rcases either with zero|zero <;> simp [zero]
  · rw [Nat.testBit_lt_two_pow (show 15 < 2^i from lt_of_lt_of_le (by decide : 15 < 2^4)
       (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4 ≤ i)))]
    simp

theorem root_mask {k : ℕ} (lo : 2≤k) (hi : k≤13) : mask (E107InteriorPattern.counts k) = 127 := by
  have mid : 0<15-k := by omega
  simp [mask,E107InteriorPattern.counts,pack,mid,show 0<k by omega]

theorem root_singles (k : ℕ) : Singles (E107InteriorPattern.counts k) := by
  intro i hi
  fin_cases i <;> first | (exfalso; revert hi; decide) | exact Nat.le_refl 1

#print axioms combine_masks
#print axioms exclusive
end E107MarkedPresence
