import FriedlandTwoFifthsPropagation

/-! Arithmetic of the rounded two-fifths line, including the first critical period. -/

namespace FriedlandCompleteLine

open FriedlandTwoFifths (third price)

/-- The parameter count is a linear function and a floor, with a one-point
adjustment for four of the 120 congruence classes. -/
def closedRank (b : ℕ) : ℕ :=
  9*b - b/24 - if FriedlandPeriod120.lowCharge (b%120) then 1 else 0

private theorem first_counts : ∀ i : Fin 47, price (193+i.val) = closedRank (193+i.val) := by
  decide

theorem count_eq (b : ℕ) (critical : 193 ≤ b) : price b = closedRank b := by
  by_cases large : 240 ≤ b
  · let m := b/120
    let i := b%120
    have reassemble : 120*m+i=b := Nat.div_add_mod b 120
    have count := FriedlandPeriod120.price m i (Nat.mod_lt _ (by decide)) (by dsimp [m]; omega)
    rw [reassemble] at count
    rw [count]
    unfold FriedlandPeriod120.sharp FriedlandPeriod120.charge closedRank
    change 1075*m + (9*i - i/24 - (if FriedlandPeriod120.lowCharge i then 1 else 0)) =
      9*b-b/24-(if FriedlandPeriod120.lowCharge i then 1 else 0)
    have room : i<120 := Nat.mod_lt _ (by decide)
    by_cases h : FriedlandPeriod120.lowCharge i
    · have positive : 0 < i := by unfold FriedlandPeriod120.lowCharge at h; omega
      simp only [if_pos h]
      omega
    · simp only [if_neg h, Nat.sub_zero]
      omega
  · have k : b-193<47 := by omega
    simpa only [show 193+(b-193)=b by omega] using first_counts ⟨b-193,k⟩

theorem count_period (b : ℕ) (critical : 193 ≤ b) : price (b+120) = price b + 1075 := by
  rw [count_eq _ (by omega), count_eq b critical]
  unfold closedRank
  rw [show (b+120)%120=b%120 by omega]
  by_cases h : FriedlandPeriod120.lowCharge (b%120) <;> simp [h] <;> omega

end FriedlandCompleteLine

#print axioms FriedlandCompleteLine.count_eq
#print axioms FriedlandCompleteLine.count_period
