import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3.H3.R2.H3: the hypothesis is the same as that of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R2.H3.R2.H3; its proof, adapted.

/-! `2 ^ a` is even for `a ≥ 1`, so `1 + 2 ^ a` is odd. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2.H3 := by
  intro a ha
  have ho : Odd (2 ^ a + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, ho⟩
  rw [add_comm]
  exact fun h => (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 h)
