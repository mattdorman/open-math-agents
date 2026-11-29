import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1
-- Credit: @mattdorman
-- One n that meets the split carry bounds at length k meets them at every shorter length.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H1 := by
  intro k k' n hk' ⟨hsmall, hlarge⟩
  constructor
  · intro p hp hp'
    have hpK : p ≤ k + 1 := by omega
    have hsub : range (k' + 1) ⊆ range (k + 1) := by
      intro i hi
      simp only [mem_range] at hi ⊢
      omega
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans
      (hsmall p hp hpK)
  · intro p hp hp' i hi
    by_cases hbig : k + 1 < p
    · exact hlarge p hp hbig i (hi.trans hk')
    · have hpK : p ≤ k + 1 := by omega
      have hiK : i ∈ range (k + 1) := by
        simp only [mem_range]
        omega
      exact (single_le_sum (fun _ _ => Nat.zero_le _) hiK).trans (hsmall p hp hpK)
