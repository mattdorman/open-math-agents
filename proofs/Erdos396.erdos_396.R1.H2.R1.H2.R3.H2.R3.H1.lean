import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R3
-- Credit: @mattdorman
-- A prime larger than the window divides at most one shift, so the valuation sum is one term.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro k n p m hp hkn hpk hind
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · rcases hex with ⟨i, hi, hdiv⟩
    have hiL : i ≤ k := by
      have : i < k + 1 := mem_range.mp hi
      omega
    have huniq : ∀ j ∈ range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
      intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      have hjL : j ≤ k := by
        have : j < k + 1 := mem_range.mp hj
        omega
      by_cases hij : i ≤ j
      · have hgap : 0 < j - i := by omega
        have hsum : (n - j) + (j - i) = n - i := by omega
        have hpdiff : p ∣ j - i :=
          (Nat.dvd_add_iff_right hdj).mpr (by rw [hsum]; exact hdiv)
        have : p ≤ j - i := Nat.le_of_dvd hgap hpdiff
        omega
      · have hgap : 0 < i - j := by omega
        have hsum : (n - i) + (i - j) = n - j := by omega
        have hpdiff : p ∣ i - j :=
          (Nat.dvd_add_iff_right hdiv).mpr (by rw [hsum]; exact hdj)
        have : p ≤ i - j := Nat.le_of_dvd hgap hpdiff
        omega
    rw [sum_eq_single i huniq (fun hnot => absurd hi hnot)]
    exact hind i hiL
  · have hzero : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
      intro i hi
      exact padicValNat.eq_zero_of_not_dvd (fun hdj => hex ⟨i, hi, hdj⟩)
    rw [sum_eq_zero hzero]
    exact Nat.zero_le _
