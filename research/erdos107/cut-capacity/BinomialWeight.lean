import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
Sharp sum inequalities for the truncated binomial weight of Erdős, Tuza and Valtr.
The marginal contribution of index i is a binomial coefficient in row
min (h - 1) (a - 2 + i). Pairing indices across the center gives the equal-sign
inequality. For opposite signs, Pascal's rule or a partition of a single
binomial row gives the desired bound.
-/

namespace Erdos107Capacity

open Finset

/-- A sum of consecutive binomial coefficients. Natural subtraction supplies the lower cutoff. -/
def W (h a c : ℕ) : ℕ :=
  let d := min (h - 1) (a + c - 2)
  ∑ i ∈ Ico (d + 1 - a) c, d.choose i

theorem W_zero_right (h a : ℕ) : W h a 0 = 0 := by
  simp [W]

/-- Below the truncation threshold the interval is a singleton. -/
theorem W_low {h a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hs : a + c ≤ h + 1) :
    W h a c = (a + c - 2).choose (c - 1) := by
  simp only [W]
  rw [min_eq_right (by omega : a + c - 2 ≤ h - 1)]
  have idx : a + c - 2 + 1 - a = c - 1 := by omega
  rw [idx]
  have one : Ico (c - 1) c = {c - 1} := by
    simpa only [show c - 1 + 1 = c by omega] using Nat.Ico_succ_singleton (c - 1)
  rw [one, sum_singleton]

/-- Above the threshold the ambient row is fixed and both capacities select its endpoints. -/
theorem W_high {h a c : ℕ} (hh : 1 ≤ h) (hs : h + 1 ≤ a + c) :
    W h a c = ∑ i ∈ Ico (h - a) c, (h - 1).choose i := by
  simp only [W]
  rw [min_eq_left (by omega : h - 1 ≤ a + c - 2), show h - 1 + 1 = h by omega]

theorem W_one_right {h a : ℕ} (ha : 1 ≤ a) (hah : a ≤ h) : W h a 1 = 1 := by
  rw [W_low ha (by decide) (by omega)]
  simp

theorem W_one_left {h c : ℕ} (hc : 1 ≤ c) (hch : c ≤ h) : W h 1 c = 1 := by
  rw [W_low (by decide) hc (by omega), show 1 + c - 2 = c - 1 by omega, Nat.choose_self]

theorem W_square {h : ℕ} (hh : 1 ≤ h) : W h h h = 2 ^ (h - 1) := by
  rw [W_high hh (by omega), Nat.sub_self, Nat.Ico_zero_eq_range]
  simpa only [show h - 1 + 1 = h by omega] using Nat.sum_range_choose (h - 1)

theorem W_comm {h a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hah : a ≤ h) (hch : c ≤ h) :
    W h a c = W h c a := by
  by_cases hs : a + c ≤ h + 1
  · rw [W_low ha hc hs, W_low hc ha (by omega), Nat.add_comm c a]
    exact Nat.choose_symm_of_eq_add (by omega)
  · rw [W_high (by omega) (by omega), W_high (by omega) (by omega)]
    calc
      (∑ i ∈ Ico (h - a) c, (h - 1).choose i)
          = ∑ i ∈ Ico (h - a) c, (h - 1).choose (h - 1 - i) := by
              apply sum_congr rfl
              intro i hi
              have := (mem_Ico.mp hi).2
              exact (Nat.choose_symm (by omega : i ≤ h - 1)).symm
      _ = ∑ i ∈ Ico (h - c) a, (h - 1).choose i := by
        rw [sum_Ico_reflect (Nat.choose (h - 1)) (h - a) (by omega)]
        rw [show h - 1 + 1 - c = h - c by omega,
            show h - 1 + 1 - (h - a) = a by omega]

/-- The contribution made by adding index i to the right capacity, for left capacity at least two. -/
def increment (h a i : ℕ) : ℕ :=
  (min (h - 1) (a - 2 + i)).choose i

theorem W_succ {h a : ℕ} (ha : 2 ≤ a) (hah : a ≤ h) (i : ℕ) :
    W h a (i + 1) = W h a i + increment h a i := by
  cases i with
  | zero => simp [W_one_right (by omega : 1 ≤ a) hah, W_zero_right, increment]
  | succ k =>
    by_cases hs : a + (k + 1) ≤ h
    · rw [W_low (by omega) (by omega) (by omega),
          W_low (by omega) (by omega) (by omega)]
      unfold increment
      rw [min_eq_right (by omega : a - 2 + (k + 1) ≤ h - 1)]
      have top : a + (k + 1 + 1) - 2 = (a + (k + 1) - 2) + 1 := by omega
      rw [top, show k + 1 + 1 - 1 = k + 1 by omega,
          show k + 1 - 1 = k by omega, Nat.choose_succ_succ']
      rw [show a - 2 + (k + 1) = a + (k + 1) - 2 by omega]
    · rw [W_high (by omega) (by omega), W_high (by omega) (by omega)]
      unfold increment
      rw [min_eq_left (by omega : h - 1 ≤ a - 2 + (k + 1))]
      exact sum_Ico_succ_top (by omega) _

theorem W_eq_sum_increments {h a : ℕ} (ha : 2 ≤ a) (hah : a ≤ h) (c : ℕ) :
    W h a c = ∑ i ∈ range c, increment h a i := by
  induction c with
  | zero => simp [W_zero_right]
  | succ c ih => rw [W_succ ha hah, sum_range_succ, ih]

theorem W_mono_right {h a u v : ℕ} (ha : 1 ≤ a) (hah : a ≤ h)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvh : v ≤ h) : W h a u ≤ W h a v := by
  by_cases h2 : 2 ≤ a
  · rw [W_eq_sum_increments h2 hah, W_eq_sum_increments h2 hah]
    exact sum_le_sum_of_subset (range_mono huv)
  · have ha1 : a = 1 := by omega
    subst a
    rw [W_one_left hu (by omega), W_one_left (by omega) hvh]

theorem W_mono_left {h c u v : ℕ} (hc : 1 ≤ c) (hch : c ≤ h)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvh : v ≤ h) : W h u c ≤ W h v c := by
  rw [W_comm hu hc (by omega) hch, W_comm (by omega) hc hvh hch]
  exact W_mono_right hc hch hu huv hvh

/-- A binomial row is increasing up to its middle. -/
private theorem choose_mono_first_half {i j m : ℕ} (hij : i ≤ j) (hj : j ≤ m / 2) :
    m.choose i ≤ m.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Reflection extends the comparison as far to the right as the mirror of i. -/
theorem choose_le_within_mirror {i s m : ℕ} (his : i ≤ s) (hsm : i + s ≤ m) :
    m.choose i ≤ m.choose s := by
  by_cases hs : s ≤ m / 2
  · exact choose_mono_first_half his hs
  · rw [← Nat.choose_symm (by omega : s ≤ m)]
    exact choose_mono_first_half (by omega) (by omega)

/-- The truncated rows have the same one-sided comparison across their center. -/
theorem increment_le_within_mirror {h a i s : ℕ} (his : i ≤ s) (hsum : i + s ≤ h - 1) :
    increment h a i ≤ increment h a s := by
  unfold increment
  by_cases hs : a - 2 + s ≤ h - 1
  · rw [min_eq_right hs, min_eq_right (by omega : a - 2 + i ≤ h - 1)]
    rw [← Nat.choose_symm_add (a := a - 2) (b := i),
        ← Nat.choose_symm_add (a := a - 2) (b := s)]
    exact Nat.choose_le_choose _ (by omega)
  · rw [min_eq_left (by omega : h - 1 ≤ a - 2 + s)]
    exact (Nat.choose_le_choose i (min_le_left _ _)).trans (choose_le_within_mirror his hsum)

private theorem W_same_ordered {h a u v : ℕ} (ha : 2 ≤ a) (hah : a ≤ h)
    (hu : 1 ≤ u) (huv : u ≤ v) (hs : u + v ≤ h) :
    W h a u + W h a v ≤ W h a (u + v) := by
  have embed : (∑ i ∈ range u, increment h a i) ≤
      ∑ i ∈ Ico v (u + v), increment h a i := by
    rw [range_eq_Ico]
    calc
      (∑ i ∈ Ico 0 u, increment h a i)
          ≤ ∑ i ∈ Ico 0 u, increment h a (u + v - 1 - i) := by
            apply sum_le_sum
            intro i hi
            have := (mem_Ico.mp hi).2
            exact increment_le_within_mirror (by omega) (by omega)
      _ = ∑ i ∈ Ico v (u + v), increment h a i := by
        rw [sum_Ico_reflect (increment h a) 0 (by omega)]
        rw [show u + v - 1 + 1 - u = v by omega,
            show u + v - 1 + 1 - 0 = u + v by omega]
  rw [W_eq_sum_increments ha hah, W_eq_sum_increments ha hah, W_eq_sum_increments ha hah]
  rw [← sum_range_add_sum_Ico (increment h a) (by omega : v ≤ u + v)]
  omega

theorem W_same {h a c u v : ℕ} (ha : 2 ≤ a) (hah : a ≤ h) (hch : c ≤ h)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : u + v ≤ c) :
    W h a u + W h a v ≤ W h a c := by
  suffices split : W h a u + W h a v ≤ W h a (u + v) from
    split.trans (W_mono_right (by omega) hah (by omega) hs hch)
  by_cases huv : u ≤ v
  · exact W_same_ordered ha hah hu huv (by omega)
  · simpa only [add_comm] using W_same_ordered ha hah hv (by omega : v ≤ u) (by omega)

private theorem W_pascal {h a c : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hs : a + c ≤ h + 1) :
    W h a (c - 1) + W h (a - 1) c = W h a c := by
  rw [W_low (by omega) (by omega) (by omega),
      W_low (by omega) (by omega) (by omega),
      W_low (by omega) (by omega) hs]
  have top : a + c - 2 = (a + (c - 1) - 2) + 1 := by omega
  have idx : c - 1 = (c - 1 - 1) + 1 := by omega
  have pascal := Nat.choose_succ_succ' (a + (c - 1) - 2) (c - 1 - 1)
  rw [← top, ← idx, show a + (c - 1) - 2 = a - 1 + c - 2 by omega] at pascal
  rw [show a + (c - 1) - 2 = a - 1 + c - 2 by omega]
  exact pascal.symm

private theorem W_partition {h a c j : ℕ} (hh : 1 ≤ h) (hch : c ≤ h)
    (haj : h - a < j) (hjc : j < c) :
    W h a j + W h (h - j) c = W h a c := by
  rw [W_high hh (by omega), W_high hh (by omega),
      W_high hh (by omega), show h - (h - j) = j by omega]
  exact sum_Ico_consecutive _ (by omega) (by omega)

theorem W_opposite {h a c u v : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hah : a ≤ h)
    (hch : c ≤ h) (hu : 1 ≤ u) (hv : 1 ≤ v) (huc : u < c) (hva : v < a)
    (hs : u + v ≤ h) : W h a u + W h v c ≤ W h a c := by
  by_cases hsmall : a + c ≤ h + 1
  · calc
      W h a u + W h v c ≤ W h a (c - 1) + W h (a - 1) c :=
        Nat.add_le_add (W_mono_right (by omega) hah hu (by omega) (by omega))
          (W_mono_left (by omega) hch hv (by omega) (by omega))
      _ = W h a c := W_pascal ha hc hsmall
  · let j := max u (h - a + 1)
    have huj : u ≤ j := le_max_left _ _
    have haj : h - a + 1 ≤ j := le_max_right _ _
    have hjv : j ≤ h - v := max_le (by omega) (by omega)
    have hjc : j < c := max_lt (by omega) (by omega)
    calc
      W h a u + W h v c ≤ W h a j + W h (h - j) c :=
        Nat.add_le_add (W_mono_right (by omega) hah hu huj (by omega))
          (W_mono_left (by omega) hch hv (by omega) (by omega))
      _ = W h a c := W_partition (by omega) hch (by omega) hjc

end Erdos107Capacity

open Erdos107Capacity in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1.H1 := by
  intro h hh
  constructor
  · exact W_square (by omega)
  · intro cap s t u v valid hu hv hus hvt hsum same
    obtain ⟨hF, hFh⟩ := valid false
    obtain ⟨hT, hTh⟩ := valid true
    change W h (if false = s then u else cap false) (if true = s then u else cap true) +
        W h (if false = t then v else cap false) (if true = t then v else cap true) ≤
        W h (cap false) (cap true)
    cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false]
    · rw [W_comm hu (by omega) (by omega) hTh,
          W_comm hv (by omega) (by omega) hTh,
          W_comm (by omega) (by omega) hFh hTh]
      exact W_same hT hTh hFh hu hv (same rfl)
    · rw [Nat.add_comm]
      exact W_opposite hF hT hFh hTh hv hu hvt hus (by omega)
    · exact W_opposite hF hT hFh hTh hu hv hus hvt hsum
    · exact W_same hF hFh hTh hu hv (same rfl)
