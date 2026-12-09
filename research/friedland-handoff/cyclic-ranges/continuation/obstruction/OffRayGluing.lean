import SharpGluingObstruction

/-! Class-71 gluing obstruction with arbitrary dimension-feasible off-ray source blocks. -/

namespace FriedlandSharpGluing

open FriedlandTwoFifths (price third)
open FriedlandPeriodCore.CriticalAugmented

abbrev blockMu (b r : ℕ) : ℤ := 24 * (r : ℤ) - 215 * (b : ℤ)
abbrev blockPhi (n r : ℕ) : ℤ := 24 * (r : ℤ) - 25 * (n : ℤ) + 1720
abbrev Feasible (b n r : ℕ) : Prop := 10 * b * n ≤ r * (b + n + 8)
abbrev CrossVolume (b₀ n₀ r₀ n r : ℕ) : Prop := 10 * b₀ * (n - n₀) ≤ b₀ * (r - r₀) + r₀ * (n - n₀)

theorem volume_identity (b n r : ℕ) :
    (b : ℤ) * blockPhi n r + ((n : ℤ) + 8) * blockMu b r =
      24 * ((r : ℤ) * ((b : ℤ) + n + 8) - 10 * (b : ℤ) * n) := by
  unfold blockPhi blockMu
  ring

private theorem threshold {b t φ k v : ℤ} (bp : 0 < b) (kp : 0 < k) (tk : k ≤ t)
    (mass : t ≤ 215 * b) (cost : t * (215 * b + 1920 - t) ≤ (25 * b + t) * φ)
    (limit : v ≤ 19) (rate : 25 * v < 214 * k) : v < φ := by
  by_contra! low
  have scaled := mul_le_mul_of_nonneg_left low (show 0 ≤ 25 * b + t by omega)
  have upper : t * (215 * b + 1920 - v - t) ≤ 25 * v * b := by nlinarith only [cost, scaled]
  by_cases small : t ≤ b
  · have floor : k * (214 * b) ≤ t * (215 * b + 1920 - v - t) := calc
      _ ≤ t * (214 * b) := mul_le_mul_of_nonneg_right tk (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have contradiction := mul_lt_mul_of_pos_right rate bp
    nlinarith only [floor, upper, contradiction]
  · have floor := mul_le_mul_of_nonneg_left (show 1901 ≤ 215 * b + 1920 - v - t by omega)
      (show 0 ≤ t by omega)
    have cheap := mul_le_mul_of_nonneg_right (show 25 * v ≤ 475 by omega) bp.le
    omega

/-- Negative mass costs at least nine units of potential; mass at most −2 costs at least eighteen. -/
theorem feasible_thresholds (b n r : ℕ) (feasible : Feasible b n r) (negative : blockMu b r < 0) :
    9 ≤ blockPhi n r ∧ (blockMu b r ≤ -2 → 18 ≤ blockPhi n r) := by
  let t := -blockMu b r
  have paid : (10 : ℤ) * b * n ≤ (r : ℤ) * ((b : ℤ) + n + 8) := by exact_mod_cast feasible
  have available : 0 ≤ (b : ℤ) * blockPhi n r - ((n : ℤ) + 8) * t := by
    have balance := volume_identity b n r
    dsimp only [t]
    nlinarith only [balance, paid]
  have positive : 1 ≤ t := by dsimp only [t]; omega
  have mass : t ≤ 215 * (b : ℤ) := by dsimp only [t, blockMu]; have := Int.natCast_nonneg r; omega
  have bp : 0 < (b : ℤ) := by omega
  have eliminate : 25 * ((n : ℤ) + 8) = 215 * (b : ℤ) + 1920 - t - blockPhi n r := by
    dsimp only [t, blockPhi, blockMu]
    ring
  have bound : t * (215 * (b : ℤ) + 1920 - t) ≤ (25 * (b : ℤ) + t) * blockPhi n r := by
    have scaled := congrArg (t * ·) eliminate
    nlinarith only [scaled, available]
  refine ⟨threshold (k := 1) (v := 8) bp (by decide) positive mass bound (by decide) (by decide), ?_⟩
  intro two
  exact threshold (k := 2) (v := 17) bp (by decide) (by dsimp only [t]; omega) mass bound
    (by decide) (by decide)

theorem feasible_minimum (b n r : ℕ) (feasible : Feasible b n r) (negative : blockMu b r < 0) :
    9 ≤ blockPhi n r := (feasible_thresholds b n r feasible negative).1

/-- A proper-width source of negative mass strictly loses potential relative to its target,
even when its third width is the entire target third width. -/
theorem off_ray_descent {b₀ n₀ r₀ b n r : ℕ} (proper : b₀ < b) (slices : n₀ ≤ n)
    (source : blockMu b₀ r₀ < 0) (target : -215 ≤ blockMu b r) (cross : CrossVolume b₀ n₀ r₀ n r) :
    blockPhi n₀ r₀ < blockPhi n r := by
  have fewer : r₀ < r := by unfold blockMu at source target; omega
  by_cases same : n₀ = n
  · rw [same]
    unfold blockPhi
    omega
  have rise : (0 : ℤ) < (n : ℤ) - (n₀ : ℤ) := by omega
  have debit := mul_neg_of_neg_of_pos source rise
  have marks := fewer.le
  unfold CrossVolume at cross
  zify [slices, marks] at cross
  have identity := cross_identity b₀ n₀ r₀ n r
  have paid : 0 ≤ (b₀ : ℤ) * (blockPhi n r - blockPhi n₀ r₀) +
      blockMu b₀ r₀ * ((n : ℤ) - n₀) := by
    unfold blockPhi blockMu
    linarith only [cross, identity]
  by_contra! reverse
  have loss := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b₀) (sub_nonpos.mpr reverse)
  omega

private theorem negative_source {I : Type*} [Fintype I] {b r : ℕ} (width marks : I → ℕ)
    (sides : (∑ i, width i) = b) (budget : (∑ i, marks i) ≤ r) (target : blockMu b r < 0) :
    ∃ i, blockMu (width i) (marks i) < 0 := by
  classical
  have widths : (∑ i, (width i : ℤ)) = (b : ℤ) := by exact_mod_cast sides
  have ranks : (∑ i, (marks i : ℤ)) ≤ (r : ℤ) := by exact_mod_cast budget
  have total : (∑ i, blockMu (width i) (marks i)) = 24 * (∑ i, (marks i : ℤ)) - 215 * (b : ℤ) := by
    simp only [blockMu, Finset.sum_sub_distrib, ← Finset.mul_sum, widths]
  by_contra! nonnegative
  have all := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nonnegative i)
  unfold blockMu at target
  omega

/-- At a critical class-71 target, an arbitrary proper-width, volume-feasible decomposition
with at most the target rank has a negative source whose pure cross is deficient. -/
theorem deficient_off_ray_child {I : Type*} [Fintype I] (b : ℕ) (critical : 193 ≤ b) (class71 : b % 120 = 71)
    (width slice marks : I → ℕ) (proper : ∀ i, width i < b) (slices : ∀ i, slice i ≤ third b)
    (feasible : ∀ i, Feasible (width i) (slice i) (marks i))
    (sides : (∑ i, width i) = b) (budget : (∑ i, marks i) ≤ price b) :
    ∃ i, blockMu (width i) (marks i) < 0 ∧ ¬ CrossVolume (width i) (slice i) (marks i) (third b) (price b) := by
  obtain ⟨mass, potential⟩ := (classification b critical).2.2.2.1 class71
  change blockMu b (price b) = -1 at mass
  change blockPhi (third b) (price b) = 9 at potential
  obtain ⟨i, negative⟩ := negative_source width marks sides budget (by omega)
  refine ⟨i, negative, ?_⟩
  intro cross
  have lower := feasible_minimum _ _ _ (feasible i) negative
  have decrease := off_ray_descent (proper i) (slices i) negative (by omega) cross
  omega

theorem no_off_ray_pure_split {I : Type*} [Fintype I] (b : ℕ) (critical : 193 ≤ b) (class71 : b % 120 = 71)
    (width slice marks : I → ℕ) (proper : ∀ i, width i < b) (slices : ∀ i, slice i ≤ third b)
    (feasible : ∀ i, Feasible (width i) (slice i) (marks i))
    (sides : (∑ i, width i) = b) (budget : (∑ i, marks i) ≤ price b) :
    ¬ ∀ i, Aug 10 (width i) (third b - slice i) 0 0 (price b - marks i) (marks i) := by
  obtain ⟨i, _, bad⟩ := deficient_off_ray_child b critical class71 width slice marks proper slices feasible sides budget
  intro crosses
  apply bad
  simpa only [Nat.zero_mul, Nat.zero_add, Nat.mul_comm (price b - marks i) (width i)] using pure_volume (crosses i)

/-- A negative off-ray source with a feasible cross into class 70 must have mass exactly −1. -/
theorem class70_negative_source (b : ℕ) (critical : 193 ≤ b) (class70 : b % 120 = 70)
    {i n r : ℕ} (proper : i < b) (slices : n ≤ third b) (feasible : Feasible i n r)
    (negative : blockMu i r < 0) (cross : CrossVolume i n r (third b) (price b)) :
    blockMu i r = -1 ∧ 9 ≤ blockPhi n r ∧ blockPhi n r < 18 := by
  obtain ⟨mass, potential⟩ := (classification b critical).2.2.1 class70
  change blockMu b (price b) = -2 at mass
  change blockPhi (third b) (price b) = 18 at potential
  have below := off_ray_descent proper slices negative (by omega) cross
  obtain ⟨lower, high⟩ := feasible_thresholds i n r feasible negative
  exact ⟨by omega, lower, by omega⟩

end FriedlandSharpGluing

#print axioms FriedlandSharpGluing.feasible_minimum
#print axioms FriedlandSharpGluing.deficient_off_ray_child
#print axioms FriedlandSharpGluing.no_off_ray_pure_split
#print axioms FriedlandSharpGluing.class70_negative_source
