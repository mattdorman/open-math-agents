import SharpGluingObstruction

/-! Quantitative bounds for negative seed ancestry in exact additive cross gluings. -/

namespace FriedlandSharpGluing

open FriedlandTwoFifths (third price)

/-- The four relative growth bounds, using the common denominator 64. -/
def growthWeight (y : ℤ) : ℤ := if y = 9 then 64 else if y = 14 then 104 else if y = 18 then 156 else 169

private theorem weight_bounds (y : ℤ) : 64 ≤ growthWeight y ∧ growthWeight y ≤ 169 := by
  unfold growthWeight
  split_ifs <;> decide

private abbrev Row (m y : ℤ) : Prop :=
  (m = -1 ∧ y = 9) ∨ (m = -1 ∧ y = 14) ∨ (m = -2 ∧ y = 18) ∨ (m = -1 ∧ y = 19)

private theorem row_of_negative {b : ℕ} (neg : mu b < 0) : Row (mu b) (phi b) := by
  rcases negative_values b neg with ⟨_, pair⟩ | ⟨_, pair⟩ | ⟨_, pair⟩ | ⟨_, pair⟩
  · exact Or.inr (Or.inl pair)
  · exact Or.inr (Or.inr (Or.inl pair))
  · exact Or.inl pair
  · exact Or.inr (Or.inr (Or.inr pair))

private theorem table {m n x y : ℤ} (left : Row m x) (right : Row n y) (rise : x < y) :
    (8 * (-m) + y - x) * growthWeight x ≤ 8 * (-m) * growthWeight y := by
  rcases left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases right with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [growthWeight] at *

/-- Along a proper edge whose two endpoints have negative mass, the increase in width must
be paid for by the increase in potential. -/
theorem edge_growth {i b : ℕ} (smaller : i < b) (marks : price i ≤ price b)
    (child : mu i < 0) (parent : mu b < 0) (budget : Budget i b) :
    growthWeight (phi i) * (b : ℤ) ≤ growthWeight (phi b) * (i : ℤ) := by
  have step : 8 * b + third i ≤ 8 * i + third b := by unfold third; omega
  have stepZ : 8 * (b : ℤ) + (third i : ℤ) ≤ 8 * (i : ℤ) + (third b : ℤ) := by exact_mod_cast step
  have height : 8 * ((b : ℤ) - i) ≤ (third b : ℤ) - (third i : ℤ) := by linarith only [stepZ]
  have sides : third i ≤ third b := by unfold third; omega
  have cross := (budget_iff sides marks).mp budget
  have spend := mul_le_mul_of_nonneg_left height (show 0 ≤ -(mu i) by omega)
  have edge : 8 * (-mu i) * (b : ℤ) ≤ (8 * (-mu i) + phi b - phi i) * (i : ℤ) := by
    nlinarith only [cross, spend]
  have rise := strict_potential smaller marks child budget
  have rate := table (row_of_negative child) (row_of_negative parent) rise
  have pos := (weight_bounds (phi i)).1
  apply le_of_mul_le_mul_left (a := 8 * (-mu i)) _ (by omega)
  calc
    _ = growthWeight (phi i) * (8 * (-mu i) * (b : ℤ)) := by ring
    _ ≤ growthWeight (phi i) * ((8 * (-mu i) + phi b - phi i) * (i : ℤ)) :=
      mul_le_mul_of_nonneg_left edge (by omega)
    _ = ((8 * (-mu i) + phi b - phi i) * growthWeight (phi i)) * (i : ℤ) := by ring
    _ ≤ (8 * (-mu i) * growthWeight (phi b)) * (i : ℤ) :=
      mul_le_mul_of_nonneg_right rate (Int.natCast_nonneg i)
    _ = _ := by ring

theorem bounded_ancestor {seeds : Set ℕ} {b : ℕ} (tree : Generated seeds b) (neg : mu b < 0) :
    ∃ s ∈ seeds, mu s < 0 ∧ phi s ≤ phi b ∧ growthWeight (phi s) * (b : ℤ) ≤
      growthWeight (phi b) * (s : ℤ) := by
  induction tree with
  | seed member => exact ⟨_, member, neg, le_rfl, le_rfl⟩
  | @glue b t width smaller sides marks cross children ih =>
    obtain ⟨i, child⟩ := negative_child b width sides marks neg
    obtain ⟨s, member, seedNeg, below, prior⟩ := ih i child
    have bound : price (width i) ≤ price b := by
      rw [← marks]
      exact Finset.single_le_sum (f := fun j => price (width j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have rise := strict_potential (smaller i) bound child (cross i)
    have edge := edge_growth (smaller i) bound child neg (cross i)
    refine ⟨s, member, seedNeg, below.trans rise.le, ?_⟩
    have positive := (weight_bounds (phi (width i))).1
    have seedPositive := (weight_bounds (phi s)).1
    have targetPositive := (weight_bounds (phi b)).1
    apply le_of_mul_le_mul_left (a := growthWeight (phi (width i))) _ (by omega)
    calc
      _ = growthWeight (phi s) * (growthWeight (phi (width i)) * (b : ℤ)) := by ring
      _ ≤ growthWeight (phi s) * (growthWeight (phi b) * (width i : ℤ)) :=
        mul_le_mul_of_nonneg_left edge (by omega)
      _ = growthWeight (phi b) * (growthWeight (phi s) * (width i : ℤ)) := by ring
      _ ≤ growthWeight (phi b) * (growthWeight (phi (width i)) * (s : ℤ)) :=
        mul_le_mul_of_nonneg_left prior (by omega)
      _ = _ := by ring

/-- All four negative classes stop beyond 169/64 times the largest initial seed width. -/
theorem finite_seed_bound (seeds : Finset ℕ) {b : ℕ}
    (tree : Generated (seeds : Set ℕ) b) (neg : mu b < 0) : 64 * b ≤ 169 * seeds.sup id := by
  obtain ⟨s, member, _, _, bound⟩ := bounded_ancestor tree neg
  have capped : 64 * (b : ℤ) ≤ 169 * (s : ℤ) := calc
    _ ≤ growthWeight (phi s) * (b : ℤ) := mul_le_mul_of_nonneg_right (weight_bounds _).1 (Int.natCast_nonneg _)
    _ ≤ growthWeight (phi b) * (s : ℤ) := bound
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_bounds _).2 (Int.natCast_nonneg _)
  have natCap : 64 * b ≤ 169 * s := by exact_mod_cast capped
  exact natCap.trans (Nat.mul_le_mul_left 169 (Finset.le_sup (f := id) member))

end FriedlandSharpGluing

#print axioms FriedlandSharpGluing.edge_growth
#print axioms FriedlandSharpGluing.bounded_ancestor
#print axioms FriedlandSharpGluing.finite_seed_bound
