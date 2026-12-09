import FriedlandTwoFifthsPropagation

/-! Necessary conditions for componentwise additive gluing at the exact count on the two-fifths ray. -/

namespace FriedlandSharpGluing

open FriedlandTwoFifths (third price)
open FriedlandPeriodCore.CriticalAugmented

def mu (b : ℕ) : ℤ := 24 * (price b : ℤ) - 215 * (b : ℤ)
def phi (b : ℕ) : ℤ := 24 * (price b : ℤ) - 25 * (third b : ℤ) + 1720

abbrev Classified (s : ℕ) (x y : ℤ) : Prop :=
  (x < 0 ↔ s = 23 ∨ s = 70 ∨ s = 71 ∨ s = 95) ∧
  (s = 23 → x = -1 ∧ y = 14) ∧ (s = 70 → x = -2 ∧ y = 18) ∧
  (s = 71 → x = -1 ∧ y = 9) ∧ (s = 95 → x = -1 ∧ y = 19)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem residue_table : ∀ j : Fin 120, Classified j.val
    (24 * (FriedlandPeriod120.sharp j.val : ℤ) - 215 * (j.val : ℤ))
    (24 * (FriedlandPeriod120.sharp j.val : ℤ) - 25 * (FriedlandPeriod120.rise j.val : ℤ) + 20) := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem prefix_table : ∀ i : Fin 47, Classified ((193 + i.val) % 120)
    (mu (193 + i.val)) (phi (193 + i.val)) := by
  unfold mu phi
  decide

/-- This includes the entire critical prefix 193 through 239, before the period-price theorem starts. -/
theorem classification (b : ℕ) (critical : 193 ≤ b) : Classified (b % 120) (mu b) (phi b) := by
  by_cases first : b < 240
  · have row := prefix_table ⟨b - 193, by omega⟩
    change Classified ((193 + (b - 193)) % 120) (mu (193 + (b - 193))) (phi (193 + (b - 193))) at row
    rwa [Nat.add_sub_of_le critical] at row
  let m := b / 120
  let s := b % 120
  have small : s < 120 := Nat.mod_lt _ (by decide)
  have rep : 120 * m + s = b := Nat.div_add_mod b 120
  have large : 2 ≤ m := by dsimp only [m]; omega
  have cost : price b = 1075 * m + FriedlandPeriod120.sharp s := by
    rw [← rep]
    exact FriedlandPeriod120.price m s small large
  have side : third b = 1032 * m + 68 + FriedlandPeriod120.rise s := by
    rw [← rep]
    unfold third FriedlandPeriod120.rise
    omega
  have μ : mu b = 24 * (FriedlandPeriod120.sharp s : ℤ) - 215 * (s : ℤ) := by
    unfold mu
    rw [cost, ← rep]
    push_cast
    ring
  have φ : phi b = 24 * (FriedlandPeriod120.sharp s : ℤ) - 25 * (FriedlandPeriod120.rise s : ℤ) + 20 := by
    unfold phi
    rw [cost, side]
    push_cast
    ring
  rw [μ, φ]
  exact residue_table ⟨s, small⟩

abbrev NegativeRow (s : ℕ) (x y : ℤ) : Prop :=
  (s = 23 ∧ x = -1 ∧ y = 14) ∨ (s = 70 ∧ x = -2 ∧ y = 18) ∨
  (s = 71 ∧ x = -1 ∧ y = 9) ∨ (s = 95 ∧ x = -1 ∧ y = 19)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem small_widths : ∀ i : Fin 193,
    (mu i.val < 0 ↔ i.val = 23 ∨ i.val = 95 ∨ i.val = 143 ∨ i.val = 190 ∨ i.val = 191) ∧
    (mu i.val < 0 → NegativeRow (i.val % 120) (mu i.val) (phi i.val)) := by
  unfold mu phi
  decide

/-- The four signed rows exhaust negative children at every natural width. -/
theorem negative_values (b : ℕ) (neg : mu b < 0) : NegativeRow (b % 120) (mu b) (phi b) := by
  by_cases critical : 193 ≤ b
  · obtain ⟨sign, h23, h70, h71, h95⟩ := classification b critical
    rcases sign.mp neg with i | i | i | i
    · exact Or.inl ⟨i, h23 i⟩
    · exact Or.inr (Or.inl ⟨i, h70 i⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, h71 i⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, h95 i⟩))
  · exact (small_widths ⟨b, by omega⟩).2 neg

theorem negative_minimum (b : ℕ) (neg : mu b < 0) : 9 ≤ phi b := by
  rcases negative_values b neg with ⟨_, _, cost⟩ | ⟨_, _, cost⟩ | ⟨_, _, cost⟩ | ⟨_, _, cost⟩ <;> omega

/-- The ambient tensor coordinates inject into the listed pure-fibre evaluations. -/
theorem pure_volume {a b c α β γ : ℕ} (room : Aug a b c 0 α β γ) :
    a * b * c ≤ α * a + β * b + γ * c := by
  classical
  obtain ⟨F, detect⟩ := room
  have inj : Function.Injective (rows F).mulVecLin := (injective_rows_iff F).mpr detect
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi, Row, Nat.mul_assoc, Nat.add_assoc] using bound

/-- Exactly the volume test of the pure rectangle extending a source block to its target. -/
abbrev Budget (i b : ℕ) : Prop :=
  10 * i * (third b - third i) ≤ i * (price b - price i) + price i * (third b - third i)

theorem budget_of_cross {i b : ℕ}
    (cross : Aug 10 i (third b - third i) 0 0 (price b - price i) (price i)) : Budget i b := by
  simpa only [Nat.zero_mul, Nat.zero_add, Nat.mul_comm (price b - price i) i] using pure_volume cross

theorem cross_identity (b₀ c₀ r₀ c r : ℤ) :
    24 * (b₀ * (r - r₀) + r₀ * (c - c₀) - 10 * b₀ * (c - c₀)) =
      b₀ * ((24 * r - 25 * c + 1720) - (24 * r₀ - 25 * c₀ + 1720)) +
      (24 * r₀ - 215 * b₀) * (c - c₀) := by ring

theorem budget_iff {i b : ℕ} (sides : third i ≤ third b) (marks : price i ≤ price b) :
    Budget i b ↔ 0 ≤ (i : ℤ) * (phi b - phi i) + mu i * ((third b : ℤ) - (third i : ℤ)) := by
  unfold Budget phi mu
  zify [sides, marks]
  have identity := cross_identity i (third i) (price i) (third b) (price b)
  constructor <;> intro guard <;> linarith only [identity, guard]

/-- Any negative source strictly increases its potential on the way to a larger target. -/
theorem strict_potential {i b : ℕ} (smaller : i < b) (marks : price i ≤ price b)
    (neg : mu i < 0) (budget : Budget i b) : phi i < phi b := by
  have grows : third i < third b := by unfold third; omega
  have growsZ : (third i : ℤ) < (third b : ℤ) := by exact_mod_cast grows
  have rise := sub_pos.mpr growsZ
  have debit := mul_neg_of_neg_of_pos neg rise
  have paid := (budget_iff grows.le marks).mp budget
  by_contra! reverse
  have bound : (i : ℤ) * (phi b - phi i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) (by omega)
  omega

theorem negative_child {I : Type*} [Fintype I] (b : ℕ) (width : I → ℕ)
    (sides : (∑ i, width i) = b) (marks : (∑ i, price (width i)) = price b)
    (neg : mu b < 0) : ∃ i, mu (width i) < 0 := by
  classical
  have sideZ : (∑ i, (width i : ℤ)) = (b : ℤ) := by exact_mod_cast sides
  have priceZ : (∑ i, (price (width i) : ℤ)) = (price b : ℤ) := by exact_mod_cast marks
  have balance : (∑ i, mu (width i)) = mu b := by
    simp only [mu, Finset.sum_sub_distrib, ← Finset.mul_sum, sideZ, priceZ]
  by_contra! all
  have nonneg := Finset.sum_nonneg (s := Finset.univ) (fun i _ => all i)
  omega

/-- A target at minimum negative potential cannot assemble even from children below the critical range. -/
theorem deficient_at_minimum {I : Type*} [Fintype I] (b : ℕ) (neg : mu b < 0) (low : phi b ≤ 9)
    (width : I → ℕ) (smaller : ∀ i, width i < b)
    (sides : (∑ i, width i) = b) (marks : (∑ i, price (width i)) = price b) :
    ∃ i, mu (width i) < 0 ∧ ¬ Budget (width i) b := by
  classical
  obtain ⟨i, childNeg⟩ := negative_child b width sides marks neg
  refine ⟨i, childNeg, ?_⟩
  intro budget
  have bound : price (width i) ≤ price b := by
    rw [← marks]
    exact Finset.single_le_sum (f := fun x => price (width x)) (fun x _ => Nat.zero_le _) (Finset.mem_univ i)
  have increase := strict_potential (smaller i) bound childNeg budget
  have minCost := negative_minimum (width i) childNeg
  omega

/-- Every proper finite additive split of a critical class-71 target has a deficient child. -/
theorem deficient_child {I : Type*} [Fintype I] (b : ℕ) (critical : 193 ≤ b) (class71 : b % 120 = 71)
    (width : I → ℕ) (smaller : ∀ i, width i < b) (sides : (∑ i, width i) = b)
    (marks : (∑ i, price (width i)) = price b) : ∃ i, mu (width i) < 0 ∧ ¬ Budget (width i) b := by
  obtain ⟨mass, cost⟩ := (classification b critical).2.2.2.1 class71
  exact deficient_at_minimum b (by omega) cost.le width smaller sides marks

theorem no_pure_split {I : Type*} [Fintype I] (b : ℕ) (critical : 193 ≤ b) (class71 : b % 120 = 71)
    (width : I → ℕ) (smaller : ∀ i, width i < b)
    (sides : (∑ i, width i) = b) (marks : (∑ i, price (width i)) = price b) :
    ¬ ∀ i, Aug 10 (width i) (third b - third (width i)) 0 0 (price b - price (width i)) (price (width i)) := by
  obtain ⟨i, _, bad⟩ := deficient_child b critical class71 width smaller sides marks
  intro crosses
  exact bad (budget_of_cross (crosses i))

/-- Closure of seed widths under proper, componentwise additive, on-ray splits satisfying every
pure-rectangle volume test. Any tree of such geometric gluing witnesses satisfies these tests. -/
inductive Generated (seeds : Set ℕ) : ℕ → Prop where
  | seed {b} (member : b ∈ seeds) : Generated seeds b
  | glue {b t} (width : Fin t → ℕ) (smaller : ∀ i, width i < b)
      (sides : (∑ i, width i) = b) (marks : (∑ i, price (width i)) = price b)
      (cross : ∀ i, Budget (width i) b) (children : ∀ i, Generated seeds (width i)) : Generated seeds b

/-- A negative target in a gluing tree has a negative seed ancestor. Every proper edge along
the chosen negative ancestry strictly decreases potential toward that seed. -/
theorem negative_ancestor {seeds : Set ℕ} {b : ℕ} (tree : Generated seeds b) (neg : mu b < 0) :
    ∃ seed ∈ seeds, seed ≤ b ∧ mu seed < 0 ∧ phi seed ≤ phi b := by
  induction tree with
  | seed member => exact ⟨_, member, le_rfl, neg, le_rfl⟩
  | @glue b t width smaller sides marks cross children ih =>
    obtain ⟨i, negative⟩ := negative_child b width sides marks neg
    obtain ⟨seed, member, small, signed, cost⟩ := ih i negative
    have bound : price (width i) ≤ price b := by
      rw [← marks]
      exact Finset.single_le_sum (f := fun x => price (width x)) (fun x _ => Nat.zero_le _) (Finset.mem_univ i)
    have drop := strict_potential (smaller i) bound negative (cross i)
    exact ⟨seed, member, small.trans (smaller i).le, signed, cost.trans drop.le⟩

theorem class71_iff_seed {seeds : Set ℕ} {b : ℕ} (critical : 193 ≤ b) (class71 : b % 120 = 71) :
    Generated seeds b ↔ b ∈ seeds := by
  refine ⟨?_, Generated.seed⟩
  intro tree
  cases tree with
  | seed member => exact member
  | glue width smaller sides marks cross children =>
    obtain ⟨i, _, bad⟩ := deficient_child b critical class71 width smaller sides marks
    exact False.elim (bad (cross i))

/-- Every finite seed set misses critical targets of arbitrarily large width under these gluing rules. -/
theorem missed_beyond (seeds : Finset ℕ) (N : ℕ) :
    ∃ b, N < b ∧ 193 ≤ b ∧ b % 120 = 71 ∧ b ∉ seeds ∧ ¬ Generated (seeds : Set ℕ) b := by
  let m := seeds.sup id + N + 2
  let b := 120 * m + 71
  have far : N < b := by dsimp only [b, m]; omega
  have crit : 193 ≤ b := by dsimp only [b, m]; omega
  have residue : b % 120 = 71 := by dsimp only [b]; omega
  have absent : b ∉ seeds := by
    intro mem
    have bound : b ≤ seeds.sup id := Finset.le_sup (f := id) mem
    dsimp only [b, m] at bound
    omega
  exact ⟨b, far, crit, residue, absent, fun tree => absent ((class71_iff_seed crit residue).mp tree)⟩

end FriedlandSharpGluing

#print axioms FriedlandSharpGluing.classification
#print axioms FriedlandSharpGluing.small_widths
#print axioms FriedlandSharpGluing.negative_values
#print axioms FriedlandSharpGluing.pure_volume
#print axioms FriedlandSharpGluing.strict_potential
#print axioms FriedlandSharpGluing.deficient_child
#print axioms FriedlandSharpGluing.no_pure_split
#print axioms FriedlandSharpGluing.negative_ancestor
#print axioms FriedlandSharpGluing.class71_iff_seed
#print axioms FriedlandSharpGluing.missed_beyond
