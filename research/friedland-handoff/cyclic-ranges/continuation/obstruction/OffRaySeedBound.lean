import NegativeSeedBound
import OffRayGluing
import Batteries.Tactic.OpenPrivate

/-! Low-potential negative blocks are sharp ray blocks, even in an off-ray gluing tree. -/

namespace FriedlandSharpGluing

open FriedlandTwoFifths (price third)
open private threshold negative_source from OffRayGluing
open private weight_bounds from NegativeSeedBound

private theorem ray_bounds {b : ℕ} (neg : mu b < 0) : -2 ≤ mu b ∧ phi b ≤ 19 := by
  rcases negative_values b neg with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Feasibility, negative mass and potential at most 19 force both coordinates of the sharp ray. -/
theorem feasible_low_potential_is_sharp (b n r : ℕ) (feasible : Feasible b n r)
    (neg : blockMu b r < 0) (low : blockPhi n r ≤ 19) : n = third b ∧ r = price b := by
  let t := -blockMu b r
  have paid : (10 : ℤ) * b * n ≤ (r : ℤ) * ((b : ℤ) + n + 8) := by exact_mod_cast feasible
  have exactCost : (25 * (b : ℤ) + t) * blockPhi n r - t * (215 * (b : ℤ) + 1920 - t) =
      600 * ((r : ℤ) * ((b : ℤ) + n + 8) - 10 * (b : ℤ) * n) := by
    dsimp only [t, blockMu, blockPhi]
    ring
  have cost : t * (215 * (b : ℤ) + 1920 - t) ≤ (25 * (b : ℤ) + t) * blockPhi n r := by
    linarith only [exactCost, paid]
  have tp : 1 ≤ t := by dsimp only [t]; omega
  have cap : t ≤ 215 * (b : ℤ) := by dsimp only [t, blockMu]; have := Int.natCast_nonneg r; omega
  have small : t ≤ 2 := by
    by_contra! high
    have strict := threshold (k := 3) (v := 19) (by omega) (by decide) high cap cost (by decide) (by decide)
    omega
  have bottom := feasible_minimum b n r feasible neg
  have integral : blockPhi n r + t = 5 * (43 * ((b : ℤ) + 8) - 5 * (n : ℤ)) := by
    dsimp only [blockPhi, t, blockMu]
    ring
  have thirdSide : n = third b := by unfold third; omega
  have affordable : price b ≤ r := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < 10 + b + third b - 2)).mpr
    unfold Feasible at feasible
    rw [thirdSide] at feasible
    rw [show 10 + b + third b - 2 = b + third b + 8 by omega, Nat.mul_comm _ r]
    exact feasible
  have rayBound : -2 ≤ mu b := by
    by_cases rayNeg : mu b < 0
    · exact (ray_bounds rayNeg).1
    · omega
  unfold mu at rayBound
  unfold blockMu at neg
  exact ⟨thirdSide, by omega⟩

/-- Every negative source of a working cross into a negative sharp target is itself on the sharp ray. -/
theorem off_ray_children_are_sharp {i n r b : ℕ} (proper : i < b) (slices : n ≤ third b)
    (feasible : Feasible i n r) (child : blockMu i r < 0) (parent : mu b < 0)
    (cross : CrossVolume i n r (third b) (price b)) : n = third i ∧ r = price i := by
  obtain ⟨mass, cap⟩ := ray_bounds parent
  have floor : -215 ≤ blockMu b (price b) := by change -215 ≤ mu b; omega
  have fall := off_ray_descent proper slices child floor cross
  change blockPhi n r < phi b at fall
  exact feasible_low_potential_is_sharp i n r feasible child (by omega)

/-- Feasible source triples, proper splits along the middle axis, monotone third widths, all
necessary cross volumes, and total child rank budget at most the parent's. -/
inductive OffRayTree (seeds : ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop where
  | seed {b n r} (member : seeds b n r) (feasible : Feasible b n r) : OffRayTree seeds b n r
  | glue {b n r t} (feasible : Feasible b n r) (width slice marks : Fin t → ℕ)
      (smaller : ∀ i, width i < b) (cuts : ∀ i, slice i ≤ n)
      (sides : (∑ i, width i) = b) (budget : (∑ i, marks i) ≤ r)
      (cross : ∀ i, CrossVolume (width i) (slice i) (marks i) n r)
      (children : ∀ i, OffRayTree seeds (width i) (slice i) (marks i)) : OffRayTree seeds b n r

theorem OffRayTree.feasible {seeds : ℕ → ℕ → ℕ → Prop} {b n r : ℕ}
    (tree : OffRayTree seeds b n r) : Feasible b n r := by cases tree <;> assumption

private theorem compose_weights {A B C x y z : ℤ} (a : 0 ≤ A) (b : 0 < B) (c : 0 ≤ C)
    (left : A * y ≤ B * x) (right : B * z ≤ C * y) : A * z ≤ C * x := by
  apply le_of_mul_le_mul_left (a := B) _ b
  have first := mul_le_mul_of_nonneg_left right a
  have second := mul_le_mul_of_nonneg_left left c
  nlinarith only [first, second]

/-- Even with off-ray intermediate triples, a sharp negative target requires a sharp negative
seed ancestor with the same quantitative bound as in a wholly on-ray tree. -/
theorem off_ray_bounded_ancestor {seeds : ℕ → ℕ → ℕ → Prop} {b n r : ℕ} (tree : OffRayTree seeds b n r)
    (side : n = third b) (points : r = price b) (neg : mu b < 0) :
    ∃ s, seeds s (third s) (price s) ∧ mu s < 0 ∧ phi s ≤ phi b ∧
      growthWeight (phi s) * (b : ℤ) ≤ growthWeight (phi b) * (s : ℤ) := by
  induction tree with
  | seed member feasible =>
    rw [side, points] at member
    exact ⟨_, member, neg, le_rfl, le_rfl⟩
  | @glue b n r t feasible width slice marks smaller cuts sides budget cross children ih =>
    subst n
    subst r
    obtain ⟨i, negative⟩ := negative_source width marks sides budget neg
    obtain ⟨childSide, childRank⟩ := off_ray_children_are_sharp (smaller i) (cuts i)
      (children i).feasible negative neg (cross i)
    have childNeg : mu (width i) < 0 := by
      change blockMu (width i) (price (width i)) < 0
      rwa [← childRank]
    obtain ⟨s, member, seedNeg, below, prior⟩ := ih i childSide childRank childNeg
    have room : Budget (width i) b := by simpa only [childSide, childRank] using cross i
    have bound : price (width i) ≤ price b := by
      rw [← childRank]
      exact (Finset.single_le_sum (f := marks) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans budget
    have edge := edge_growth (smaller i) bound childNeg neg room
    have rise := strict_potential (smaller i) bound childNeg room
    refine ⟨s, member, seedNeg, below.trans rise.le, compose_weights ?_ ?_ ?_ prior edge⟩
    · have := (weight_bounds (phi s)).1; omega
    · have := (weight_bounds (phi (width i))).1; omega
    · have := (weight_bounds (phi b)).1; omega

/-- Any bound on the widths of the seed triples bounds every negative sharp target. -/
theorem off_ray_seed_bound {seeds : ℕ → ℕ → ℕ → Prop} (M : ℕ)
    (bounded : ∀ s n r, seeds s n r → s ≤ M) {b : ℕ}
    (tree : OffRayTree seeds b (third b) (price b)) (neg : mu b < 0) : 64 * b ≤ 169 * M := by
  obtain ⟨s, member, _, _, growth⟩ := off_ray_bounded_ancestor tree rfl rfl neg
  have relative : 64 * (b : ℤ) ≤ 169 * (s : ℤ) := calc
    _ ≤ growthWeight (phi s) * (b : ℤ) := mul_le_mul_of_nonneg_right (weight_bounds _).1 (Int.natCast_nonneg _)
    _ ≤ growthWeight (phi b) * (s : ℤ) := growth
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_bounds _).2 (Int.natCast_nonneg _)
  have natCap : 64 * b ≤ 169 * s := by exact_mod_cast relative
  exact natCap.trans (Nat.mul_le_mul_left 169 (bounded s _ _ member))

theorem finite_off_ray_seed_bound (seeds : Finset (ℕ × ℕ × ℕ)) {b : ℕ}
    (tree : OffRayTree (fun w n r => (w, n, r) ∈ seeds) b (third b) (price b)) (neg : mu b < 0) :
    64 * b ≤ 169 * seeds.sup Prod.fst :=
  off_ray_seed_bound (seeds.sup Prod.fst) (fun _ _ _ member => Finset.le_sup (f := Prod.fst) member) tree neg

/-- Each of the four residue classes contains arbitrarily large critical targets outside the
closure of any finite seed set under dimension-feasible off-ray gluings. -/
theorem missed_off_ray_in_class (seeds : Finset (ℕ × ℕ × ℕ)) (s N : ℕ)
    (listed : s = 23 ∨ s = 70 ∨ s = 71 ∨ s = 95) :
    ∃ b, N < b ∧ 193 ≤ b ∧ b % 120 = s ∧
      ¬ OffRayTree (fun w n r => (w, n, r) ∈ seeds) b (third b) (price b) := by
  let M := seeds.sup Prod.fst
  let b := 120 * (169 * M + N + 2) + s
  have small : s < 120 := by rcases listed with h | h | h | h <;> omega
  have far : N < b := by dsimp only [b]; omega
  have crit : 193 ≤ b := by dsimp only [b]; omega
  have phase : b % 120 = s := by dsimp only [b]; omega
  have neg := (classification b crit).1.mpr (by simpa only [phase] using listed)
  refine ⟨b, far, crit, phase, ?_⟩
  intro tree
  have bound : 64 * b ≤ 169 * M := finite_off_ray_seed_bound seeds tree neg
  dsimp only [b] at bound
  omega

end FriedlandSharpGluing

#print axioms FriedlandSharpGluing.feasible_low_potential_is_sharp
#print axioms FriedlandSharpGluing.off_ray_children_are_sharp
#print axioms FriedlandSharpGluing.off_ray_bounded_ancestor
#print axioms FriedlandSharpGluing.finite_off_ray_seed_bound
#print axioms FriedlandSharpGluing.missed_off_ray_in_class
