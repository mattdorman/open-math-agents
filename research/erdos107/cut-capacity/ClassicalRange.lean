import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1
import Mathlib

/-!
Low-budget special case of the mixed Erdős–Tuza–Valtr inequality.

The proof of `transitive_cup_cap` is reproduced from `HMPT.transitive_cup_cap`
in this project's `proofs/Erdos107.variants.hmpt_bound.lean` at checkout
354333cd4b235e981d4b2ee57fa89fef4854c6c8. Its precise binomial coefficient
controls the truncated weight up to and including a + c = h + 2.
-/

open Finset
open scoped Classical

namespace Erdos107LowBudget

/-- Generalized Erdős–Szekeres cup-cap theorem for transitive 2-colorings of ordered triples. -/
theorem transitive_cup_cap {α : Type*} [LinearOrder α] (C : α → α → α → Prop)
    (hT1 : ∀ ⦃a b c d : α⦄, a < b → b < c → c < d →
      C a b c → C b c d → C a b d ∧ C a c d)
    (hT2 : ∀ ⦃a b c d : α⦄, a < b → b < c → c < d →
      ¬ C a b c → ¬ C b c d → ¬ C a b d ∧ ¬ C a c d) :
    ∀ (s : ℕ) (a b : ℕ), a + b = s → 2 ≤ a → 2 ≤ b →
      ∀ S : Finset α, Nat.choose (a + b - 4) (a - 2) < S.card →
        (∃ A ⊆ S, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → C x y z) ∨
        (∃ B ⊆ S, B.card = b ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x < y → y < z → ¬ C x y z) := by
  intro s
  induction s with
  | zero => intro a b h ha _; omega
  | succ s ih =>
    intro a b hab ha hb S hS
    by_cases ha2 : a = 2
    · subst ha2
      have h1 : 1 < S.card := by
        simpa [show 2 + b - 4 = b - 2 by omega] using hS
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
      left
      refine ⟨A, hAS, hAcard, fun x hx y hy z hz hxy hyz => ?_⟩
      exfalso
      have hsub : ({x, y, z} : Finset α) ⊆ A := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 : ({x, y, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
        simp [hxy.ne, (hxy.trans hyz).ne]
      have := Finset.card_le_card hsub; omega
    · by_cases hb2 : b = 2
      · subst hb2
        have h1 : 1 < S.card := by
          have : Nat.choose (a + 2 - 4) (a - 2) = 1 := by
            rw [show a + 2 - 4 = a - 2 by omega, Nat.choose_self]
          omega
        obtain ⟨B, hBS, hBcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
        right
        refine ⟨B, hBS, hBcard, fun x hx y hy z hz hxy hyz => ?_⟩
        exfalso
        have hsub : ({x, y, z} : Finset α) ⊆ B := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have h3 : ({x, y, z} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
          simp [hxy.ne, (hxy.trans hyz).ne]
        have := Finset.card_le_card hsub; omega
      · -- Both a ≥ 3 and b ≥ 3
        have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        let E := S.filter fun m =>
          ∃ A ⊆ S, A.card = a - 1 ∧ m ∈ A ∧ (∀ x ∈ A, x ≤ m) ∧
            ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → C x y z
        by_cases hE : Nat.choose (a + (b - 1) - 4) (a - 2) < E.card
        · rcases ih a (b - 1) (by omega) ha (by omega) E hE with ⟨A, hAE, hAc, hAC⟩ | ⟨B, hBE, hBc, hBC⟩
          · exact Or.inl ⟨A, hAE.trans (Finset.filter_subset _ _), hAc, hAC⟩
          · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
            let y₁ := B.min' hBne
            have hy₁B : y₁ ∈ B := Finset.min'_mem B hBne
            have hy₁E : y₁ ∈ E := hBE hy₁B
            obtain ⟨_, A, hAS, hAc, hy₁A, hy₁max, hAC⟩ := Finset.mem_filter.mp hy₁E
            -- A has size a - 1 ≥ 2, so A.erase y₁ is nonempty; let u = max of A.erase y₁
            have hA'ne : (A.erase y₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁A]; omega
            let u := (A.erase y₁).max' hA'ne
            have huA' : u ∈ A.erase y₁ := Finset.max'_mem _ hA'ne
            have huA : u ∈ A := Finset.mem_of_mem_erase huA'
            have hu_lt : u < y₁ := lt_of_le_of_ne (hy₁max u huA) (Finset.ne_of_mem_erase huA')
            -- B has size b - 1 ≥ 2, so B.erase y₁ is nonempty; let y₂ = min of B.erase y₁
            have hB'ne : (B.erase y₁).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁B]; omega
            let y₂ := (B.erase y₁).min' hB'ne
            have hy₂B' : y₂ ∈ B.erase y₁ := Finset.min'_mem _ hB'ne
            have hy₂B : y₂ ∈ B := Finset.mem_of_mem_erase hy₂B'
            have hy₁_lt_y₂ : y₁ < y₂ :=
              lt_of_le_of_ne (Finset.min'_le B y₂ hy₂B) (Ne.symm (Finset.ne_of_mem_erase hy₂B'))
            by_cases hC : C u y₁ y₂
            · -- Extend A by y₂ to size a!
              left
              have hy₂_notA : y₂ ∉ A := fun hm => (lt_irrefl y₁) (lt_of_lt_of_le hy₁_lt_y₂ (hy₁max y₂ hm))
              refine ⟨insert y₂ A, Finset.insert_subset (Finset.filter_subset _ _ (hBE hy₂B)) hAS,
                by rw [Finset.card_insert_of_notMem hy₂_notA, hAc]; omega, ?_⟩
              intro x hx y hy z hz hxy hyz
              rcases Finset.mem_insert.mp hz with rfl | hzA
              · rcases Finset.mem_insert.mp hy with rfl | hyA
                · exact (lt_irrefl y₂ hyz).elim
                · rcases Finset.mem_insert.mp hx with rfl | hxA
                  · exact (lt_irrefl y₂ (hxy.trans hyz)).elim
                  · -- x < y ≤ y₁ < y₂, with x, y ∈ A
                    by_cases hy_eq : y = y₁
                    · subst hy_eq
                      by_cases hx_eq : x = u
                      · rwa [hx_eq]
                      · have hxu : x < u := lt_of_le_of_ne
                          (Finset.le_max' _ x (Finset.mem_erase.mpr ⟨hxy.ne, hxA⟩)) hx_eq
                        exact (hT1 hxu hu_lt hy₁_lt_y₂ (hAC x hxA u huA y₁ hy₁A hxu hu_lt) hC).2
                    · have hy_lt : y < y₁ := lt_of_le_of_ne (hy₁max y hyA) hy_eq
                      have hyu : y ≤ u := Finset.le_max' _ y (Finset.mem_erase.mpr ⟨hy_eq, hyA⟩)
                      have hCy : C y y₁ y₂ := by
                        rcases lt_or_eq_of_le hyu with hlt | rfl
                        · exact (hT1 hlt hu_lt hy₁_lt_y₂ (hAC y hyA u huA y₁ hy₁A hlt hu_lt) hC).2
                        · exact hC
                      exact (hT1 hxy hy_lt hy₁_lt_y₂ (hAC x hxA y hyA y₁ hy₁A hxy hy_lt) hCy).1
              · rcases Finset.mem_insert.mp hy with rfl | hyA
                · exact (not_lt_of_ge (hy₁max z hzA) (hy₁_lt_y₂.trans hyz)).elim
                · rcases Finset.mem_insert.mp hx with rfl | hxA
                  · exact (not_lt_of_ge (hy₁max z hzA) (hy₁_lt_y₂.trans (hxy.trans hyz))).elim
                  · exact hAC x hxA y hyA z hzA hxy hyz
            · -- Extend B by u to size b!
              right
              have hu_notB : u ∉ B := fun hm => (lt_irrefl u) (lt_of_lt_of_le hu_lt (Finset.min'_le B u hm))
              refine ⟨insert u B, Finset.insert_subset (hAS huA) (hBE.trans (Finset.filter_subset _ _)),
                by rw [Finset.card_insert_of_notMem hu_notB, hBc]; omega, ?_⟩
              intro x hx y hy z hz hxy hyz
              rcases Finset.mem_insert.mp hx with rfl | hxB
              · rcases Finset.mem_insert.mp hy with rfl | hyB
                · exact (lt_irrefl u hxy).elim
                · rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact (lt_irrefl u (hxy.trans hyz)).elim
                  · by_cases hy_eq : y = y₁
                    · subst hy_eq
                      by_cases hz_eq : z = y₂
                      · rwa [hz_eq]
                      · have hy₂z : y₂ < z := lt_of_le_of_ne
                          (Finset.min'_le _ z (Finset.mem_erase.mpr ⟨hyz.ne.symm, hzB⟩)) (Ne.symm hz_eq)
                        exact (hT2 hu_lt hy₁_lt_y₂ hy₂z hC (hBC y₁ hy₁B y₂ hy₂B z hzB hy₁_lt_y₂ hy₂z)).1
                    · have hy₁_lt_y : y₁ < y :=
                        lt_of_le_of_ne (Finset.min'_le B y hyB) (Ne.symm hy_eq)
                      have hy₂_le_y : y₂ ≤ y :=
                        Finset.min'_le _ y (Finset.mem_erase.mpr ⟨hy_eq, hyB⟩)
                      have hCy : ¬ C u y₁ y := by
                        rcases lt_or_eq_of_le hy₂_le_y with hlt | rfl
                        · exact (hT2 hu_lt hy₁_lt_y₂ hlt hC (hBC y₁ hy₁B y₂ hy₂B y hyB hy₁_lt_y₂ hlt)).1
                        · exact hC
                      exact (hT2 hu_lt hy₁_lt_y hyz hCy (hBC y₁ hy₁B y hyB z hzB hy₁_lt_y hyz)).2
              · rcases Finset.mem_insert.mp hy with rfl | hyB
                · exact (not_lt_of_ge (Finset.min'_le B x hxB) (hxy.trans hu_lt)).elim
                · rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact (not_lt_of_ge (Finset.min'_le B x hxB) ((hxy.trans hyz).trans hu_lt)).elim
                  · exact hBC x hxB y hyB z hzB hxy hyz
        · -- Complement S \ E is large enough for (a - 1, b)
          push Not at hE
          have hpascal : Nat.choose (a + b - 4) (a - 2) =
              Nat.choose (a + (b - 1) - 4) (a - 2) + Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) := by
            have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
            have h2 : a - 2 = (a - 3) + 1 := by omega
            have h3 : a + (b - 1) - 4 = a + b - 5 := by omega
            have h4 : (a - 1) + b - 4 = a + b - 5 := by omega
            have h5 : (a - 1) - 2 = a - 3 := by omega
            rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]
          have hSE_card : Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) < (S \ E).card := by
            have hsub : E ⊆ S := Finset.filter_subset _ _
            have hdiff := Finset.card_sdiff_add_card_eq_card hsub
            omega
          rcases ih (a - 1) b (by omega) (by omega) hb (S \ E) hSE_card with
            ⟨A, hASE, hAc, hAC⟩ | ⟨B, hBSE, hBc, hBC⟩
          · -- Contradiction: max of A belongs to E!
            have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
            let m := A.max' hAne
            have hmA : m ∈ A := Finset.max'_mem A hAne
            have hmSE : m ∈ S \ E := hASE hmA
            have hmE : m ∈ E := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmSE).1,
              A, hASE.trans Finset.sdiff_subset, hAc, hmA, fun x hx => Finset.le_max' A x hx, hAC⟩
            exact ((Finset.mem_sdiff.mp hmSE).2 hmE).elim
          · exact Or.inr ⟨B, hBSE.trans Finset.sdiff_subset, hBc, hBC⟩

/-- The truncated binomial sum is still the full cups-caps bound on its first two-entry interval. -/
theorem weight_eq_choose {h a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hah : a ≤ h)
    (hch : c ≤ h) (hs : a + c ≤ h + 2) :
    let d := min (h - 1) (a + c - 2)
    (∑ i ∈ Ico (d + 1 - a) c, d.choose i) = (a + c - 2).choose (c - 1) := by
  dsimp only
  by_cases hsmall : a + c ≤ h + 1
  · rw [min_eq_right (by omega : a + c - 2 ≤ h - 1)]
    rw [show a + c - 2 + 1 - a = c - 1 by omega]
    have one := Nat.Ico_succ_singleton (c - 1)
    rw [show c - 1 + 1 = c by omega] at one
    rw [one, sum_singleton]
  · have cs : 2 ≤ c := by omega
    rw [min_eq_left (by omega : h - 1 ≤ a + c - 2)]
    rw [show h - 1 + 1 - a = c - 2 by omega]
    have step := sum_Ico_succ_top (a := c - 2) (b := c - 1) (by omega) (Nat.choose (h - 1))
    rw [show c - 1 + 1 = c by omega] at step
    have one := Nat.Ico_succ_singleton (c - 2)
    rw [show c - 2 + 1 = c - 1 by omega] at one
    rw [step, one, sum_singleton]
    have pascal := Nat.choose_succ_succ' (h - 1) (c - 2)
    rw [show h - 1 + 1 = a + c - 2 by omega, show c - 2 + 1 = c - 1 by omega] at pascal
    exact pascal.symm

def determinant {α : Type*} (x y : α → ℤ) (a b c : α) : ℤ :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

/-- Consecutive triples of the same sign force the same sign on the crossing triples. -/
private theorem determinant_transitivity {α : Type*} (x y : α → ℤ) {a b c d : α}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d) :
    (0 < determinant x y a b c → 0 < determinant x y b c d →
      0 < determinant x y a b d ∧ 0 < determinant x y a c d) ∧
    (¬ 0 < determinant x y a b c → ¬ 0 < determinant x y b c d →
      ¬ 0 < determinant x y a b d ∧ ¬ 0 < determinant x y a c d) := by
  have id₁ : (x c - x b) * determinant x y a b d =
      (x d - x b) * determinant x y a b c + (x b - x a) * determinant x y b c d := by
    unfold determinant
    ring
  have id₂ : (x c - x b) * determinant x y a c d =
      (x d - x c) * determinant x y a b c + (x c - x a) * determinant x y b c d := by
    unfold determinant
    ring
  have hba := sub_pos.mpr hab
  have hcb := sub_pos.mpr hbc
  have hdc := sub_pos.mpr hcd
  have hdb := sub_pos.mpr (hbc.trans hcd)
  have hca := sub_pos.mpr (hab.trans hbc)
  constructor
  · intro hp hq
    constructor
    · apply (mul_pos_iff_of_pos_left hcb).mp
      rw [id₁]
      exact add_pos (mul_pos hdb hp) (mul_pos hba hq)
    · apply (mul_pos_iff_of_pos_left hcb).mp
      rw [id₂]
      exact add_pos (mul_pos hdc hp) (mul_pos hca hq)
  · intro hp hq
    have nonpos₁ : (x c - x b) * determinant x y a b d ≤ 0 := by
      rw [id₁]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdb.le (le_of_not_gt hp))
        (mul_nonpos_of_nonneg_of_nonpos hba.le (le_of_not_gt hq))
    have nonpos₂ : (x c - x b) * determinant x y a c d ≤ 0 := by
      rw [id₂]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdc.le (le_of_not_gt hp))
        (mul_nonpos_of_nonneg_of_nonpos hca.le (le_of_not_gt hq))
    exact ⟨fun h => (not_lt_of_ge nonpos₁) (mul_pos hcb h),
      fun h => (not_lt_of_ge nonpos₂) (mul_pos hcb h)⟩

/-- Low-budget instances of the remaining geometric bound, in its integer-coordinate model. -/
theorem low_budget {h m : ℕ} (col : Fin m → Fin m → Fin m → Bool)
    (coords : ∃ x y : Fin m → ℤ, StrictMono x ∧ ∀ i j k, i < j → j < k →
      let d := (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
      d ≠ 0 ∧ col i j k = decide (0 < d))
    (S : Finset (Fin m)) (cap : Bool → ℕ) (valid : ∀ z, 0 < cap z ∧ cap z ≤ h)
    (small : cap false + cap true ≤ h + 2)
    (bounded : ∀ z, ∀ T ⊆ S,
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → col a b c = z) → T.card ≤ cap z) :
    let d := min (h - 1) (cap false + cap true - 2)
    S.card ≤ ∑ i ∈ Ico (d + 1 - cap false) (cap true), d.choose i := by
  obtain ⟨x, y, hx, agrees⟩ := coords
  obtain ⟨ha, hah⟩ := valid false
  obtain ⟨hc, hch⟩ := valid true
  change S.card ≤ _
  rw [weight_eq_choose ha hc hah hch small]
  by_contra! large
  let C (a b c : Fin m) := 0 < determinant x y a b c
  have enough : ((cap true + 1) + (cap false + 1) - 4).choose (cap true + 1 - 2) < S.card := by
    rwa [show (cap true + 1) + (cap false + 1) - 4 = cap false + cap true - 2 by omega,
      show cap true + 1 - 2 = cap true - 1 by omega]
  have alternatives := transitive_cup_cap C
    (fun {_ _ _ _} hab hbc hcd => (determinant_transitivity x y (hx hab) (hx hbc) (hx hcd)).1)
    (fun {_ _ _ _} hab hbc hcd => (determinant_transitivity x y (hx hab) (hx hbc) (hx hcd)).2)
    _ (cap true + 1) (cap false + 1) rfl (by omega) (by omega) S enough
  rcases alternatives with ⟨T, hTS, hcard, hT⟩ | ⟨T, hTS, hcard, hT⟩
  · have bound := bounded true T hTS (fun i hi j hj k hk hij hjk => by
      rw [(agrees i j k hij hjk).2]
      exact decide_eq_true (hT i hi j hj k hk hij hjk))
    omega
  · have bound := bounded false T hTS (fun i hi j hj k hk hij hjk => by
      rw [(agrees i j k hij hjk).2]
      exact decide_eq_false (hT i hi j hj k hk hij hjk))
    omega

end Erdos107LowBudget

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1.H3 := by
  intro h m _ col coords
  dsimp only
  intro S cap valid small bounded
  exact Erdos107LowBudget.low_budget col coords S cap valid small bounded
