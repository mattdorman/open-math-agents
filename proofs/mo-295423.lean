import OMAStatements.S_mo_295423

open scoped BigOperators
open OMA.S_mo_295423

namespace OMA.S_mo_295423_Proof

private lemma length_list_product {α β : Type} (l₁ : List α) (l₂ : List β) :
    (l₁.product l₂).length = l₁.length * l₂.length := by
  change (l₁ ×ˢ l₂).length = l₁.length * l₂.length
  exact List.length_product l₁ l₂

private lemma cells_length (n : ℕ) : (cells n).length = (n + 1) ^ 4 := by
  unfold cells
  dsimp only
  rw [length_list_product, length_list_product, List.length_finRange]
  ring

private lemma mem_cells {n : ℕ} (x : Cell n) : x ∈ cells n := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  unfold cells
  simp [List.mem_finRange]

private lemma card_cell (n : ℕ) : Fintype.card (Cell n) = (n + 1) ^ 4 := by
  simp only [Cell, Line, Fintype.card_prod, Fintype.card_fin]
  ring

private def baseGrid (n : ℕ) : Grid n :=
  fun x => (x.1.2 + x.2.1, x.1.1 + x.2.2)

private lemma valid_baseGrid (n : ℕ) : Valid (baseGrid n) := by
  intro x y hpeer hval
  rcases x with ⟨⟨rb1, ro1⟩, ⟨cb1, co1⟩⟩
  rcases y with ⟨⟨rb2, ro2⟩, ⟨cb2, co2⟩⟩
  simp only [baseGrid, Prod.mk.injEq] at hval
  rcases hval with ⟨h1, h2⟩
  simp only [peer, decide_eq_true_eq, Prod.mk.injEq] at hpeer
  rcases hpeer with ⟨hrb, hro⟩ | ⟨hcb, hco⟩ | ⟨hrb, hcb⟩
  · subst hrb; subst hro
    have hcb : cb1 = cb2 := add_left_cancel h1
    have hco : co1 = co2 := add_left_cancel h2
    subst hcb; subst hco; rfl
  · subst hcb; subst hco
    have hro : ro1 = ro2 := add_right_cancel h1
    have hrb : rb1 = rb2 := add_right_cancel h2
    subst hro; subst hrb; rfl
  · subst hrb; subst hcb
    have hro : ro1 = ro2 := add_right_cancel h1
    have hco : co1 = co2 := add_left_cancel h2
    subst hro; subst hco; rfl

private lemma solvable_remove_univ {n : ℕ} (P : Puzzle n) :
    Solvable (remove P Finset.univ) := by
  refine ⟨baseGrid n, valid_baseGrid n, ?_⟩
  intro x a hx
  simp [remove] at hx

private lemma remove_empty {n : ℕ} (P : Puzzle n) : remove P ∅ = P := by
  funext x
  simp [remove]

private lemma solvable_remove_mono {n : ℕ} (P : Puzzle n) {A B : Finset (Cell n)}
    (hAB : A ⊆ B) (hA : Solvable (remove P A)) : Solvable (remove P B) := by
  rcases hA with ⟨g, hg, hcompat⟩
  refine ⟨g, hg, ?_⟩
  intro x a hx
  simp only [remove] at hx
  split_ifs at hx with hxB
  have hxA : x ∉ A := fun h => hxB (hAB h)
  exact hcompat x a (by simp [remove, hxA, hx])

private lemma certify_eq_true_iff {n : ℕ} (P : Puzzle n) (k : ℕ)
    (D : Finset (Cell n)) (g : Grid n) :
    certify P k D g = true ↔ Valid g ∧ wrong P g ⊆ D ∧ (wrong P g).card ≤ k := by
  unfold certify
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hvalid, hsub, hcard⟩
    refine ⟨?_, hsub, hcard⟩
    intro x y hpeer hxy
    have hmem : (x, y) ∈ (cells n).product (cells n) :=
      List.mem_product.mpr ⟨mem_cells x, mem_cells y⟩
    exact hvalid (x, y) hmem hpeer hxy
  · rintro ⟨hvalid, hsub, hcard⟩
    refine ⟨?_, hsub, hcard⟩
    intro xy _
    exact hvalid xy.1 xy.2

private lemma certify_exists_iff {n : ℕ} (P : Puzzle n) (k : ℕ) (D : Finset (Cell n)) :
    (∃ g, certify P k D g = true) ↔
      ∃ E ⊆ D, E.card ≤ k ∧ Solvable (remove P E) := by
  constructor
  · rintro ⟨g, hg⟩
    rw [certify_eq_true_iff] at hg
    rcases hg with ⟨hvalid, hsub, hcard⟩
    refine ⟨wrong P g, hsub, hcard, g, hvalid, ?_⟩
    intro x a hx
    simp only [remove] at hx
    split_ifs at hx with hxw
    simp only [wrong, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hxw
    have hsome : (P x).isSome = true := by simp [hx]
    have hEq : P x = some (g x) := hxw hsome
    rw [hx] at hEq
    exact (Option.some.inj hEq).symm
  · rintro ⟨E, hED, hEcard, g, hvalid, hcompat⟩
    have hsub : wrong P g ⊆ E := by
      intro x hx
      simp only [wrong, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hsome, hne⟩
      by_contra hxE
      rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
      have hga : g x = a := hcompat x a (by simp [remove, hxE, ha])
      exact hne (by rw [ha, hga])
    refine ⟨g, (certify_eq_true_iff P k D g).mpr ⟨hvalid, hsub.trans hED, ?_⟩⟩
    exact le_trans (Finset.card_le_card hsub) hEcard

private lemma solvable_iff_certify_zero {n : ℕ} (P : Puzzle n) :
    Solvable P ↔ ∃ g, certify P 0 Finset.univ g = true := by
  rw [certify_exists_iff]
  constructor
  · intro hP
    exact ⟨∅, Finset.empty_subset _, by simp, by simpa [remove_empty] using hP⟩
  · rintro ⟨E, _, hcard, hS⟩
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hE
    simpa [remove_empty] using hS

private lemma prune_spec {α : Type} [DecidableEq α] (ask : Finset α → Bool)
    (hmono : ∀ A B, A ⊆ B → ask A = true → ask B = true) :
    ∀ (L : List α) (D : Finset α), ask D = true →
      ask (prune ask L D) = true ∧
      prune ask L D ⊆ D ∧
      ∀ x ∈ L, x ∈ prune ask L D → ask ((prune ask L D).erase x) = false
  | [], D, hD => ⟨hD, Finset.Subset.refl _, fun _ hx => by cases hx⟩
  | x :: xs, D, hD => by
      dsimp only [prune]
      by_cases hdel : ask (D.erase x) = true
      · rw [if_pos hdel]
        rcases prune_spec ask hmono xs (D.erase x) hdel with ⟨hask, hsub, hmin⟩
        refine ⟨hask, hsub.trans (Finset.erase_subset x D), ?_⟩
        intro y hy hyM
        rcases List.mem_cons.mp hy with rfl | hyxs
        · exact absurd (hsub hyM) (Finset.notMem_erase y D)
        · exact hmin y hyxs hyM
      · rw [if_neg hdel]
        rcases prune_spec ask hmono xs D hD with ⟨hask, hsub, hmin⟩
        refine ⟨hask, hsub, ?_⟩
        intro y hy hyM
        rcases List.mem_cons.mp hy with rfl | hyxs
        · cases hcur : ask ((prune ask xs D).erase y)
          · rfl
          · have htrue : ask (D.erase y) = true :=
              hmono _ _ (Finset.erase_subset_erase y hsub) hcur
            exact absurd htrue hdel
        · exact hmin y hyxs hyM

private lemma minimum_spec {n : ℕ} (P : Puzzle n)
    (ask : ℕ → Finset (Cell n) → Bool)
    (hask : ∀ k D, ask k D = true ↔ ∃ g, certify P k D g = true) :
    let M := minimum ask
    Solvable (remove P M) ∧ ∀ T, Solvable (remove P T) → M.card ≤ T.card := by
  dsimp only [minimum]
  set C := (cells n).length
  set k := leastBudget (fun t => ask t Finset.univ) C
  set M := prune (ask k) (cells n) Finset.univ
  have hC_card : Fintype.card (Cell n) = C := by
    rw [card_cell]
    exact (cells_length n).symm
  have hask_iff : ∀ t D, ask t D = true ↔ ∃ E ⊆ D, E.card ≤ t ∧ Solvable (remove P E) := by
    intro t D
    rw [hask t D, certify_exists_iff]
  have haskC : ask C Finset.univ = true := by
    rw [hask_iff]
    refine ⟨Finset.univ, Finset.Subset.refl _, ?_, solvable_remove_univ P⟩
    rw [Finset.card_univ, hC_card]
  have hk_mem : k ∈ budgets (fun t => ask t Finset.univ) C := Finset.min'_mem _ _
  have hask_k : ask k Finset.univ = true := by
    unfold budgets at hk_mem
    rcases Finset.mem_insert.mp hk_mem with hkC | hk_filt
    · rw [hkC]
      exact haskC
    · exact (Finset.mem_filter.mp hk_filt).2
  have hmono : ∀ A B, A ⊆ B → ask k A = true → ask k B = true := by
    intro A B hAB hA
    rw [hask_iff] at hA ⊢
    rcases hA with ⟨E, hEA, hEcard, hS⟩
    exact ⟨E, hEA.trans hAB, hEcard, hS⟩
  rcases prune_spec (ask k) hmono (cells n) Finset.univ hask_k with ⟨hM_ask, _, hM_min⟩
  have hM_exists := (hask_iff k M).mp hM_ask
  rcases hM_exists with ⟨E, hEM, hEcard, hES⟩
  have hME : M ⊆ E := by
    intro x hxM
    by_contra hxE
    have hEsub : E ⊆ M.erase x := by
      intro y hyE
      exact Finset.mem_erase.mpr ⟨fun h => hxE (h ▸ hyE), hEM hyE⟩
    have htrue : ask k (M.erase x) = true := (hask_iff k (M.erase x)).mpr ⟨E, hEsub, hEcard, hES⟩
    have hfalse : ask k (M.erase x) = false := hM_min x (mem_cells x) hxM
    rw [htrue] at hfalse
    cases hfalse
  have hEq : E = M := Finset.Subset.antisymm hEM hME
  subst hEq
  refine ⟨hES, ?_⟩
  intro T hT
  have hT_le : T.card ≤ C := by
    rw [← hC_card]
    exact Finset.card_le_univ T
  have hT_ask : ask T.card Finset.univ = true :=
    (hask_iff T.card Finset.univ).mpr ⟨T, Finset.subset_univ T, le_refl _, hT⟩
  have hT_mem : T.card ∈ budgets (fun t => ask t Finset.univ) C := by
    unfold budgets
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hT_le), hT_ask⟩
  exact le_trans hEcard (Finset.min'_le _ _ hT_mem)

private lemma minimal_spec {n : ℕ} (P : Puzzle n)
    (ask : Finset (Cell n) → Bool)
    (hask : ∀ D, ask D = true ↔ Solvable (remove P D)) :
    let M := prune ask (cells n) Finset.univ
    Solvable (remove P M) ∧ (∀ x ∈ M, ¬ Solvable (remove P (M.erase x))) ∧
    (M = ∅ ↔ Solvable P) := by
  dsimp only
  set M := prune ask (cells n) Finset.univ
  have hmono : ∀ A B, A ⊆ B → ask A = true → ask B = true := by
    intro A B hAB hA
    rw [hask] at hA ⊢
    exact solvable_remove_mono P hAB hA
  have huniv : ask Finset.univ = true := (hask Finset.univ).mpr (solvable_remove_univ P)
  rcases prune_spec ask hmono (cells n) Finset.univ huniv with ⟨hM_ask, _, hM_min⟩
  have hMS : Solvable (remove P M) := (hask M).mp hM_ask
  have hM_irred : ∀ x ∈ M, ¬ Solvable (remove P (M.erase x)) := by
    intro x hxM hS
    have htrue : ask (M.erase x) = true := (hask _).mpr hS
    have hfalse : ask (M.erase x) = false := hM_min x (mem_cells x) hxM
    rw [htrue] at hfalse
    cases hfalse
  refine ⟨hMS, hM_irred, ?_⟩
  constructor
  · intro hMe
    rw [hMe, remove_empty] at hMS
    exact hMS
  · intro hP
    by_contra hMne
    rcases Finset.nonempty_iff_ne_empty.mpr hMne with ⟨x, hxM⟩
    have hS0 : Solvable (remove P ∅) := by simpa [remove_empty] using hP
    exact hM_irred x hxM (solvable_remove_mono P (Finset.empty_subset _) hS0)

private lemma duplicate_spec {n : ℕ} (P : Puzzle n) (x y : Cell n)
    (hxy : x ≠ y) (hrow : x.1 = y.1) (hPx : P x = none) (hPy : P y = none) :
    (∀ a, ¬ Solvable (duplicate P x y a)) ∧
    (Solvable P ↔ ∃ a g, certify (duplicate P x y a) 1 Finset.univ g = true) := by
  have hpeer : peer x y = true := by
    simp [peer, hrow]
  refine ⟨?_, ?_⟩
  · intro a hS
    rcases hS with ⟨g, hg, hcompat⟩
    have hgx : g x = a := hcompat x a (by simp [duplicate])
    have hgy : g y = a := hcompat y a (by simp [duplicate])
    exact hxy (hg x y hpeer (hgx.trans hgy.symm))
  · constructor
    · rintro ⟨g, hg, hcompat⟩
      refine ⟨g x, g, (certify_eq_true_iff _ _ _ _).mpr ⟨hg, Finset.subset_univ _, ?_⟩⟩
      have hsub : wrong (duplicate P x y (g x)) g ⊆ {y} := by
        intro z hz
        simp only [wrong, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨hsome, hne⟩
        by_contra hzy
        simp only [Finset.mem_singleton] at hzy
        by_cases hzx : z = x
        · subst hzx
          exact hne (by simp [duplicate])
        · have hdup : duplicate P x y (g x) z = P z := by simp [duplicate, hzx, hzy]
          rw [hdup] at hsome hne
          rcases Option.isSome_iff_exists.mp hsome with ⟨b, hb⟩
          have hgz : g z = b := hcompat z b hb
          exact hne (by rw [hb, hgz])
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · rintro ⟨a, g, hcert⟩
      rcases (certify_eq_true_iff _ _ _ _).mp hcert with ⟨hg, _, hcard⟩
      set W := wrong (duplicate P x y a) g
      have hxyW : x ∈ W ∨ y ∈ W := by
        by_contra hneither
        push Not at hneither
        rcases hneither with ⟨hxW, hyW⟩
        have hgx : g x = a := by
          simp only [W, wrong, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hxW
          have hdx : duplicate P x y a x = some a := by simp [duplicate]
          have hEq := hxW (by simp [hdx])
          rw [hdx] at hEq
          exact (Option.some.inj hEq).symm
        have hgy : g y = a := by
          simp only [W, wrong, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hyW
          have hdy : duplicate P x y a y = some a := by simp [duplicate]
          have hEq := hyW (by simp [hdy])
          rw [hdy] at hEq
          exact (Option.some.inj hEq).symm
        exact hxy (hg x y hpeer (hgx.trans hgy.symm))
      refine ⟨g, hg, ?_⟩
      intro z b hPz
      have hzx : z ≠ x := fun h => by rw [h, hPx] at hPz; cases hPz
      have hzy : z ≠ y := fun h => by rw [h, hPy] at hPz; cases hPz
      have hzW : z ∉ W := by
        intro hz
        rcases hxyW with hxW | hyW
        · have hpair : ({x, z} : Finset (Cell n)) ⊆ W := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          have h2 : 2 ≤ W.card := by
            have hc := Finset.card_le_card hpair
            rw [Finset.card_pair (Ne.symm hzx)] at hc
            exact hc
          omega
        · have hpair : ({y, z} : Finset (Cell n)) ⊆ W := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          have h2 : 2 ≤ W.card := by
            have hc := Finset.card_le_card hpair
            rw [Finset.card_pair (Ne.symm hzy)] at hc
            exact hc
          omega
      simp only [W, wrong, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hzW
      have hdup : duplicate P x y a z = some b := by simp [duplicate, hzx, hzy, hPz]
      have hEq := hzW (by simp [hdup])
      rw [hdup] at hEq
      exact (Option.some.inj hEq).symm

private lemma forcedRows_spec {n : ℕ} (P : Puzzle n)
    (hrow : ∀ (r i j : Line n), P (r, i) = none → P (r, j) = none → i = j) :
    Solvable P ↔ Valid (forcedRows P) := by
  constructor
  · rintro ⟨g, hg, hcompat⟩
    have hfg : forcedRows P = g := by
      funext x
      rcases x with ⟨r, i⟩
      cases hPi : P (r, i) with
      | some a =>
        simp only [forcedRows, hPi, Option.getD_some]
        exact (hcompat (r, i) a hPi).symm
      | none =>
        have hinj : Function.Injective (fun j : Line n => g (r, j)) := by
          intro j1 j2 hEq
          have hpeer : peer (r, j1) (r, j2) = true := by simp [peer]
          have hcell : (r, j1) = (r, j2) := hg (r, j1) (r, j2) hpeer hEq
          exact congrArg Prod.snd hcell
        have hbij : Function.Bijective (fun j : Line n => g (r, j)) :=
          Finite.injective_iff_bijective.mp hinj
        have hsum_all : (∑ j : Line n, g (r, j)) = ∑ a : Line n, a :=
          Fintype.sum_bijective (fun j : Line n => g (r, j)) hbij _ _ (fun _ => rfl)
        have hsum_P : (∑ j : Line n, (P (r, j)).getD 0) =
            ∑ j ∈ Finset.univ.erase i, g (r, j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hPi, Option.getD_none, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hne : P (r, j) ≠ none := fun hPj => hji (hrow r j i hPj hPi)
          rcases Option.ne_none_iff_exists'.mp hne with ⟨a, ha⟩
          rw [ha, Option.getD_some, hcompat (r, j) a ha]
        simp only [forcedRows, hPi, Option.getD_none, hsum_P, ← hsum_all]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        exact add_sub_cancel_right _ _
    rw [hfg]
    exact hg
  · intro hvalid
    refine ⟨forcedRows P, hvalid, ?_⟩
    intro x a hPx
    simp [forcedRows, hPx]

end OMA.S_mo_295423_Proof

theorem OMA.solution : type_of% @OMA.S_mo_295423.main := by
  intro n P
  dsimp only
  refine ⟨OMA.S_mo_295423_Proof.cells_length n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OMA.S_mo_295423_Proof.length_list_product, OMA.S_mo_295423_Proof.cells_length n]
  · intro k D
    exact OMA.S_mo_295423_Proof.certify_exists_iff P k D
  · exact OMA.S_mo_295423_Proof.solvable_iff_certify_zero P
  · intro ask hask
    exact OMA.S_mo_295423_Proof.minimum_spec P ask hask
  · intro ask hask
    exact OMA.S_mo_295423_Proof.minimal_spec P ask hask
  · intro x y hxy hrow hPx hPy
    exact OMA.S_mo_295423_Proof.duplicate_spec P x y hxy hrow hPx hPy
  · intro hrow
    exact OMA.S_mo_295423_Proof.forcedRows_spec P hrow
