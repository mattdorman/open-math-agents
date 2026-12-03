import MixedCapKernel

/-! Mixed normal contractions, allocation of the third coordinates and lifting a pure binary witness. -/

namespace FriedlandMixedCap

open FriedlandPeriodCore.CriticalAugmented

private theorem contracted {K A B C O E G P W : Type} [Field K]
    [Fintype A] [Fintype B] [Fintype C] [Fintype O] [Fintype E]
    (label : O → P) (outside : G → P) (cover : ∀ s, s ∈ Set.range label ∨ s ∈ Set.range outside)
    (weight : Matrix W (O ⊕ E) K) (x : P → A → K) (y : P → B → K) (extraX : E → A → K)
    (Z : Matrix (O ⊕ E) C K) (coupled : weight * Z = 0) (indep : Function.Injective Z.mulVec)
    (good : Kernel label weight x y extraX) :
    let factors : Factors A B C O (Fin 0) E G K :=
      ⟨fun o => x (label o), fun o => y (label o), fun o => Z (.inl o), 0, 0,
        extraX, fun e => Z (.inr e), fun g => x (outside g), fun g => y (outside g)⟩
    Detect factors := by
  intro factors H xarm yarm common _ extra gamma
  let F (t : O ⊕ E) (ij : A × B) := ∑ k, Z t k * H ij.1 ij.2 k
  have products (s : P) (k : C) : (∑ ij : A × B, (x s ij.1 * y s ij.2) * H ij.1 ij.2 k) = 0 := by
    rw [Fintype.sum_prod_type]
    rcases cover s with ⟨o, rfl⟩ | ⟨g, rfl⟩
    · exact common o k
    · exact gamma g k
  have zero : F = 0 := by
    apply good
    · intro t s
      calc
        _ = ∑ k, Z t k * (∑ ij : A × B, (x s ij.1 * y s ij.2) * H ij.1 ij.2 k) := by
          simp only [F, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro ij _
          ring
        _ = 0 := by simp only [products, mul_zero, Finset.sum_const_zero]
    · intro o i
      simpa only [F, factors, Finset.mul_sum, mul_assoc] using xarm o i
    · intro o j
      simpa only [F, factors, Finset.mul_sum, mul_assoc] using yarm o j
    · intro e j
      simpa only [F, factors, Finset.mul_sum, mul_assoc] using extra e j
    · intro w
      funext ij
      have vanish (k : C) : (∑ t, weight w t * Z t k) = 0 := congrFun (congrFun coupled w) k
      change (∑ t, weight w t • F t) ij = 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = ∑ k, (∑ t, weight w t * Z t k) * H ij.1 ij.2 k := by
          simp only [F, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by simp only [vanish, zero_mul, Finset.sum_const_zero]
  funext i j k
  have recover : Z.mulVec (H i j) = Z.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext t
    exact congrFun (congrFun zero t) (i,j)
  exact congrFun (indep recover) k

/-- A binary augmented witness lifts through its full matrix of ordinary and pure coordinate fibres. -/
theorem aug_of_binary {a b c o α e g : ℕ}
    (F : Factors (Fin a) (Fin b) (Fin c) (Fin o) (Fin α) (Fin e) (Fin g) (ZMod 2))
    (detect : Detect F) : Aug a b c o α e g := by
  classical
  let I := F.map (fun s : ZMod 2 => (s.val : ℤ))
  have reduction : I.map (Int.castRingHom (ZMod 2)) = F := by
    cases F
    simp [I, Factors.map]
  have modTwo : Function.Injective ((rows I).map (Int.castRingHom (ZMod 2))).mulVec := by
    rw [rows_map, reduction]
    exact (injective_rows_iff F).mpr detect
  refine ⟨I.map (Int.castRingHom ℂ), (injective_rows_iff _).mp ?_⟩
  rw [← rows_map]
  exact FriedlandGap430.injective_lift _ modTwo

/-- Choose independent third coordinates in the relation kernel. The unselected sample labels
are precisely the third-axis fibres. The beta-only labels contribute one arm and no sample. -/
theorem of_binary_kernel {a b c o e g w : ℕ} {P : Type} [Fintype P] (label : Fin o ↪ P)
    (weight : Matrix (Fin w) (Fin o ⊕ Fin e) (ZMod 2)) (x : P → Fin a → ZMod 2) (y : P → Fin b → ZMod 2)
    (extraX : Fin e → Fin a → ZMod 2) (cardP : Fintype.card P = o + g) (room : c + w ≤ o + e)
    (good : Kernel label weight x y extraX) : Aug a b c o 0 e g := by
  classical
  let T := {s : P // s ∉ Set.range label}
  let index : T ≃ Fin g := Fintype.equivFinOfCardEq (by
    change Fintype.card {s : P // s ∉ Set.range label} = g
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr label.toEquivRange, Fintype.card_fin, cardP]
    omega)
  let outside (s : Fin g) : P := (index.symm s).val
  have cover (s : P) : s ∈ Set.range label ∨ s ∈ Set.range outside := by
    by_cases hit : s ∈ Set.range label
    · exact Or.inl hit
    · refine Or.inr ⟨index ⟨s, hit⟩, ?_⟩
      change (index.symm (index ⟨s, hit⟩)).val = s
      rw [index.symm_apply_apply]
  obtain ⟨Z, L, coupled, left⟩ := FourthNormalPriorNine.CriticalThreeQuotient.kernel_frame_finite
    (N := Fin c) weight (by simp only [Fintype.card_fin, Fintype.card_sum]; omega)
  have reconstruct (v : Fin c → ZMod 2) : L.mulVec (Z.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, left, Matrix.one_mulVec]
  have independent : Function.Injective Z.mulVec := fun u v eq =>
    (reconstruct u).symm.trans ((congrArg L.mulVec eq).trans (reconstruct v))
  exact aug_of_binary _ (contracted label outside cover weight x y extraX Z coupled independent good)

theorem cap_two {P : Type} [Fintype P] (label : Fin 148 ↪ P)
    (weight : Matrix (Fin 3) (Fin 148 ⊕ Fin 45) (ZMod 2))
    (x : P → Fin 10 → ZMod 2) (y : P → Fin 240 → ZMod 2) (extraX : Fin 45 → Fin 10 → ZMod 2)
    (cardP : Fintype.card P = 2150) (good : Kernel label weight x y extraX) :
    Aug 10 240 190 148 0 45 2002 :=
  of_binary_kernel label weight x y extraX cardP (by decide) good

end FriedlandMixedCap

#print axioms FriedlandMixedCap.aug_of_binary
#print axioms FriedlandMixedCap.of_binary_kernel
#print axioms FriedlandMixedCap.cap_two
