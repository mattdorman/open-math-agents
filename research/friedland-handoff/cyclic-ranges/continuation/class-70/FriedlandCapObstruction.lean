import FriedlandTwoFifthsPropagation

/-! A projection obstruction for augmented tensor tangents with additional coordinate fibres. -/

namespace FriedlandCapObstruction

open FriedlandPeriodCore.CriticalAugmented

/-- Kill the ordinary third factors in the common matrix annihilator. On this subspace each
ordinary point costs at most one copy of the common matrix dimension, and the remaining
first and second coordinate fibres contribute at most aα+bβ constraints. -/
theorem projection_bound {a b c r α β γ : ℕ} (full : Aug a b c r α β γ) :
    (c-r)*(a*b-(r+γ)) ≤ a*α+b*β := by
  classical
  obtain ⟨F,detect⟩ := full
  let M : Matrix (Fin r ⊕ Fin γ) (Fin a × Fin b) ℂ :=
    fun t ij => t.elim (fun s => F.x s ij.1*F.y s ij.2) (fun s => F.cx s ij.1*F.cy s ij.2)
  let E := M.mulVecLin.ker
  let e := Module.finrank ℂ E
  have dimension := M.mulVecLin.finrank_range_add_finrank_ker
  have cod := Submodule.finrank_le M.mulVecLin.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at cod
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at dimension
  have lower : a*b-(r+γ) ≤ e := by change _ + e = _ at dimension;omega
  let H (v : Fin c → E) (i : Fin a) (j : Fin b) (k : Fin c) := (v k).val (i,j)
  let cut (v : Fin c → E) (t : Fin r) : E := ∑ k,F.z t k • v k
  let other (v : Fin c → E) : ((Fin α × Fin a) ⊕ (Fin β × Fin b)) → ℂ :=
    Sum.elim (fun ti => ∑ j, ∑ k,F.ay ti.1 j*F.az ti.1 k*H v ti.2 j k)
      (fun tj => ∑ i, ∑ k,F.bx tj.1 i*F.bz tj.1 k*H v i tj.2 k)
  let L : (Fin c → E) →ₗ[ℂ] (Fin r → E) × (((Fin α × Fin a) ⊕ (Fin β × Fin b)) → ℂ) :=
    { toFun := fun v => (cut v,other v)
      map_add' := by
        intro v w
        apply Prod.ext
        · funext t;simp [cut,smul_add,Finset.sum_add_distrib]
        · funext k;rcases k with ⟨t,i⟩|⟨t,j⟩ <;>
            simp [other,H,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro s v
        apply Prod.ext
        · funext t
          simp only [cut,Pi.smul_apply,RingHom.id_apply,Prod.smul_fst]
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k _;rw [smul_comm]
        · funext k;rcases k with ⟨t,i⟩|⟨t,j⟩ <;>
            simp [other,H,Finset.mul_sum,mul_left_comm] }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v van
    have first : cut v=0 := congrArg Prod.fst van
    have second : other v=0 := congrArg Prod.snd van
    have z (t : Fin r) (i : Fin a) (j : Fin b) : ∑ k,F.z t k*H v i j k=0 := by
      have eq := congrArg (fun x : E => x.val (i,j)) (congrFun first t)
      simpa only [cut,H,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Submodule.coe_zero] using eq
    have mature (k : Fin c) : M.mulVec (v k).val=0 := (v k).property
    have kill := detect (H v)
      (fun t i => by simp_rw [mul_assoc,← Finset.mul_sum,z,mul_zero,Finset.sum_const_zero])
      (fun t j => by simp_rw [mul_assoc,← Finset.mul_sum,z,mul_zero,Finset.sum_const_zero])
      (fun t k => by simpa only [M,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Sum.elim_inl,H,Pi.zero_apply]
                        using congrFun (mature k) (.inl t))
      (fun t i => congrFun second (.inl (t,i)))
      (fun t j => congrFun second (.inr (t,j)))
      (fun t k => by simpa only [M,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Sum.elim_inr,H,Pi.zero_apply]
                        using congrFun (mature k) (.inr t))
    funext k
    apply Subtype.ext
    funext ij
    exact congrFun (congrFun (congrFun kill ij.1) ij.2) k
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have coord_dim (n : ℕ) : Module.finrank ℂ (Fin n → E)=n*e := by
    rw [Module.finrank_pi_fintype ℂ (M:=fun _ : Fin n => E)]
    simp [e]
  rw [Module.finrank_prod,coord_dim,coord_dim,Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin] at bound
  change c*e ≤ r*e+(α*a+β*b) at bound
  calc (c-r)*(a*b-(r+γ)) ≤ (c-r)*e := Nat.mul_le_mul_left _ lower
       _ = c*e-r*e := Nat.sub_mul _ _ _
       _ ≤ a*α+b*β := by simpa only [Nat.mul_comm α a,Nat.mul_comm β b] using Nat.sub_le_of_le_add (by omega : c*e ≤ (α*a+β*b)+r*e)

/-- Every version obtained by retaining more of the same neutral donor strip fails
the projection test by exactly 220 dimensions. -/
theorem uniform_deficit (j : ℕ) :
    ((118+72*j)-74)*(10*120-(74+1001)) = 120*(44+75*j)+220 := by omega

theorem no_mixed_cap (j : ℕ) : ¬Aug 10 120 (118+72*j) 74 0 (44+75*j) 1001 := by
  intro h
  have bad := projection_bound h
  rw [uniform_deficit] at bad
  omega

end FriedlandCapObstruction

#print axioms FriedlandCapObstruction.projection_bound
#print axioms FriedlandCapObstruction.no_mixed_cap
