import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Reusable cyclic tensor-rank certification library

The marked tangent transfer, cyclic coefficient readback, forest normal
coordinates and leading-coefficient extraction from the checked b=431
proof are collected under one namespace for independent numeric modules.
-/

namespace FriedlandCyclicFamily

section

namespace HigherPencil

theorem augmented_span_of_annihilator {𝕜 I J K P Q : Type*} [Field 𝕜]
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype Q]
    (x : P → I → 𝕜) (y : P → J → 𝕜) (z : P → K → 𝕜) (x' : Q → I → 𝕜) (y' : Q → J → 𝕜)
    (detect : ∀ H : I → J → K → 𝕜,
      (∀ t i, ∑ j, ∑ k, (y t j*z t k)*H i j k=0) →
      (∀ t j, ∑ i, ∑ k, (x t i*z t k)*H i j k=0) →
      (∀ t k, ∑ i, ∑ j, (x t i*y t j)*H i j k=0) →
      (∀ t k, ∑ i, ∑ j, (x' t i*y' t j)*H i j k=0) → H=0) :
    ∀ T : I → J → K → 𝕜,
      ∃ u : P → I → 𝕜, ∃ v : P → J → 𝕜, ∃ w : P → K → 𝕜, ∃ w' : Q → K → 𝕜, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k) := by
  classical
  let C := (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K)))
  let M : Matrix (I × J × K) C 𝕜
    | (i,j,k),.inl (t,h) => if h=i then y t j*z t k else 0
    | (i,j,k),.inr (.inl (t,h)) => if h=j then x t i*z t k else 0
    | (i,j,k),.inr (.inr (.inl (t,h))) => if h=k then x t i*y t j else 0
    | (i,j,k),.inr (.inr (.inr (t,h))) => if h=k then x' t i*y' t j else 0
  have no_rel (v : I × J × K → 𝕜) (hv : M.transpose.mulVec v=0) : v=0 := by
    let H (i : I) (j : J) (k : K) := v (i,j,k)
    have read (c : C) : (∑ q : I × J × K, M q c * v q)=0 := congrFun hv c
    have zero := detect H
      (fun t i => by simpa [H,M,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel] using read (.inl (t,i)))
      (fun t j => by simpa [H,M,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel] using read (.inr (.inl (t,j))))
      (fun t k => by simpa [H,M,Fintype.sum_prod_type,ite_mul] using read (.inr (.inr (.inl (t,k)))))
      (fun t k => by simpa [H,M,Fintype.sum_prod_type,ite_mul] using read (.inr (.inr (.inr (t,k)))))
    funext ⟨i,j,k⟩
    exact congrFun (congrFun (congrFun zero i) j) k
  have ker : LinearMap.ker M.transpose.mulVecLin=⊥ := by
    apply bot_unique
    intro u hu
    exact (Submodule.mem_bot 𝕜).mpr (no_rel u hu)
  have size := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ker)
  change M.transpose.rank=Module.finrank 𝕜 (I × J × K → 𝕜) at size
  rw [Matrix.rank_transpose] at size
  have onto : Function.Surjective M.mulVec := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq size)
  intro T
  obtain ⟨p,hp⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => p (.inl (t,i)),fun t j => p (.inr (.inl (t,j))),
    fun t k => p (.inr (.inr (.inl (t,k)))),fun t k => p (.inr (.inr (.inr (t,k)))),?_⟩
  intro i j k
  refine (congrFun hp (i,j,k)).symm.trans ?_
  change (∑ q : (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K))), M (i,j,k) q*p q)=_
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,M,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.sum_add_distrib]
  simp only [mul_assoc,mul_comm,add_assoc]

end HigherPencil

namespace CriticalThreeQuotient

private lemma exterior_embedding {A M : Type*} [Fintype A] [Fintype M] (e : M ↪ A) :
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, Set.range f = (Set.range e)ᶜ := by
  classical
  let C := {s : A // s ∉ Set.range e}
  let g : C ≃ Fin (Fintype.card A-Fintype.card M) := Fintype.equivFinOfCardEq (by
    change Fintype.card {s : A // s ∉ Set.range e} = _
    rw [Fintype.card_subtype_compl,← Fintype.card_congr e.toEquivRange])
  let f := g.symm.toEmbedding.trans (Function.Embedding.subtype (fun s : A => s ∉ Set.range e))
  refine ⟨f, Set.ext fun s => ⟨?_,?_⟩⟩
  · rintro ⟨p,rfl⟩
    exact (g.symm p).property
  · intro hs
    refine ⟨g ⟨s,hs⟩,?_⟩
    change (g.symm (g ⟨s,hs⟩)).val = s
    rw [Equiv.symm_apply_apply]

lemma augmented_of_contracted {K I J A M N G : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype A] [Fintype M] [Fintype N]
    (e : M ↪ A) (x : A → I → K) (y : A → J → K) (Z : Matrix M N K)
    (Q : Matrix G M K) (qZ : Q*Z=0)
    (detect : ∀ (H : I → J → N → K) (F : M → I×J → K),
      (∀ t i j, F t (i,j) = ∑ k, Z t k*H i j k) →
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*F t (i,j))=0) →
      (∀ t j, (∑ i, x (e t) i*F t (i,j))=0) →
      (∀ q, (∑ t, Q q t • F t)=0) → H=0) :
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, Set.range f = (Set.range e)ᶜ ∧
      ∀ T : I → J → N → K,
      ∃ u : M → I → K, ∃ v : M → J → K, ∃ w : M → N → K,
      ∃ w' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(y (e t) j*w t k))) +
          ∑ t, x (f t) i*(y (f t) j*w' t k) := by
  classical
  obtain ⟨f,hf⟩ := exterior_embedding e
  refine ⟨f,hf,HigherPencil.augmented_span_of_annihilator (fun t => x (e t)) (fun t => y (e t))
    Z (fun p => x (f p)) (fun p => y (f p)) ?_⟩
  intro H xarm yarm marked exterior
  let F (t : M) (ij : I×J) := ∑ k, Z t k*H ij.1 ij.2 k
  have allprod (s : A) (k : N) : (∑ ij : I×J, (x s ij.1*y s ij.2)*H ij.1 ij.2 k)=0 := by
    rw [Fintype.sum_prod_type]
    by_cases hs : s ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hs
      exact marked t k
    · have hm : s ∈ Set.range f := by rw [hf]; exact hs
      obtain ⟨p,rfl⟩ := hm
      exact exterior p k
  refine detect H F (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro t s
    calc
      _ = ∑ k, Z t k*(∑ ij : I×J, (x s ij.1*y s ij.2)*H ij.1 ij.2 k) := by
        simp only [F,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro ij _
        ring
      _ = 0 := by simp [allprod]
  · intro t i
    simpa only [F,Finset.mul_sum,mul_assoc] using xarm t i
  · intro t j
    simpa only [F,Finset.mul_sum,mul_assoc] using yarm t j
  · intro q
    funext ij
    have zero (k : N) : (∑ t, Q q t*Z t k)=0 := congrFun (congrFun qZ q) k
    change (∑ t, Q q t • F t) ij = 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∑ k, (∑ t, Q q t*Z t k)*H ij.1 ij.2 k := by
        simp only [F,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [zero]

lemma augmented_of_normal_relations {K I J A M N G : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype A] [Fintype M] [Fintype N]
    (e : M ↪ A) (x : A → I → K) (y : A → J → K) (Z : Matrix M N K)
    (Q : Matrix G M K) (qZ : Q*Z=0) (frame : Function.Injective Z.mulVec)
    (detect : ∀ F : M → I×J → K,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*F t (i,j))=0) →
      (∀ t j, (∑ i, x (e t) i*F t (i,j))=0) →
      (∀ q, (∑ t, Q q t • F t)=0) → F=0) :
    ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, ∀ T : I → J → N → K,
      ∃ u : M → I → K, ∃ v : M → J → K, ∃ w : M → N → K,
      ∃ w' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (u t i*(y (e t) j*Z t k)+x (e t) i*(v t j*Z t k)+x (e t) i*(y (e t) j*w t k))) +
          ∑ t, x (f t) i*(y (f t) j*w' t k) := by
  obtain ⟨f,_,span⟩ := augmented_of_contracted e x y Z Q qZ (by
    intro H F value outer row col coupled
    have zero := detect F outer row col coupled
    funext i j k
    apply congrFun (frame (a₁:=H i j) (a₂:=0) ?_) k
    rw [Matrix.mulVec_zero]
    funext t
    exact (value t i j).symm.trans (congrFun (congrFun zero t) (i,j)))
  exact ⟨f,span⟩

end CriticalThreeQuotient

namespace CriticalThreeQuotient

lemma kernel_frame_finite {K M N G : Type*} [Field K] [Fintype M] [Fintype N] [Fintype G]
    [DecidableEq N] (Q : Matrix G M K)
    (room : Fintype.card N ≤ Fintype.card M-Fintype.card G) :
    ∃ Z : Matrix M N K, ∃ L : Matrix N M K, Q*Z=0 ∧ L*Z=1 := by
  classical
  let F := Q.mulVecLin
  have dims : Module.finrank K F.range+Module.finrank K F.ker=Fintype.card M := by
    simpa only [Module.finrank_fintype_fun_eq_card] using F.finrank_range_add_finrank_ker
  have height : Module.finrank K F.range ≤ Fintype.card G := by
    simpa only [Module.finrank_fintype_fun_eq_card] using F.range.finrank_le
  have fit : Module.finrank K (N → K) ≤ Module.finrank K F.ker := by
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp fit
  let f := F.ker.subtype.comp g
  have injective : Function.Injective f := Subtype.val_injective.comp hg
  obtain ⟨L,hL⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  refine ⟨LinearMap.toMatrix' f,LinearMap.toMatrix' L,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',map_zero]
    change F.comp f = 0
    apply LinearMap.ext
    intro v
    exact (g v).property
  · rw [← LinearMap.toMatrix'_comp,hL,LinearMap.toMatrix'_id]

lemma augmented_of_relation_matrix {K I J A M : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype A] [Fintype M] {u : ℕ}
    (e : M ↪ A) (x : A → I → K) (y : A → J → K) (Q : Matrix (Fin u) M K)
    (detect : ∀ F : M → I×J → K,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*F t (i,j))=0) →
      (∀ t j, (∑ i, x (e t) i*F t (i,j))=0) →
      (∀ q, (∑ t, Q q t • F t)=0) → F=0) :
    let N := Fin (Fintype.card M-u)
    ∃ Z : Matrix M N K, ∃ f : Fin (Fintype.card A-Fintype.card M) ↪ A, ∀ T : I → J → N → K,
      ∃ U : M → I → K, ∃ V : M → J → K, ∃ W : M → N → K,
      ∃ W' : Fin (Fintype.card A-Fintype.card M) → N → K, ∀ i j k,
        T i j k = (∑ t, (U t i*(y (e t) j*Z t k)+x (e t) i*(V t j*Z t k)+x (e t) i*(y (e t) j*W t k))) +
          ∑ t, x (f t) i*(y (f t) j*W' t k) := by
  classical
  intro N
  obtain ⟨Z,L,qZ,left⟩ := kernel_frame_finite (N:=N) Q (by simp [N])
  refine ⟨Z,augmented_of_normal_relations e x y Z Q qZ ?_ detect⟩
  have recover (v : N→K) : L.mulVec (Z.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
  intro s t h
  exact (recover s).symm.trans ((congrArg L.mulVec h).trans (recover t))

end CriticalThreeQuotient

namespace CriticalHigher.PrimeTangent

theorem integer_matrix_lift (K : Type*) [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℤ)
    (onto : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom K)).mulVec := by
  classical
  obtain ⟨b,right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  let B : Matrix J I ℤ := fun j i => (b j i).val
  have reduction : B.map (Int.castRingHom (ZMod p))=b := by
    ext j i
    change (((b j i).val : ℤ) : ZMod p)=b j i
    simp
  let D := A*B
  have mod_det : (Int.castRingHom (ZMod p)) D.det=1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=A*B from rfl,Matrix.map_mul,reduction,right,Matrix.det_one]
  have nonzero : D.det≠0 := by
    intro zero
    rw [zero,map_zero] at mod_det
    exact zero_ne_one mod_det
  have unit : IsUnit (D.map (Int.castRingHom K)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (D.det : K)≠0
    exact_mod_cast nonzero
  have product_onto := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr unit)
  intro target
  obtain ⟨u,hu⟩ := product_onto target
  refine ⟨(B.map (Int.castRingHom K)).mulVec u,?_⟩
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul]
  exact hu

theorem tangent_iff_matrix {K A B C P : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : P → A → K) (y : P → B → K) (z : P → C → K)
    (M : Matrix ((A × B) × C) (P × (A ⊕ (B ⊕ C))) K)
    (entry : ∀ i j k t s, M ((i,j),k) (t,s) =
      s.elim (fun i' => if i'=i then y t j*z t k else 0)
        (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
          (fun k' => if k'=k then x t i*y t j else 0))) :
    (∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) ↔
    Function.Surjective M.mulVec := by
  have action (q : P × (A ⊕ (B ⊕ C)) → K) (i : A) (j : B) (k : C) :
      M.mulVec q ((i,j),k) = ∑ t, (q (t,.inl i)*(y t j*z t k) +
        x t i*(q (t,.inr (.inl j))*z t k) + x t i*(y t j*q (t,.inr (.inr k)))) := by
    change (∑ s, M ((i,j),k) s*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
    ring
  constructor
  · intro spanning T
    obtain ⟨u,v,w,hit⟩ := spanning (fun i j k => T ((i,j),k))
    let q : P × (A ⊕ (B ⊕ C)) → K := fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    exact (action q i j k).trans (hit i j k).symm
  · intro onto T
    obtain ⟨q,hit⟩ := onto (fun row => T row.1.1 row.1.2 row.2)
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hit ((i,j),k)).symm.trans (action q i j k)

end CriticalHigher.PrimeTangent

namespace CriticalHigher.PrimeTangent

private theorem integer_tangent_iff (K : Type*) [Field K] {A B C P : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype P] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : P → A → ℤ) (y : P → B → ℤ) (z : P → C → ℤ) :
    let M : Matrix ((A × B) × C) (P × (A ⊕ (B ⊕ C))) ℤ := fun row col =>
      col.2.elim (fun i => if i=row.1.1 then y col.1 row.1.2*z col.1 row.2 else 0)
        (Sum.elim (fun j => if j=row.1.2 then x col.1 row.1.1*z col.1 row.2 else 0)
          (fun k => if k=row.2 then x col.1 row.1.1*y col.1 row.1.2 else 0))
    (∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*((y t j : K)*(z t k : K)) +
        (x t i : K)*(v t j*(z t k : K)) + (x t i : K)*((y t j : K)*w t k))) ↔
      Function.Surjective (M.map (Int.castRingHom K)).mulVec := by
  intro M
  apply tangent_iff_matrix
  intro i j k t s
  change (Int.castRingHom K) (M ((i,j),k) (t,s)) = _
  rcases s with i' | j' | k'
  · by_cases h : i'=i <;> simp [M,h]
  · by_cases h : j'=j <;> simp [M,h]
  · by_cases h : k'=k <;> simp [M,h]

theorem lift_over (K : Type*) [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    {A B C P : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype P]
    (x : P → A → ZMod p) (y : P → B → ZMod p) (z : P → C → ZMod p)
    (span : ∀ T : A → B → C → ZMod p, ∃ u : P → A → ZMod p, ∃ v : P → B → ZMod p,
      ∃ w : P → C → ZMod p, ∀ i j k, T i j k =
        ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) :
    ∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : K)*((z t k).val : K)) +
        ((x t i).val : K)*(v t j*((z t k).val : K)) + ((x t i).val : K)*(((y t j).val : K)*w t k)) := by
  classical
  let X (t : P) (i : A) : ℤ := (x t i).val
  let Y (t : P) (j : B) : ℤ := (y t j).val
  let Z (t : P) (k : C) : ℤ := (z t k).val
  have reduced := (integer_tangent_iff (ZMod p) X Y Z).mp (by
    simpa only [X,Y,Z,Int.cast_natCast,ZMod.natCast_zmod_val] using span)
  have full := (integer_tangent_iff K X Y Z).mpr (integer_matrix_lift K _ reduced)
  simpa only [X,Y,Z,Int.cast_natCast] using full

end CriticalHigher.PrimeTangent

namespace CriticalReduction

open Arxiv.«0805.3777» Set Filter
open scoped Topology

lemma interior_polynomial_zero_locus {J : Type} (P : MvPolynomial J ℂ) (hP : P ≠ 0) :
    interior {y : J → ℂ | MvPolynomial.eval y P = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hn := mem_interior_iff_mem_nhds.mp ha
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, _, box, hin, hsub⟩ := hn
  apply hP
  apply MvPolynomial.funext_set box (fun j => infinite_of_mem_nhds (a j) (hin j))
  intro y hy
  have hyI : y ∈ I.pi box := fun j _ => hy j (Set.mem_univ _)
  have hzero : MvPolynomial.eval y P = 0 := hsub hyI
  simpa only [map_zero] using hzero

lemma eval_substitution {I J : Type} (F : J → MvPolynomial I ℂ) (x : I → ℂ)
    (P : MvPolynomial J ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) P := by
  have he : (MvPolynomial.aeval x).comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (F j)) := by
    ext j
    simp [MvPolynomial.aeval_eq_eval]
  exact DFunLike.congr_fun he P

lemma vanishing_on_polynomial_image {I J : Type} [Fintype I] [Fintype J]
    (hd : Fintype.card I < Fintype.card J) (F : J → MvPolynomial I ℂ) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ x : I → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) P = 0 := by
  classical
  have hn : ¬ AlgebraicIndependent ℂ F := by
    intro h
    have hc := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at hc
    have : Fintype.card J ≤ Fintype.card I := by simpa [Cardinal.mk_fintype] using hc
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, ha, hP⟩ := hn
  refine ⟨P, hP, ?_⟩
  intro x
  rw [← eval_substitution F x P, ha, map_zero]

lemma generic_chart_relation {I J K : Type} [Fintype I] [Fintype J]
    (hd : Fintype.card I < Fintype.card J) (chart : J → MvPolynomial I ℂ)
    (full : J → MvPolynomial K ℂ)
    (hnormal : ∀ x : K → ℂ, (∀ i, x i ≠ 0) →
      ∃ y : I → ℂ, ∀ j, MvPolynomial.eval x (full j) = MvPolynomial.eval y (chart j)) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ x : K → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval x (full j)) P = 0 := by
  classical
  obtain ⟨P, hP, hvanish⟩ := vanishing_on_polynomial_image hd chart
  have hpoly : MvPolynomial.aeval full P = 0 := by
    apply MvPolynomial.funext_set (fun _ : K => ({0}ᶜ : Set ℂ))
      (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl)
    intro x hx
    have hx0 (i : K) : x i ≠ 0 := hx i (Set.mem_univ _)
    obtain ⟨y, hy⟩ := hnormal x hx0
    rw [eval_substitution full x P, funext hy, map_zero]
    exact hvanish y
  refine ⟨P, hP, fun x => ?_⟩
  rw [← eval_substitution full x P, hpoly, map_zero]

lemma zero_is_simple (ds : List ℕ) : Holor.CPRankMax1 (0 : Holor ℂ ds) := by
  induction ds with
  | nil => exact .nil _
  | cons n ds ih =>
    have h := Holor.CPRankMax1.cons (0 : Holor ℂ [n]) (0 : Holor ℂ ds) ih
    have he : Holor.mul (0 : Holor ℂ [n]) (0 : Holor ℂ ds) = (0 : Holor ℂ (n :: ds)) := by
      funext i
      change (0 : ℂ) * 0 = 0
      simp
    rwa [he] at h

lemma decomposition_of_rank_bound {ds : List ℕ} (T : Holor ℂ ds) (r : ℕ) (hr : T.cprank ≤ r) :
    Holor.CPRankMax r T := by
  classical
  have hmin : Holor.CPRankMax T.cprank T :=
    Nat.find_spec (p := fun k => Holor.CPRankMax k T) ⟨ds.prod, Holor.cprankMax_upper_bound T⟩
  induction r, hr using Nat.le_induction with
  | base => exact hmin
  | succ k _ ih => simpa using Holor.CPRankMax.succ k 0 T (zero_is_simple ds) ih

lemma finite_sum_of_simple {ds : List ℕ} {r : ℕ} {T : Holor ℂ ds} (h : Holor.CPRankMax r T) :
    ∃ u : Fin r → Holor ℂ ds, (∀ i, Holor.CPRankMax1 (u i)) ∧ ∑ i, u i = T := by
  induction h with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | succ k x y hx hy ih =>
    obtain ⟨u, hu, hs⟩ := ih
    refine ⟨Fin.cons x u, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hu j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]

lemma rectangular_indices (d e f : ℕ) :
    ∃ E : HolorIndex [d,e,f] ≃ Fin d × Fin e × Fin f, ∀ (i : Fin d) (j : Fin e) (k : Fin f),
      E.symm (i,j,k) = ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩ := by
  let mk (z : Fin d × Fin e × Fin f) : HolorIndex [d,e,f] :=
    ⟨[z.1.val,z.2.1.val,z.2.2.val],.cons z.1.isLt (.cons z.2.1.isLt (.cons z.2.2.isLt .nil))⟩
  have hb : Function.Bijective mk := by
    constructor
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
      have he := congrArg Subtype.val h
      simp [mk] at he
      exact Prod.ext (Fin.ext he.1) (Prod.ext (Fin.ext he.2.1) (Fin.ext he.2.2))
    · rintro ⟨is,h⟩
      cases h with | cons hi h =>
        cases h with | cons hj h =>
          cases h with | cons hk h =>
            cases h
            exact ⟨(⟨_,hi⟩,⟨_,hj⟩,⟨_,hk⟩),rfl⟩
  exact ⟨(Equiv.ofBijective mk hb).symm, fun _ _ _ => rfl⟩

lemma simple_coordinates {d e f : ℕ} {T : Holor ℂ [d,e,f]} (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin d → ℂ) (b : Fin e → ℂ) (c : Fin f → ℂ), ∀ i j k,
      T ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩ = a i * b j * c k := by
  cases h with
  | cons a yz hyz =>
    cases hyz with
    | cons b zs hzs =>
      cases hzs with
      | cons c z hz =>
        refine ⟨fun i => a ⟨[i.val],.cons i.isLt .nil⟩,
          fun j => b ⟨[j.val],.cons j.isLt .nil⟩,
          fun k => c ⟨[k.val],.cons k.isLt .nil⟩ * z ⟨[],.nil⟩, ?_⟩
        intro i j k
        change a _ * (b _ * (c _ * z _)) = a _ * b _ * (c _ * z _)
        rw [mul_assoc]
        rfl

lemma sum_coordinates {d e f : ℕ} (E : HolorIndex [d,e,f] ≃ Fin d × Fin e × Fin f)
    (hE : ∀ (i : Fin d) (j : Fin e) (k : Fin f),
      E.symm (i,j,k) = ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩)
    (T : Holor ℂ [d,e,f]) (r : ℕ) (hr : T.cprank ≤ r) :
    ∃ (a : Fin r → Fin d → ℂ) (b : Fin r → Fin e → ℂ) (c : Fin r → Fin f → ℂ),
      ∀ q, (∑ t, a t (E q).1 * b t (E q).2.1 * c t (E q).2.2) = T q := by
  classical
  obtain ⟨u,hu,hT⟩ := finite_sum_of_simple (decomposition_of_rank_bound T r hr)
  choose a b c habc using fun t => simple_coordinates (hu t)
  refine ⟨a,b,c,fun q => ?_⟩
  have term (t : Fin r) := habc t (E q).1 (E q).2.1 (E q).2.2
  have at_q := Finset.sum_apply (M := fun _ : HolorIndex [d,e,f] => ℂ) q
    (Finset.univ : Finset (Fin r)) (fun t => fun v => u t v)
  refine (Finset.sum_congr rfl (fun t _ => ?_)).trans (at_q.symm.trans (congrFun hT q))
  simpa only [← hE,Prod.mk.eta,Equiv.symm_apply_apply] using (term t).symm

lemma rectangular_polynomial {J : Type} [Fintype J] (d e f r : ℕ)
    (E : J ≃ Fin (d+1) × Fin (e+1) × Fin f) (hd : r*(d+(e+f)) < Fintype.card J) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ (a : Fin r → Fin (d+1) → ℂ) (b : Fin r → Fin (e+1) → ℂ) (c : Fin r → Fin f → ℂ),
        MvPolynomial.eval (fun q => ∑ t, a t (E q).1 * b t (E q).2.1 * c t (E q).2.2) P = 0 := by
  classical
  let Raw := Fin r × (Fin (d+1) ⊕ (Fin (e+1) ⊕ Fin f))
  let Chart := Fin r × (Fin d ⊕ (Fin e ⊕ Fin f))
  let raw (q : J) : MvPolynomial Raw ℂ :=
    ∑ t : Fin r, MvPolynomial.X (t,Sum.inl (E q).1) * MvPolynomial.X (t,Sum.inr (Sum.inl (E q).2.1)) *
      MvPolynomial.X (t,Sum.inr (Sum.inr (E q).2.2))
  let chart (q : J) : MvPolynomial Chart ℂ :=
    ∑ t : Fin r, Fin.cases 1 (fun i => MvPolynomial.X (t,Sum.inl i)) (E q).1 *
      Fin.cases 1 (fun j => MvPolynomial.X (t,Sum.inr (Sum.inl j))) (E q).2.1 *
      MvPolynomial.X (t,Sum.inr (Sum.inr (E q).2.2))
  have hnorm (x : Raw → ℂ) (hx : ∀ j, x j ≠ 0) :
      ∃ y : Chart → ℂ, ∀ q, MvPolynomial.eval x (raw q) = MvPolynomial.eval y (chart q) := by
    let y : Chart → ℂ := fun (t,s) => match s with
      | .inl i => x (t,.inl i.succ) / x (t,.inl 0)
      | .inr (.inl j) => x (t,.inr (.inl j.succ)) / x (t,.inr (.inl 0))
      | .inr (.inr k) => x (t,.inr (.inr k)) * x (t,.inl 0) * x (t,.inr (.inl 0))
    refine ⟨y,fun q => ?_⟩
    simp only [raw,chart,map_sum,map_mul,MvPolynomial.eval_X]
    apply Finset.sum_congr rfl
    intro t _
    have ha (i : Fin (d+1)) :
        MvPolynomial.eval y (Fin.cases 1 (fun i : Fin d => MvPolynomial.X (t,Sum.inl i)) i) =
          x (t,.inl i) / x (t,.inl 0) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hx]
      · simp [y]
    have hb (j : Fin (e+1)) :
        MvPolynomial.eval y (Fin.cases 1 (fun j : Fin e => MvPolynomial.X (t,Sum.inr (Sum.inl j))) j) =
          x (t,.inr (.inl j)) / x (t,.inr (.inl 0)) := by
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [hx]
      · simp [y]
    rw [ha,hb]
    dsimp only [y]
    field_simp [hx]
  have hcard : Fintype.card Chart < Fintype.card J := by
    simpa only [Chart,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using hd
  obtain ⟨P,hP,hzero⟩ := generic_chart_relation hcard chart raw hnorm
  refine ⟨P,hP,fun a b c => ?_⟩
  let x : Raw → ℂ := fun (t,s) => match s with
    | .inl i => a t i
    | .inr (.inl j) => b t j
    | .inr (.inr k) => c t k
  simpa only [raw,x,map_sum,map_mul,MvPolynomial.eval_X] using hzero x

theorem lower_of_count (a b c r : ℕ) (hdim : (a+b+c-2)*r < a*b*c) :
    interior (closure {T : Holor ℂ [a,b,c] | T.cprank ≤ r}) = ∅ := by
  classical
  obtain _|d := a
  · simp at hdim
  obtain _|e := b
  · simp at hdim
  obtain ⟨E,hE⟩ := rectangular_indices (d+1) (e+1) c
  let _ : Fintype (HolorIndex [d+1,e+1,c]) := Fintype.ofEquiv _ E.symm
  have hd : r*(d+(e+c)) < Fintype.card (HolorIndex [d+1,e+1,c]) := by
    rw [Fintype.card_congr E]
    have h : d.succ+e.succ+c-2 = d+(e+c) := by omega
    simpa only [Fintype.card_prod,Fintype.card_fin,h,Nat.mul_comm (d+(e+c)) r,Nat.mul_assoc,
      Nat.succ_eq_add_one] using hdim
  obtain ⟨P,hP,hzero⟩ := rectangular_polynomial d e c r E hd
  let Z := {T : Holor ℂ [d+1,e+1,c] | MvPolynomial.eval T P = 0}
  have hclosed : IsClosed Z := isClosed_eq (MvPolynomial.continuous_eval P) continuous_const
  have hsub : {T : Holor ℂ [d+1,e+1,c] | T.cprank ≤ r} ⊆ Z := by
    intro T hT
    obtain ⟨x,y,z,h⟩ := sum_coordinates E hE T r hT
    change MvPolynomial.eval T P = 0
    simpa only [funext h] using hzero x y z
  have hempty : interior Z = ∅ := interior_polynomial_zero_locus P hP
  apply Set.subset_empty_iff.mp
  simpa only [hempty] using interior_mono (closure_minimal hsub hclosed)

end CriticalReduction

namespace CriticalReduction.Dominance

open Set Filter
open scoped Topology Classical

lemma vector_is_simple {n : ℕ} (v : Holor ℂ [n]) : Holor.CPRankMax1 v := by
  let oneScalar : Holor ℂ [] := fun _ => 1
  have he : Holor.mul v oneScalar = v := by
    funext t
    change v t.take * (1 : ℂ) = v t
    rw [mul_one]
    congr 1
    apply Subtype.ext
    exact List.take_of_length_le t.property.length_eq.le
  rw [← he]
  exact Holor.CPRankMax1.cons _ _ (.nil _)

lemma tensor_sum_rank {d e f r : ℕ} (a : Fin r → Holor ℂ [d])
    (b : Fin r → Holor ℂ [e]) (c : Fin r → Holor ℂ [f]) :
    Holor.CPRankMax r (∑ i, Holor.mul (a i) (Holor.mul (b i) (c i))) := by
  have hs (i : Fin r) : Holor.CPRankMax1 (Holor.mul (a i) (Holor.mul (b i) (c i))) :=
    .cons _ _ (.cons _ _ (vector_is_simple (c i)))
  simpa using Holor.cprankMax_sum (n := 1) Finset.univ
    (fun i => Holor.mul (a i) (Holor.mul (b i) (c i))) (fun i _ => Holor.cprankMax_1 (hs i))

lemma interior_polynomial_zero_locus {J : Type} (P : MvPolynomial J ℂ) (hP : P ≠ 0) :
    interior {y : J → ℂ | MvPolynomial.eval y P = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hn := mem_interior_iff_mem_nhds.mp ha
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, _, box, hin, hsub⟩ := hn
  apply hP
  apply MvPolynomial.funext_set box (fun j => infinite_of_mem_nhds (a j) (hin j))
  intro y hy
  have hyI : y ∈ I.pi box := fun j _ => hy j (Set.mem_univ _)
  have hzero : MvPolynomial.eval y P = 0 := hsub hyI
  simpa only [map_zero] using hzero

lemma eval_substitution {I J : Type} (F : J → MvPolynomial I ℂ) (x : I → ℂ)
    (P : MvPolynomial J ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) P := by
  have he : (MvPolynomial.aeval x).comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (F j)) := by
    ext j
    simp [MvPolynomial.aeval_eq_eval]
  exact DFunLike.congr_fun he P

lemma open_in_spectral_image {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hfp : φ.FinitePresentation) :
    ∃ f : A, f ≠ 0 ∧ ∀ q : PrimeSpectrum A, f ∉ q.asIdeal →
      q ∈ Set.range (PrimeSpectrum.comap φ) := by
  classical
  let z : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  let w : PrimeSpectrum B := ⟨⊥, inferInstance⟩
  have hg : PrimeSpectrum.comap φ w = z := by
    apply PrimeSpectrum.ext
    change Ideal.comap φ ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot φ).mp hinj
  obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hfp)
  have hz : z ∈ T.toSet := by rw [hT]; exact ⟨w, hg⟩
  obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
  change z ∈ PrimeSpectrum.zeroLocus (Set.range C.g) ∧
    z ∉ PrimeSpectrum.zeroLocus {C.f} at hzC
  have hg0 (i : Fin C.n) : C.g i = 0 := by
    have h := (PrimeSpectrum.mem_zeroLocus z _).mp hzC.1 (Set.mem_range_self i)
    exact (Ideal.mem_bot : C.g i ∈ (⊥ : Ideal A) ↔ _).mp h
  have hf0 : C.f ≠ 0 := by
    intro e
    apply hzC.2
    exact (PrimeSpectrum.mem_zeroLocus z _).mpr (Set.singleton_subset_iff.mpr (e ▸ z.asIdeal.zero_mem))
  refine ⟨C.f, hf0, ?_⟩
  intro q hq
  rw [← hT]
  apply Set.mem_iUnion₂.mpr
  refine ⟨C, hC, ?_⟩
  constructor
  · apply (PrimeSpectrum.mem_zeroLocus q _).mpr
    rintro _ ⟨i, rfl⟩
    rw [hg0 i]
    exact q.asIdeal.zero_mem
  · intro e
    exact hq ((PrimeSpectrum.mem_zeroLocus q _).mp e (Set.mem_singleton _))

lemma principal_open_in_image {I J : Type} [Finite I] [Finite J] (F : J → MvPolynomial I ℂ)
    (hinj : Function.Injective (MvPolynomial.aeval F : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ)) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧ ∀ y : J → ℂ, MvPolynomial.eval y P ≠ 0 →
      ∃ x : I → ℂ, ∀ j, MvPolynomial.eval x (F j) = y j := by
  classical
  let φ : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ := MvPolynomial.aeval F
  have hfp : φ.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial J ℂ))
    have he : φ.toRingHom.comp (algebraMap ℂ (MvPolynomial J ℂ)) =
        algebraMap ℂ (MvPolynomial I ℂ) :=
      RingHom.ext (fun a => φ.commutes a)
    rw [he]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨P, hP, hU⟩ := open_in_spectral_image φ.toRingHom hinj hfp
  refine ⟨P, hP, ?_⟩
  intro y hy
  let m := MvPolynomial.pointToPoint (k := ℂ) y
  have hy' : P ∉ m.asIdeal := fun h => hy ((MvPolynomial.mem_vanishingIdeal_singleton_iff y P).mp h)
  obtain ⟨q, hq⟩ := hU m hy'
  obtain ⟨M, hM, hle⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, ?_⟩
  intro j
  let v : MvPolynomial J ℂ := MvPolynomial.X j - MvPolynomial.C (y j)
  have hv : v ∈ m.asIdeal := by
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff y _).mpr
    simp [v]
  have hvq : φ v ∈ q.asIdeal := by
    change v ∈ (PrimeSpectrum.comap φ.toRingHom q).asIdeal
    rwa [hq]
  have hMx := hle hvq
  rw [hx] at hMx
  have he := (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).mp hMx
  simpa [φ, v, MvPolynomial.aeval_eq_eval, sub_eq_zero] using he

lemma dense_image_interior_of_nonempty {I J : Type} [Finite I] [Finite J] (F : J → MvPolynomial I ℂ)
    (h : (interior (Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j)))).Nonempty) :
    Dense (interior (Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j)))) := by
  classical
  let image := Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j))
  have hinj : Function.Injective (MvPolynomial.aeval F : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ) := by
    apply algebraicIndependent_iff_injective_aeval.mp
    apply algebraicIndependent_iff.mpr
    intro Q hQ
    by_contra hne
    have hs : image ⊆ {y : J → ℂ | MvPolynomial.eval y Q = 0} := by
      rintro _ ⟨x, rfl⟩
      change MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) Q = 0
      rw [← eval_substitution F x Q, hQ, map_zero]
    obtain ⟨y, hy⟩ := h
    have bad := interior_mono hs hy
    rw [interior_polynomial_zero_locus Q hne] at bad
    exact bad
  obtain ⟨P, hP, hsurj⟩ := principal_open_in_image F hinj
  let Z := {y : J → ℂ | MvPolynomial.eval y P = 0}
  have ho : IsOpen Zᶜ := (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).isOpen_compl
  have hd : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp (interior_polynomial_zero_locus P hP)
  apply hd.mono
  apply interior_maximal _ ho
  intro y hy
  obtain ⟨x, hx⟩ := hsurj y hy
  exact ⟨x, funext hx⟩

lemma trilinear_image_has_interior {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (a b c : S → J → I) (base : I → ℂ)
    (hspan : ∀ y : J → ℂ, ∃ z : I → ℂ, ∀ j,
      y j = ∑ t : S, (z (a t j) * (base (b t j) * base (c t j)) +
        base (a t j) * (z (b t j) * base (c t j)) +
        base (a t j) * (base (b t j) * z (c t j)))) :
    (interior (Set.range (fun x : I → ℂ => fun j : J =>
      ∑ t : S, x (a t j) * (x (b t j) * x (c t j))))).Nonempty := by
  classical
  let φ (x : I → ℂ) (j : J) := ∑ t : S, x (a t j) * (x (b t j) * x (c t j))
  let pr (i : I) : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let D : (I → ℂ) →L[ℂ] (J → ℂ) := ContinuousLinearMap.pi fun j =>
    ∑ t : S, (base (a t j) • (base (b t j) • pr (c t j) + base (c t j) • pr (b t j)) +
      (base (b t j) * base (c t j)) • pr (a t j))
  have hder : HasStrictFDerivAt φ D base := by
    apply hasStrictFDerivAt_pi.mpr
    intro j
    apply HasStrictFDerivAt.fun_sum
    intro t _
    exact (pr (a t j)).hasStrictFDerivAt.fun_mul
      ((pr (b t j)).hasStrictFDerivAt.fun_mul (pr (c t j)).hasStrictFDerivAt)
  have hsurj : Function.Surjective D := by
    intro y
    obtain ⟨z, hz⟩ := hspan y
    refine ⟨z, funext fun j => ?_⟩
    rw [hz j]
    simp only [D, ContinuousLinearMap.pi_apply, _root_.sum_apply,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul, pr,
      ContinuousLinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hN : Set.range φ ∈ 𝓝 (φ base) := by
    rw [← hder.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)]
    exact Filter.range_mem_map
  exact ⟨φ base, mem_interior_iff_mem_nhds.mpr hN⟩

lemma eval_holor_sum {ds : List ℕ} {r : ℕ} (u : Fin r → Holor ℂ ds) (j : HolorIndex ds) :
    (∑ i, u i) j = ∑ i, u i j :=
  Finset.sum_apply (M := fun _ : HolorIndex ds => ℂ) j Finset.univ (fun i x => u i x)

end CriticalReduction.Dominance

namespace CriticalReduction

open Dominance
open Arxiv.«0805.3777»

theorem upper_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let consIdx (n : ℕ) (ds : List ℕ) : HolorIndex (n :: ds) ≃ Fin n × HolorIndex ds := {
    toFun := fun
      | ⟨i :: is, h⟩ => (⟨i, (List.forall₂_cons.mp h).1⟩, ⟨is, (List.forall₂_cons.mp h).2⟩)
      | ⟨[], h⟩ => nomatch h
    invFun := fun q => ⟨q.1.val :: q.2.val, List.Forall₂.cons q.1.isLt q.2.property⟩
    left_inv := by
      rintro ⟨l, hl⟩
      cases l with
      | nil => cases hl
      | cons i is => rfl
    right_inv := by rintro ⟨⟨i, hi⟩, ⟨is, his⟩⟩; rfl }
  let nilIdx : HolorIndex [] ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨[], .nil⟩
    left_inv := by rintro ⟨l, hl⟩; cases hl; rfl
    right_inv := by intro q; cases q; rfl }
  let point (i : Fin a) (j : Fin b) (k : Fin c) : HolorIndex [a,b,c] :=
    ⟨[i.val,j.val,k.val], .cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩
  have triple (q : HolorIndex [a,b,c]) : ∃ i j k, q = point i j k := by
    obtain ⟨⟨i,q⟩,rfl⟩ := (consIdx a [b,c]).symm.surjective q
    obtain ⟨⟨j,q⟩,rfl⟩ := (consIdx b [c]).symm.surjective q
    obtain ⟨⟨k,q⟩,rfl⟩ := (consIdx c []).symm.surjective q
    obtain ⟨⟨⟩,rfl⟩ := nilIdx.symm.surjective q
    exact ⟨i,j,k,rfl⟩
  let _ : Finite (HolorIndex [a,b,c]) := Finite.of_surjective
    (fun q : Fin a × Fin b × Fin c => point q.1 q.2.1 q.2.2) (by
      intro q
      obtain ⟨i,j,k,rfl⟩ := triple q
      exact ⟨(i,j,k),rfl⟩)
  let _ : Fintype (HolorIndex [a,b,c]) := Fintype.ofFinite _
  let P := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let entry {n : ℕ} (q : HolorIndex [n]) : Fin n := (consIdx n [] q).1
  let first (t : Fin r) (q : HolorIndex [a,b,c]) : P :=
    (t, Sum.inl (entry (HolorIndex.take (ds₁ := [a]) (ds₂ := [b,c]) q)))
  let second (t : Fin r) (q : HolorIndex [a,b,c]) : P :=
    (t, Sum.inr (.inl (entry (HolorIndex.take (ds₁ := [b]) (ds₂ := [c])
      (HolorIndex.drop (ds₁ := [a]) (ds₂ := [b,c]) q)))))
  let third (t : Fin r) (q : HolorIndex [a,b,c]) : P :=
    (t, Sum.inr (.inr (entry (HolorIndex.drop (ds₁ := [b]) (ds₂ := [c])
      (HolorIndex.drop (ds₁ := [a]) (ds₂ := [b,c]) q)))))
  let pack (A : Fin r → Fin a → ℂ) (B : Fin r → Fin b → ℂ) (C : Fin r → Fin c → ℂ) (q : P) : ℂ :=
    q.2.elim (A q.1) (Sum.elim (B q.1) (C q.1))
  let φ (v : P → ℂ) (q : HolorIndex [a,b,c]) :=
    ∑ t : Fin r, v (first t q) * (v (second t q) * v (third t q))
  have hopen : (interior (Set.range φ)).Nonempty := by
    apply trilinear_image_has_interior first second third (pack x y z)
    intro Y
    obtain ⟨u,v,w,hw⟩ := hspan fun i j k => Y (point i j k)
    refine ⟨pack u v w, ?_⟩
    intro q
    obtain ⟨i,j,k,rfl⟩ := triple q
    exact hw i j k
  let F (q : HolorIndex [a,b,c]) : MvPolynomial P ℂ :=
    ∑ t : Fin r, MvPolynomial.X (first t q) *
      (MvPolynomial.X (second t q) * MvPolynomial.X (third t q))
  have he : (fun v : P → ℂ => fun q => MvPolynomial.eval v (F q)) = φ := by
    funext v q
    simp [F, φ]
  have hd := dense_image_interior_of_nonempty F (by rw [he]; exact hopen)
  rw [he] at hd
  refine ⟨interior (Set.range φ),isOpen_interior,hd,?_⟩
  intro T hT
  obtain ⟨v,rfl⟩ := interior_subset hT
  let fa (t : Fin r) (i : HolorIndex [a]) := v (t, Sum.inl (entry i))
  let fb (t : Fin r) (j : HolorIndex [b]) := v (t, Sum.inr (.inl (entry j)))
  let fc (t : Fin r) (k : HolorIndex [c]) := v (t, Sum.inr (.inr (entry k)))
  have hv : (φ v : Holor ℂ [a,b,c]) = ∑ t, Holor.mul (fa t) (Holor.mul (fb t) (fc t)) := by
    funext q
    rw [eval_holor_sum]
    rfl
  rw [hv]
  exact Nat.find_min' _ (tensor_sum_rank fa fb fc)

end CriticalReduction

namespace CriticalThreeNormals

abbrev Augmented (K : Type*) [Field K] (a b r m n : ℕ) : Prop :=
  ∃ x : Fin m→Fin a→K, ∃ y : Fin m→Fin b→K, ∃ z : Fin m→Fin n→K,
  ∃ x' : Fin (r-m)→Fin a→K, ∃ y' : Fin (r-m)→Fin b→K,
  ∀ T : Fin a→Fin b→Fin n→K, ∃ u : Fin m→Fin a→K, ∃ v : Fin m→Fin b→K,
    ∃ w : Fin m→Fin n→K, ∃ w' : Fin (r-m)→Fin n→K, ∀ i j k,
      T i j k=(∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))+
        ∑ s,x' s i*(y' s j*w' s k)

theorem lift_augmented {a b r m n p : ℕ} [Fact p.Prime] :
    Augmented (ZMod p) a b r m n → Augmented ℂ a b r m n := by
  rintro ⟨x,y,z,xe,ye,spanBase⟩
  let X : Fin m⊕Fin (r-m) → Fin a → ZMod p := Sum.elim x xe
  let Y : Fin m⊕Fin (r-m) → Fin b → ZMod p := Sum.elim y ye
  let Z : Fin m⊕Fin (r-m) → Fin n → ZMod p := Sum.elim z (fun _ _=>0)
  have full := CriticalHigher.PrimeTangent.lift_over ℂ X Y Z (by
    intro T
    obtain ⟨u,v,w,we,h⟩ := spanBase T
    refine ⟨Sum.elim u (fun _ _=>0),Sum.elim v (fun _ _=>0),Sum.elim w we,fun i j k => ?_⟩
    simpa only [X,Y,Z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,
      zero_add] using h i j k)
  refine ⟨fun t i=>(x t i).val,fun t j=>(y t j).val,fun t k=>(z t k).val,
    fun s i=>(xe s i).val,fun s j=>(ye s j).val,fun T=>?_⟩
  obtain ⟨u,v,w,h⟩ := full T
  refine ⟨fun t=>u (.inl t),fun t=>v (.inl t),fun t=>w (.inl t),fun s=>w (.inr s),fun i j k=>?_⟩
  simpa only [X,Y,Z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ZMod.val_zero,Nat.cast_zero,
    mul_zero,zero_add] using h i j k

end CriticalThreeNormals

namespace CriticalCyclicCharacter

theorem power_residue {K : Type*} [Field K] {r : ℕ} {ζ : K}
    (root : IsPrimitiveRoot ζ r) (n : ℕ) : ζ^(n%r)=ζ^n := by
  simpa only [root.eq_orderOf] using pow_mod_orderOf ζ n

theorem root_nonzero {K : Type*} [Field K] {r : ℕ} [NeZero r] {ζ : K}
    (root : IsPrimitiveRoot ζ r) : ζ≠0 := by
  intro z
  have eq := root.pow_eq_one
  rw [z,zero_pow (NeZero.ne r)] at eq
  exact zero_ne_one eq

theorem inverse_residue {K : Type*} [Field K] {r : ℕ} [NeZero r] {ζ : K}
    (root : IsPrimitiveRoot ζ r) (n : ℕ) : ζ^((r-n%r)%r)=(ζ^n)⁻¹ := by
  rw [power_residue root]
  have nz := pow_ne_zero n (root_nonzero root)
  apply mul_right_cancel₀ nz
  rw [inv_mul_cancel₀ nz]
  calc
    _ = ζ^(r-n%r)*ζ^(n%r) := by rw [power_residue root]
    _ = 1 := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne r))).le,root.pow_eq_one]

theorem character_on_zmod {K : Type*} [Field K] {r : ℕ} [NeZero r] {ζ : K}
    (root : IsPrimitiveRoot ζ r) :
    (∀ a b : ZMod r, ζ^(a+b).val=ζ^a.val*ζ^b.val) ∧
      (∀ a b : ZMod r,ζ^(a*b).val=ζ^(a.val*b.val)) ∧
      ∀ a : ZMod r,ζ^(-a).val=(ζ^a.val)⁻¹ := by
  have plus (a b : ZMod r) : ζ^(a+b).val=ζ^a.val*ζ^b.val := by
    rw [ZMod.val_add,power_residue root,pow_add]
  refine ⟨plus,fun a b => ?_,fun a => ?_⟩
  · rw [ZMod.val_mul,power_residue root]
  · have nz := pow_ne_zero a.val (root_nonzero root)
    apply mul_left_cancel₀ nz
    rw [← plus,add_neg_cancel,ZMod.val_zero,pow_zero,mul_inv_cancel₀ nz]

theorem character_separates {K : Type*} [Field K] {r : ℕ} {ζ : K}
    (root : IsPrimitiveRoot ζ r) (f : Fin r→K)
    (tests : ∀ t : Fin r,(∑ g : Fin r,ζ^(t.val*g.val)*f g)=0) : f=0 := by
  have distinct : Function.Injective (fun t : Fin r => ζ^t.val) :=
    fun i j e => Fin.ext (root.pow_inj i.isLt j.isLt e)
  exact Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero distinct
    (fun t => by simpa only [← pow_mul] using tests t)

theorem colour_character_iff {K E : Type*} [Field K] [Fintype E] {r : ℕ} {ζ : K}
    (root : IsPrimitiveRoot ζ r) (colour : E→Fin r) (f : E→K) :
    (∀ t : Fin r,(∑ e,ζ^(t.val*(colour e).val)*f e)=0) ↔
    ∀ g : Fin r,(∑ e,if colour e=g then f e else 0)=0 := by
  classical
  let fibre (g : Fin r) := ∑ e,if colour e=g then f e else 0
  have group (t : Fin r) : (∑ g : Fin r,ζ^(t.val*g.val)*fibre g)=
      ∑ e,ζ^(t.val*(colour e).val)*f e := by
    simp only [fibre,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_ite]
  constructor
  · intro h
    have z := character_separates root fibre (fun t => (group t).trans (h t))
    exact fun g => congrFun z g
  · intro h t
    rw [← group]
    exact Finset.sum_eq_zero (fun g _ => by rw [show fibre g=0 from h g,mul_zero])

theorem product_phase {K : Type*} [Field K] {r : ℕ} {ζ : K}
    (root : IsPrimitiveRoot ζ r) (t a b : ℕ) :
    ζ^(t*((a+b)%r))=ζ^(t*a)*ζ^(t*b) := by
  calc
    _ = (ζ^((a+b)%r))^t := by rw [← pow_mul,Nat.mul_comm]
    _ = (ζ^(a+b))^t := by rw [power_residue root]
    _ = _ := by rw [← pow_mul,Nat.add_mul,pow_add,Nat.mul_comm a t,Nat.mul_comm b t]

theorem packet_character_data {K A B : Type*} [Field K] [Fintype A] [Fintype B]
    {r : ℕ} [NeZero r] (ζ : K) (root : IsPrimitiveRoot ζ r) (α : A→ℕ) (β : B→ℕ) :
    let colour (e : A × B) : Fin r := ⟨(α e.1+β e.2)%r,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩
    let phase (t c : Fin r) := ζ^(t.val*c.val)
    let invPhase (t c : Fin r) := (phase t c)⁻¹
    let x (t : Fin r) (i : A) := ζ^(t.val*α i)
    let y (t : Fin r) (j : B) := ζ^(t.val*β j)
    (∀ t c,invPhase t c*phase t c=1) ∧
    (∀ t i j,phase t (colour (i,j))=x t i*y t j) ∧
    ∀ f : A × B→K,(∀ t,(∑ e,phase t (colour e)*f e)=0) ↔
      ∀ g,(∑ e,if colour e=g then f e else 0)=0 := by
  intro colour phase invPhase x y
  exact ⟨fun t c => inv_mul_cancel₀ (pow_ne_zero _ (root_nonzero root)),
    fun t i j => product_phase root t.val (α i) (β j), fun f => colour_character_iff root colour f⟩

theorem outer_iff_colour_sums {K A B : Type*} [Field K] [Fintype A] [Fintype B]
    {r : ℕ} [NeZero r] (ζ : K) (root : IsPrimitiveRoot ζ r) (α : A→ℕ) (β : B→ℕ) (f : A × B→K) :
    let colour (e : A × B) : Fin r := ⟨(α e.1+β e.2)%r,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩
    (∀ t : Fin r,(∑ e : A × B,(ζ^(t.val*α e.1)*ζ^(t.val*β e.2))*f e)=0) ↔
      ∀ g : Fin r,(∑ e,if colour e=g then f e else 0)=0 := by
  intro colour
  have eq (t : Fin r) (e : A × B) : ζ^(t.val*(colour e).val)=ζ^(t.val*α e.1)*ζ^(t.val*β e.2) :=
    product_phase root t.val (α e.1) (β e.2)
  simpa only [eq] using (colour_character_iff root colour f)

end CriticalCyclicCharacter

namespace CriticalOrbitChart

def entry {K E G D : Type*} [Ring K] [DecidableEq E]
    (pos : G ⊕ D ≃ E) (colour : E → G) (d : D) (e : E) : K :=
  (if pos (.inr d)=e then 1 else 0) -
  (if pos (.inl (colour (pos (.inr d))))=e then 1 else 0)

theorem at_free {K E G D : Type*} [Ring K] [DecidableEq E] [DecidableEq D]
    (pos : G ⊕ D ≃ E) (colour : E → G) (d j : D) :
    entry (K:=K) pos colour d (pos (.inr j))=if d=j then 1 else 0 := by
  simp [entry]

theorem at_pivot {K E G D : Type*} [Ring K] [DecidableEq E] [DecidableEq G]
    (pos : G ⊕ D ≃ E) (colour : E → G) (d : D) (g : G) :
    entry (K:=K) pos colour d (pos (.inl g))= -(if colour (pos (.inr d))=g then 1 else 0) := by
  simp [entry]

theorem recover {K E G D : Type*} [Ring K] [Fintype E] [Fintype G] [Fintype D]
    [DecidableEq E] [DecidableEq G] (pos : G ⊕ D ≃ E) (colour : E → G)
    (pivot : ∀ g,colour (pos (.inl g))=g) (f : E → K)
    (zero : ∀ g : G, (∑ e,if colour e=g then f e else 0)=0) (e : E) :
    f e=∑ d,entry (K:=K) pos colour d e*f (pos (.inr d)) := by
  classical
  obtain ⟨v,rfl⟩ := pos.surjective e
  cases v with
  | inr j =>
    simp only [at_free,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  | inl g =>
    have pivotSum := zero g
    rw [←pos.sum_comp (fun e => if colour e=g then f e else 0),Fintype.sum_sum_type] at pivotSum
    simp only [pivot,Finset.sum_ite_eq',Finset.mem_univ,if_true] at pivotSum
    simp only [at_pivot,neg_mul,ite_mul,one_mul,zero_mul,Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left pivotSum

theorem synthesis {K E G D : Type*} [Ring K] [Fintype E] [Fintype G] [Fintype D]
    [DecidableEq E] [DecidableEq G] (pos : G ⊕ D ≃ E) (colour : E → G)
    (pivot : ∀ g,colour (pos (.inl g))=g) (v : D → K) :
    (∀ g : G, (∑ e,if colour e=g then (∑ d,entry (K:=K) pos colour d e*v d) else 0)=0) ∧
    (∀ j : D,(∑ d,entry (K:=K) pos colour d (pos (.inr j))*v d)=v j) := by
  classical
  have free (j : D) : (∑ d,entry (K:=K) pos colour d (pos (.inr j))*v d)=v j := by
    simp [at_free]
  refine ⟨?_,free⟩
  intro g
  rw [←pos.sum_comp (fun e => if colour e=g then (∑ d,entry (K:=K) pos colour d e*v d) else 0),
    Fintype.sum_sum_type]
  simp only [pivot,Finset.sum_ite_eq',Finset.mem_univ,if_true,at_pivot,neg_mul,ite_mul,one_mul,
    zero_mul,Finset.sum_neg_distrib,free,neg_add_cancel]

end CriticalOrbitChart

namespace CriticalCyclicOrbit

theorem outer_iff_colours {K : Type*} [Field K] {a b r : ℕ}
    (colour : Fin a × Fin b → Fin r) (phase : Fin r → Fin r → K)
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K)
    (factor : ∀ t i j, phase t (colour (i,j))=x t i*y t j)
    (detector : ∀ f : Fin a × Fin b → K, (∀ t, (∑ ij,phase t (colour ij)*f ij)=0) ↔
      ∀ g, (∑ ij,if colour ij=g then f ij else 0)=0)
    (f : Fin a × Fin b → K) :
    (∀ t, (∑ ij : Fin a × Fin b,(x t ij.1*y t ij.2)*f ij)=0) ↔
      ∀ g, (∑ ij,if colour ij=g then f ij else 0)=0 := by
  have coeff (t : Fin r) (ij : Fin a × Fin b) : phase t (colour ij)=x t ij.1*y t ij.2 :=
    factor t ij.1 ij.2
  simpa only [coeff] using detector f

theorem identity_chart_of_arms {K : Type*} [Field K] {a b r D h : ℕ}
    (colour : Fin a × Fin b → Fin r) (B : Fin D → Fin a × Fin b → K)
    (free : Fin D → Fin a × Fin b) (N : Fin D → Fin h → K)
    (common : ∀ F : Fin a × Fin b → K, (∀ g, (∑ ij,if colour ij=g then F ij else 0)=0) →
      ∀ ij,F ij=∑ d,B d ij*F (free d))
    (identityChart : ∀ c : Fin D → K, (∀ i,(∑ d,(∑ j,B d (i,j))*c d)=0) →
      (∀ j,(∑ d,(∑ i,B d (i,j))*c d)=0) →
      ∃ v : Fin h → K, ∀ d,c d=∑ l,N d l*v l)
    (F : Fin a × Fin b → K) (fibres : ∀ g,(∑ ij,if colour ij=g then F ij else 0)=0)
    (row : ∀ i,(∑ j,F (i,j))=0) (col : ∀ j,(∑ i,F (i,j))=0) :
    ∃ v : Fin h → K, ∀ d,F (free d)=∑ l,N d l*v l := by
  let c (d : Fin D) := F (free d)
  have rep (ij : Fin a × Fin b) : (∑ d,B d ij*c d)=F ij := (common F fibres ij).symm
  apply identityChart c
  · intro i
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa only [rep] using row i
  · intro j
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa only [rep] using col j

section

variable {K : Type*} [Field K] {a b r D h : ℕ}
variable (colour : Fin a × Fin b → Fin r) (phase invPhase : Fin r → Fin r → K)
variable (x : Fin r → Fin a → K) (y : Fin r → Fin b → K)
variable (cancel : ∀ t g, invPhase t g*phase t g=1)
variable (factor : ∀ t i j, phase t (colour (i,j))=x t i*y t j)
variable (detector : ∀ f : Fin a × Fin b → K, (∀ t, (∑ ij,phase t (colour ij)*f ij)=0) ↔
  ∀ g,(∑ ij,if colour ij=g then f ij else 0)=0)
variable (B : Fin D → Fin a × Fin b → K) (free : Fin D → Fin a × Fin b) (N : Fin D → Fin h → K)
variable (common : ∀ F : Fin a × Fin b → K, (∀ g,(∑ ij,if colour ij=g then F ij else 0)=0) →
  ∀ ij,F ij=∑ d,B d ij*F (free d))
variable (identityChart : ∀ c : Fin D → K, (∀ i,(∑ d,(∑ j,B d (i,j))*c d)=0) →
  (∀ j,(∑ d,(∑ i,B d (i,j))*c d)=0) → ∃ v : Fin h → K, ∀ d,c d=∑ l,N d l*v l)

include cancel factor detector common identityChart in

theorem normal_expansion (t : Fin r) (F : Fin a × Fin b → K)
    (outer : ∀ s,(∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F ij)=0)
    (rows : ∀ i,(∑ j,y t j*F (i,j))=0) (cols : ∀ j,(∑ i,x t i*F (i,j))=0) :
    ∃ v : Fin h → K,
      (∀ d,F (free d)=∑ l,(invPhase t (colour (free d))*N d l)*v l) ∧
      ∀ ij,F ij=invPhase t (colour ij)*(∑ d,B d ij*(∑ l,N d l*v l)) := by
  let G (ij : Fin a × Fin b) := phase t (colour ij)*F ij
  have fibre := (outer_iff_colours colour phase x y factor detector F).mp outer
  have zeroColour (g : Fin r) : (∑ ij,if colour ij=g then G ij else 0)=0 := by
    calc
      _ = phase t g*(∑ ij,if colour ij=g then F ij else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij _
        by_cases eq : colour ij=g <;> simp [G,eq]
      _ = 0 := by rw [fibre,mul_zero]
  have zeroRow (i : Fin a) : (∑ j, G (i,j))=0 := by
    calc
      _ = x t i*(∑ j,y t j*F (i,j)) := by simp only [G,factor,Finset.mul_sum,mul_assoc]
      _ = 0 := by rw [rows,mul_zero]
  have zeroCol (j : Fin b) : (∑ i,G (i,j))=0 := by
    calc
      _ = y t j*(∑ i,x t i*F (i,j)) := by
        simp only [G,factor,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [cols,mul_zero]
  obtain ⟨v,read⟩ := identity_chart_of_arms colour B free N common identityChart G zeroColour zeroRow zeroCol
  have undo (ij : Fin a × Fin b) : F ij=invPhase t (colour ij)*G ij := by
    simp only [G,←mul_assoc,cancel,one_mul]
  refine ⟨v,?_,?_⟩
  · intro d
    calc
      _ = invPhase t (colour (free d))*G (free d) := undo _
      _ = _ := by rw [read d,Finset.mul_sum]; simp only [mul_assoc]
  · intro ij
    calc
      _ = invPhase t (colour ij)*G ij := undo ij
      _ = _ := by
        rw [common G zeroColour ij]
        simp only [read]

include cancel factor detector common identityChart in

theorem weighted_normals {M Q : Type*} [Fintype M] (mark : M → Fin r) (weight : Matrix Q M K)
    (weighted : Function.Injective (Matrix.of (fun (gd : Q × Fin D) (tl : M × Fin h) =>
      weight gd.1 tl.1*(invPhase (mark tl.1) (colour (free gd.2))*N gd.2 tl.2))).mulVec)
    (F : M → Fin a × Fin b → K)
    (outer : ∀ t s,(∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij)=0)
    (row : ∀ t i,(∑ j,y (mark t) j*F t (i,j))=0)
    (col : ∀ t j,(∑ i,x (mark t) i*F t (i,j))=0)
    (coupled : ∀ g,(∑ t,weight g t • F t)=0) : F=0 := by
  classical
  choose v values using fun t => normal_expansion colour phase invPhase x y cancel factor detector
    B free N common identityChart (mark t) (F t) (outer t) (row t) (col t)
  let V (tl : M × Fin h) := v tl.1 tl.2
  have null : V=0 := weighted (a₂:=0) (by
    rw [Matrix.mulVec_zero]
    funext ⟨g,d⟩
    change (∑ tl : M×Fin h,(weight g tl.1*(invPhase (mark tl.1) (colour (free d))*N d tl.2))*V tl)=0
    calc
      _ = ∑ t,weight g t*F t (free d) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        rw [(values t).1 d,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        change (weight g t*(invPhase (mark t) (colour (free d))*N d l))*v t l=_
        ring
      _ = 0 := by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
          congrFun (coupled g) (free d))
  have zero (t : M) (l : Fin h) : v t l=0 := congrFun null (t,l)
  funext t ij
  change F t ij=0
  rw [(values t).2 ij]
  simp only [zero,mul_zero,Finset.sum_const_zero]

end

end CriticalCyclicOrbit

namespace CriticalCyclicOrbit

section
variable {K : Type*} [Field K] {a b r D h : ℕ}
variable (colour : Fin a × Fin b → Fin r) (phase invPhase : Fin r → Fin r → K)
variable (x : Fin r → Fin a → K) (y : Fin r → Fin b → K)
variable (cancel : ∀ t g, invPhase t g*phase t g=1)
variable (factor : ∀ t i j, phase t (colour (i,j))=x t i*y t j)
variable (detector : ∀ f : Fin a × Fin b → K, (∀ t, (∑ ij,phase t (colour ij)*f ij)=0) ↔
  ∀ g,(∑ ij,if colour ij=g then f ij else 0)=0)
variable (B : Fin D → Fin a × Fin b → K) (free : Fin D → Fin a × Fin b) (N : Fin D → Fin h → K)
variable (common : ∀ F : Fin a × Fin b → K, (∀ g,(∑ ij,if colour ij=g then F ij else 0)=0) →
  ∀ ij,F ij=∑ d,B d ij*F (free d))
variable (identityChart : ∀ c : Fin D → K, (∀ i,(∑ d,(∑ j,B d (i,j))*c d)=0) →
  (∀ j,(∑ d,(∑ i,B d (i,j))*c d)=0) → ∃ v : Fin h → K, ∀ d,c d=∑ l,N d l*v l)

include cancel factor detector common identityChart in

theorem augmented_of_orbit_chart {m q : ℕ} (mark : Fin m ↪ Fin r) (weight : Matrix (Fin q) (Fin m) K)
    (weighted : Function.Injective (Matrix.of (fun (gd : Fin q × Fin D) (tl : Fin m × Fin h) =>
      weight gd.1 tl.1*(invPhase (mark tl.1) (colour (free gd.2))*N gd.2 tl.2))).mulVec) :
    CriticalThreeNormals.Augmented K a b r m (m-q) := by
  have take := CriticalThreeQuotient.augmented_of_relation_matrix mark x y weight
    (weighted_normals colour phase invPhase x y cancel factor detector B free N common identityChart mark weight weighted)
  dsimp only at take
  rw [Fintype.card_fin,Fintype.card_fin] at take
  obtain ⟨Z,f,span⟩ := take
  exact ⟨fun t => x (mark t),fun t => y (mark t),Z,fun s => x (f s),fun s => y (f s),span⟩

end

end CriticalCyclicOrbit

namespace CriticalCyclicOrbit

theorem arms_of_pivot_identity {K : Type*} [Field K] {a b r D h : ℕ}
    (pos : Fin r ⊕ Fin D ≃ Fin a × Fin b) (colour : Fin a × Fin b → Fin r)
    (pivot : ∀ g,colour (pos (.inl g))=g) (N : Fin D → Fin h → K)
    (cell : ∀ f : Fin a × Fin b → K, (∀ g,(∑ ij,if colour ij=g then f ij else 0)=0) →
      (∀ i,(∑ j,f (i,j))=0) → (∀ j,(∑ i,f (i,j))=0) →
      ∃ v : Fin h → K, ∀ d,f (pos (.inr d))=∑ l,N d l*v l) :
    let B := CriticalOrbitChart.entry (K:=K) pos colour
    ∀ c : Fin D → K, (∀ i,(∑ d,(∑ j,B d (i,j))*c d)=0) →
      (∀ j,(∑ d,(∑ i,B d (i,j))*c d)=0) →
      ∃ v : Fin h → K, ∀ d,c d=∑ l,N d l*v l := by
  intro B c row col
  let f (ij : Fin a × Fin b) := ∑ d,B d ij*c d
  obtain ⟨fibres,read⟩ := CriticalOrbitChart.synthesis pos colour pivot c
  have rowSum (i : Fin a) : (∑ j,f (i,j))=0 := by
    change (∑ j,∑ d,B d (i,j)*c d)=0
    rw [Finset.sum_comm]
    simpa only [Finset.sum_mul] using row i
  have colSum (j : Fin b) : (∑ i,f (i,j))=0 := by
    change (∑ i,∑ d,B d (i,j)*c d)=0
    rw [Finset.sum_comm]
    simpa only [Finset.sum_mul] using col j
  obtain ⟨v,good⟩ := cell f fibres rowSum colSum
  exact ⟨v,fun d => (read d).symm.trans (good d)⟩

theorem augmented_of_power_pivots {K : Type*} [Field K] {a b r m q D h : ℕ} [NeZero r]
    (ζ : K) (root : IsPrimitiveRoot ζ r) (α : Fin a → ℕ) (β : Fin b → ℕ)
    (pos : Fin r ⊕ Fin D ≃ Fin a × Fin b) (N : Fin D → Fin h → K) (mark : Fin m ↪ Fin r)
    (Q : Matrix (Fin q) (Fin m) K) :
    let colour (ij : Fin a × Fin b) : Fin r :=
      ⟨(α ij.1+β ij.2)%r,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩
    let B := CriticalOrbitChart.entry (K:=K) pos colour
    (∀ g,colour (pos (.inl g))=g) →
    (∀ c : Fin D → K, (∀ i,(∑ d,(∑ j,B d (i,j))*c d)=0) →
      (∀ j,(∑ d,(∑ i,B d (i,j))*c d)=0) →
      ∃ v : Fin h → K, ∀ d,c d=∑ l,N d l*v l) →
    Function.Injective (Matrix.of (fun (gd : Fin q × Fin D) (tl : Fin m × Fin h) =>
      Q gd.1 tl.1*((ζ^((mark tl.1).val*(colour (pos (.inr gd.2))).val))⁻¹*N gd.2 tl.2))).mulVec →
    CriticalThreeNormals.Augmented K a b r m (m-q) := by
  intro colour B pivot chart weighted
  let phase (t g : Fin r) := ζ^(t.val*g.val)
  let invPhase (t g : Fin r) := (phase t g)⁻¹
  let x (t : Fin r) (i : Fin a) := ζ^(t.val*α i)
  let y (t : Fin r) (j : Fin b) := ζ^(t.val*β j)
  let free (d : Fin D) := pos (.inr d)
  obtain ⟨cancel,factor,detector⟩ := CriticalCyclicCharacter.packet_character_data ζ root α β
  have common (f : Fin a × Fin b → K) (zero : ∀ g,(∑ ij,if colour ij=g then f ij else 0)=0)
      (ij : Fin a × Fin b) : f ij=∑ d,B d ij*f (free d) :=
    CriticalOrbitChart.recover pos colour pivot f zero ij
  exact augmented_of_orbit_chart colour phase invPhase x y cancel factor detector B free N common chart
    mark Q weighted

theorem complex_augmented_of_power_pivots {p a b r m q D h : ℕ} [Fact p.Prime] [NeZero r]
    (ζ : ZMod p) (root : IsPrimitiveRoot ζ r) (α : Fin a → ℕ) (β : Fin b → ℕ)
    (pos : Fin r ⊕ Fin D ≃ Fin a × Fin b) (N : Fin D → Fin h → ZMod p) (mark : Fin m ↪ Fin r)
    (Q : Matrix (Fin q) (Fin m) (ZMod p)) :
    let colour (ij : Fin a × Fin b) : Fin r :=
      ⟨(α ij.1+β ij.2)%r,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩
    let B := CriticalOrbitChart.entry (K:=(ZMod p)) pos colour
    (∀ g,colour (pos (.inl g))=g) →
    (∀ c : Fin D → ZMod p, (∀ i,(∑ d,(∑ j,B d (i,j))*c d)=0) →
      (∀ j,(∑ d,(∑ i,B d (i,j))*c d)=0) →
      ∃ v : Fin h → ZMod p, ∀ d,c d=∑ l,N d l*v l) →
    Function.Injective (Matrix.of (fun (gd : Fin q × Fin D) (tl : Fin m × Fin h) =>
      Q gd.1 tl.1*((ζ^((mark tl.1).val*(colour (pos (.inr gd.2))).val))⁻¹*N gd.2 tl.2))).mulVec →
    CriticalThreeNormals.Augmented ℂ a b r m (m-q) := by
  intro colour B pivot chart weighted
  exact CriticalThreeNormals.lift_augmented
    (augmented_of_power_pivots ζ root α β pos N mark Q pivot chart weighted)

end CriticalCyclicOrbit

end

section

namespace CriticalHigher.Blocks

open MvPolynomial

theorem common_surjective {G V : Type*} [Fintype G] {I J : G → Type*}
    [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (M : ∀ g, Matrix (I g) (J g) (MvPolynomial V ℂ))
    (each : ∀ g, ∃ v : V → ℂ, Function.Surjective ((M g).map (eval v)).mulVec) :
    ∃ p : V → ℂ, ∀ g, Function.Surjective ((M g).map (eval p)).mulVec := by
  classical
  choose v good using each
  choose B inverse using fun g => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (good g)
  let P (g : G) := (B g).map (C : ℂ →+* MvPolynomial V ℂ)
  let Q (g : G) := (M g*P g).det
  have spec (g : G) (u : V → ℂ) :
      eval u (Q g) = ((M g).map (eval u)*B g).det := by
    have constant : (P g).map (eval u)=B g := by ext; simp [P,Matrix.map_apply]
    change eval u (M g*P g).det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,constant]
  have nz (g : G) : Q g≠0 := by
    intro zero
    have atPoint := spec g (v g)
    rw [zero,map_zero,inverse g,Matrix.det_one] at atPoint
    exact zero_ne_one atPoint
  have allnz : (∏ g,Q g)≠0 := Finset.prod_ne_zero_iff.mpr fun g _ => nz g
  obtain ⟨p,hp⟩ : ∃ p : V → ℂ, eval p (∏ g,Q g)≠0 := by
    by_contra! vanish
    exact allnz (MvPolynomial.funext fun q => by rw [vanish q,map_zero])
  have eachnz : (∏ g,eval p (Q g))≠0 := by simpa only [map_prod] using hp
  refine ⟨p,fun g => ?_⟩
  have hdet := Finset.prod_ne_zero_iff.mp eachnz g (Finset.mem_univ g)
  rw [spec] at hdet
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro t
  obtain ⟨s,hs⟩ := onto t
  exact ⟨(B g).mulVec s,(Matrix.mulVec_mulVec _ _ _).trans hs⟩

end CriticalHigher.Blocks

namespace CriticalHigher.Blocks

private theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
      T i j k = ∑ t, ((if active t then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
        X t i*(Y t j*w t k)) := by
  obtain ⟨x,y,z,x',y',hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,w',cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0,fun p => (e.symm p).elim v 0,fun p => (e.symm p).elim w w',?_⟩
  intro i j k
  rw [cover i j k,← e.sum_comp,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X,Y,Z,Equiv.symm_apply_apply,Sum.elim_inl,if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X,Y,Z]

end CriticalHigher.Blocks

namespace CriticalHigher.Blocks

open MvPolynomial

theorem different_common_tangents {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [∀ g,Fintype (C g)] [DecidableEq G]
    (label : P → Option G) :
    let D (g : G) (x : P→A→ℂ) (y : P→B→ℂ) (z : P→C g→ℂ) :=
      ∀ T : A→B→C g→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ, ∃ w : P→C g→ℂ, ∀ i j k,
        T i j k=∑ t, ((if label t=some g then u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)
          +x t i*(y t j*w t k))
    (∀ g,∃ x y z,D g x y z) → ∃ x y, ∃ z : ∀ g,P→C g→ℂ, ∀ g,D g x y (z g) := by
  classical
  intro D each
  let V := (P×A) ⊕ (P×B) ⊕ ((g : G) × (P×C g))
  let J (g : G) := P × (A ⊕ B ⊕ C g)
  let M (g : G) : Matrix ((A×B)×C g) (J g) (MvPolynomial V ℂ) := fun row col => col.2.elim
    (fun i => if label col.1=some g ∧ i=row.1.1 then
      X (.inr (.inl (col.1,row.1.2)))*X (.inr (.inr ⟨g,col.1,row.2⟩)) else 0)
    (Sum.elim (fun j => if label col.1=some g ∧ j=row.1.2 then
      X (.inl (col.1,row.1.1))*X (.inr (.inr ⟨g,col.1,row.2⟩)) else 0)
      (fun k => if k=row.2 then X (.inl (col.1,row.1.1))*X (.inr (.inl (col.1,row.1.2))) else 0))
  let x (p : V → ℂ) (t : P) (i : A) := p (.inl (t,i))
  let y (p : V → ℂ) (t : P) (j : B) := p (.inr (.inl (t,j)))
  let z (p : V → ℂ) (g : G) (t : P) (k : C g) := p (.inr (.inr ⟨g,t,k⟩))
  have action (g : G) (p : V→ℂ) (q : J g→ℂ) (i : A) (j : B) (k : C g) :
      ((M g).map (eval p)).mulVec q ((i,j),k)=∑ t,
        ((if label t=some g then q (t,.inl i)*(y p t j*z p g t k)+
           x p t i*(q (t,.inr (.inl j))*z p g t k) else 0)+
           x p t i*(y p t j*q (t,.inr (.inr k)))) := by
    change (∑ s : J g, eval p (M g ((i,j),k) s)*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    by_cases hit : label t=some g <;> simp [M,hit,x,y,z,apply_ite,ite_mul,Finset.sum_ite_eq'] <;> ring
  have full (g : G) : ∃ p : V→ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨X₀,Y₀,Z₀,good⟩ := each g
    let Zs : ∀ g,P→C g→ℂ := Function.update (fun _ _ _ => 0) g Z₀
    let p : V→ℂ := Sum.elim (fun t => X₀ t.1 t.2)
      (Sum.elim (fun t => Y₀ t.1 t.2) (fun t => Zs t.1 t.2.1 t.2.2))
    have back (t : P) (k : C g) : z p g t k=Z₀ t k := by simp [z,p,Zs]
    refine ⟨p,?_⟩
    intro T
    obtain ⟨u,v,w,repr⟩ := good fun i j k => T ((i,j),k)
    let q : J g→ℂ := fun s => s.2.elim (u s.1) (Sum.elim (v s.1) (w s.1))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    rw [action]
    simpa only [back,q,x,y,p,Sum.elim_inl,Sum.elim_inr] using (repr i j k).symm
  obtain ⟨p,onto⟩ := common_surjective M full
  refine ⟨x p,y p,z p,?_⟩
  intro g T
  obtain ⟨q,hq⟩ := onto g fun row => T row.1.1 row.1.2 row.2
  exact ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),
    fun i j k => (congrFun hq ((i,j),k)).symm.trans (action g p q i j k)⟩

theorem spans_of_different_blocks {A B P G : Type*} {C : G→Type*} [Fintype A] [Fintype B]
    [Fintype P] [Fintype G] [∀ g,Fintype (C g)] [DecidableEq G] (label : P→Option G)
    (one : ∀ g, ∃ x : P→A→ℂ, ∃ y : P→B→ℂ, ∃ z : P→C g→ℂ,
      ∀ T : A→B→C g→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ, ∃ w : P→C g→ℂ, ∀ i j k,
        T i j k=∑ t,((if label t=some g then u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)+
          x t i*(y t j*w t k))) :
    ∃ x : P→A→ℂ, ∃ y : P→B→ℂ, ∃ Z : P→((g : G) × C g)→ℂ,
      ∀ T : A→B→((g : G) × C g)→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ,
        ∃ w : P→((g : G) × C g)→ℂ, ∀ i j k,
          T i j k=∑ t,(u t i*(y t j*Z t k)+x t i*(v t j*Z t k)+x t i*(y t j*w t k)) := by
  classical
  obtain ⟨x,y,z,good⟩ := different_common_tangents label one
  let Z (t : P) (p : (g : G) × C g) := if label t=some p.1 then z p.1 t p.2 else 0
  refine ⟨x,y,Z,?_⟩
  intro T
  choose U V W repr using fun g => good g fun i j k => T i j ⟨g,k⟩
  refine ⟨fun t => (label t).elim 0 (fun g => U g t),fun t => (label t).elim 0 (fun g => V g t),
    fun t k => W k.1 t k.2,?_⟩
  rintro i j ⟨g,k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  by_cases hit : label t=some g <;> simp [Z,hit]

end CriticalHigher.Blocks

namespace CriticalHigher.Blocks

private theorem block_complement_fin {P : Type*} [Fintype P] (m r : ℕ)
    (points : Fintype.card P=r) (f : Fin m → P) (inj : Function.Injective f) :
    ∃ e : (Fin m ⊕ Fin (r-m)) ≃ P, ∀ j, e (.inl j)=f j := by
  classical
  let first := Equiv.ofInjective f inj
  have count : Fintype.card {p : P // p∈Set.range f}=m := by
    rw [← Fintype.card_congr first,Fintype.card_fin]
  let last : {p : P // p∉Set.range f} ≃ Fin (r-m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,count,points])
  exact ⟨(Equiv.sumCongr first last.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f)),fun _ => rfl⟩

theorem different_block_tangent (a b g r : ℕ) (width mark : Fin g → ℕ)
    (slots : (∑ q, mark q) ≤ r)
    (each : ∀ q : Fin g,
      ∃ x : Fin (mark q) → Fin a → ℂ, ∃ y : Fin (mark q) → Fin b → ℂ, ∃ z : Fin (mark q) → Fin (width q) → ℂ,
      ∃ x' : Fin (r-mark q) → Fin a → ℂ, ∃ y' : Fin (r-mark q) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin (width q) → ℂ, ∃ u : Fin (mark q) → Fin a → ℂ, ∃ v : Fin (mark q) → Fin b → ℂ,
      ∃ w : Fin (mark q) → Fin (width q) → ℂ, ∃ w' : Fin (r-mark q) → Fin (width q) → ℂ, ∀ i j k,
        T i j k=(∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin (∑ q, width q) → ℂ,
      ∀ T : Fin a → Fin b → Fin (∑ q, width q) → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin (∑ q, width q) → ℂ, ∀ i j k,
        T i j k=∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) := by
  classical
  let P := (Σ q : Fin g, Fin (mark q)) ⊕ Fin (r-∑ q,mark q)
  let label : P → Option (Fin g) := Sum.elim (fun p => some p.1) (fun _ => none)
  have size : Fintype.card P=r := by
    simp only [P,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    omega
  have localPoint (q : Fin g) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin (width q) → ℂ,
      ∀ T : Fin a → Fin b → Fin (width q) → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ,
      ∃ w : P → Fin (width q) → ℂ, ∀ i j k,
        T i j k=∑ t, ((if label t=some q then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
          X t i*(Y t j*w t k)) := by
    let f : Fin (mark q) → P := fun j => .inl ⟨q,j⟩
    have inject : Function.Injective f := by
      intro u v eq
      have pair : (⟨q,u⟩ : Σ i : Fin g, Fin (mark i)) = ⟨q,v⟩ := Sum.inl.inj eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp pair).2
    obtain ⟨e,marked⟩ := block_complement_fin (mark q) r size f inject
    apply restricted_tangent_of_split (fun s => label s=some q) e _ (each q)
    intro j
    rw [marked]
    rfl
  obtain ⟨x,y,z,hit⟩ := spans_of_different_blocks (C:=fun q => Fin (width q)) label localPoint
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq size
  let coords : (Σ q : Fin g, Fin (width q)) ≃ Fin (∑ q,width q) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t => x (points.symm t),fun t => y (points.symm t),
    fun t k => z (points.symm t) (coords.symm k),?_⟩
  intro T
  obtain ⟨u,v,w,cover⟩ := hit fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t),fun t => v (points.symm t),
    fun t k => w (points.symm t) (coords.symm k),?_⟩
  intro i j k
  have eq := cover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at eq
  rw [eq,←points.sum_comp]
  simp only [Equiv.symm_apply_apply]

end CriticalHigher.Blocks

end

section

namespace CriticalFourNormals.High

open Arxiv.«0805.3777»

theorem rank_of_witness {a b n r : ℕ} (positive : 0<r) (cost : (a+b+n-2)*(r-1)<a*b*n)
    (witness : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
      ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin n → ℂ, ∀ i j k,T i j k=∑ t,
          (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) :
    Arxiv.«0805.3777».IsGenericRank [a,b,n] r := by
  classical
  obtain ⟨U,hu,hU,upper⟩ := CriticalReduction.upper_of_witness witness
  let C := closure {T : Holor ℂ [a,b,n] | T.cprank≤r-1}
  have lower : Dense Cᶜ := interior_eq_empty_iff_dense_compl.mp
    (CriticalReduction.lower_of_count a b n (r-1) cost)
  refine ⟨U ∩ Cᶜ,hu.inter isClosed_closure.isOpen_compl,hU.inter_of_isOpen_left lower hu,?_⟩
  intro T ht
  have hi := upper T ht.1
  have lo : ¬T.cprank≤r-1 := fun z => ht.2 (subset_closure z)
  change T.cprank=r
  omega

end CriticalFourNormals.High

end

section

namespace CriticalCyclicQuotient

def residual {K I D W S : Type*} [Fintype D] [Semiring K]
    (L : Matrix W D K) (H : I → Matrix D S K) : Matrix (I × W) S K :=
  Matrix.of (fun row j => (L * H row.1) row.2 j)

theorem residual_zero {K I D W J S : Type*} [Field K] [Fintype D] [Fintype J] [Fintype S]
    (U : Matrix D J K) (L : Matrix W D K) (H : I → Matrix D S K)
    (ordinary : Function.Injective U.mulVec) (annihilate : L*U=0)
    (shared : Function.Injective (residual L H).mulVec)
    (v : I → J → K) (w : S → K) (eq : ∀ i,U.mulVec (v i)+(H i).mulVec w=0) :
    v=0 ∧ w=0 := by
  have kill (i : I) : (L*H i).mulVec w=0 := by
    have step := congrArg L.mulVec (eq i)
    simpa only [Matrix.mulVec_add,Matrix.mulVec_mulVec,annihilate,Matrix.zero_mulVec,zero_add,
      Matrix.mulVec_zero] using step
  have common : (residual L H).mulVec w=0 := by
    funext ⟨i,k⟩
    exact congrFun (kill i) k
  have zero := shared (common.trans (Matrix.mulVec_zero _).symm)
  refine ⟨funext (fun i => ordinary ?_),zero⟩
  simpa only [zero,Pi.zero_apply,Matrix.mulVec_zero,add_zero] using eq i

theorem injective_of_left {K D J : Type*} [Fintype D] [Fintype J] [DecidableEq J] [Field K]
    (U : Matrix D J K) (A : Matrix J D K) (left : A*U=1) : Function.Injective U.mulVec := by
  intro x y same
  have test := congrArg A.mulVec same
  simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using test

theorem packet_action {K I P T V D H : Type*} [Field K]
    [Fintype I] [Fintype P] [Fintype T] [Fintype V] [Fintype H] [DecidableEq I]
    (e : (I × T ⊕ V) ≃ P) (Q : Matrix I P K) (E : P → Matrix D H K)
    (pivots : ∀ i g t,Q i (e (.inl (g,t)))=if g=i then 1 else 0)
    (coeff : P × H → K) (i : I) (d : D) :
    (Matrix.of (fun (w : I × D) (tl : P × H) => Q w.1 tl.1*E tl.1 w.2 tl.2)).mulVec coeff (i,d) =
      (∑ t : T,∑ l : H,E (e (.inl (i,t))) d l * coeff (e (.inl (i,t)),l)) +
      (∑ s : V,∑ l : H,Q i (e (.inr s))*E (e (.inr s)) d l*coeff (e (.inr s),l)) := by
  change (∑ x : P × H,Q i x.1 * E x.1 d x.2 * coeff x)=_
  rw [Fintype.sum_prod_type,← e.sum_comp (fun t => ∑ l,Q i t*E t d l*coeff (t,l)),
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  rw [Fintype.sum_eq_single i]
  · simp only [pivots,if_true,one_mul]
  · intro g ne
    simp only [pivots,if_neg ne,zero_mul,Finset.sum_const_zero]

theorem packet_injective {K I P T V D W H : Type*} [Field K]
    [Fintype I] [Fintype P] [Fintype T] [Fintype V] [Fintype D] [Fintype H] [DecidableEq I]
    (e : (I × T ⊕ V) ≃ P) (Q : Matrix I P K) (E : P → Matrix D H K)
    (pivots : ∀ i g t,Q i (e (.inl (g,t)))=if g=i then 1 else 0)
    (scale : I → D → K) (U : Matrix D (T × H) K) (L : Matrix W D K)
    (C : I → Matrix D (V × H) K)
    (exclusive : ∀ i d t l,scale i d*E (e (.inl (i,t))) d l=U d (t,l))
    (weighted : ∀ i d s l,scale i d*(Q i (e (.inr s))*E (e (.inr s)) d l)=C i d (s,l))
    (injU : Function.Injective U.mulVec) (annihilate : L*U=0)
    (injC : Function.Injective (residual L C).mulVec) :
    Function.Injective (Matrix.of (fun (w : I × D) (tl : P × H) => Q w.1 tl.1*E tl.1 w.2 tl.2)).mulVec := by
  classical
  change Function.Injective (Matrix.of _).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro coeff hz
  let v (i : I) (p : T × H) := coeff (e (.inl (i,p.1)),p.2)
  let w (p : V × H) := coeff (e (.inr p.1),p.2)
  have eq (i : I) : U.mulVec (v i)+(C i).mulVec w=0 := by
    funext d
    have unscaled := (packet_action e Q E pivots coeff i d).symm.trans (congrFun hz (i,d))
    have step := congrArg (fun k : K => scale i d*k) unscaled
    change (∑ p : T × H,U d p*v i p)+(∑ p : V × H,C i d p*w p)=0
    simp only [Fintype.sum_prod_type,v,w]
    simpa only [Pi.zero_apply,mul_zero,mul_add,Finset.mul_sum,← mul_assoc,exclusive,weighted] using step
  obtain ⟨privateZero,sharedZero⟩ := residual_zero U L C injU annihilate injC v w eq
  funext ⟨p,l⟩
  obtain ⟨s,rfl⟩ := e.surjective p
  rcases s with ⟨i,t⟩|s
  · exact congrFun (congrFun privateZero i) (t,l)
  · exact congrFun sharedZero (s,l)

end CriticalCyclicQuotient

namespace CriticalCyclicQuotient

def packetLabel {q m v : ℕ} : (Fin q × Fin m ⊕ Fin v) ≃ Fin (q*m+v) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

theorem exclusive_val {q m v : ℕ} (g : Fin q) (t : Fin m) :
    (packetLabel (v:=v) (.inl (g,t))).val = g.val*m+t.val := by
  change t.val+m*g.val=g.val*m+t.val
  ac_rfl

theorem shared_val {q m v : ℕ} (s : Fin v) :
    (packetLabel (q:=q) (m:=m) (.inr s)).val = q*m+s.val := rfl

def weights {K : Type*} [Zero K] [One K] {q m v : ℕ} (β : Matrix (Fin q) (Fin v) K) :
    Matrix (Fin q) (Fin (q*m+v)) K := fun i t =>
  (packetLabel.symm t).elim (fun w => if w.1=i then 1 else 0) (β i)

theorem weights_exclusive {K : Type*} [Zero K] [One K] {q m v : ℕ} (β : Matrix (Fin q) (Fin v) K)
    (i g : Fin q) (t : Fin m) : weights β i (packetLabel (.inl (g,t)))=if g=i then 1 else 0 := by
  simp only [weights,Equiv.symm_apply_apply,Sum.elim_inl]

theorem weights_shared {K : Type*} [Zero K] [One K] {q m v : ℕ} (β : Matrix (Fin q) (Fin v) K)
    (i : Fin q) (s : Fin v) : weights (m:=m) β i (packetLabel (.inr s))=β i s := by
  simp only [weights,Equiv.symm_apply_apply,Sum.elim_inr]

theorem weights_surjective {K : Type*} [Field K] {q m v : ℕ} (hm : 0 < m)
    (β : Matrix (Fin q) (Fin v) K) : Function.Surjective (weights (m:=m) β).mulVec := by
  classical
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  let pivot (g : Fin q) : Fin (q*m+v) := packetLabel (.inl (g,⟨0,hm⟩))
  refine ⟨Matrix.of (fun t g => if t=pivot g then 1 else 0),?_⟩
  ext i g
  simp [Matrix.mul_apply,mul_ite,pivot,weights_exclusive,Matrix.one_apply,eq_comm]

def ordinary {K D H : Type*} [Field K] (ζ : K) (color : D → ℕ) (N : Matrix D H K) (m : ℕ) :
    Matrix D (Fin m × H) K := Matrix.of (fun d tl => (ζ^(tl.1.val*color d))⁻¹*N d tl.2)

def sharedColumns {K D H G V : Type*} [Field K] (ζ : K) (color : D → ℕ) (N : Matrix D H K)
    (start : G → ℕ) (shared : V → ℕ) (β : Matrix G V K) (g : G) : Matrix D (V × H) K :=
  Matrix.of (fun d sl => ζ^(start g*color d)*(β g sl.1*((ζ^(shared sl.1*color d))⁻¹*N d sl.2)))

theorem cancel_translation {K : Type*} [Field K] (ζ : K) (nz : ζ≠0) (s t c : ℕ) (v : K) :
    ζ^(s*c)*((ζ^((s+t)*c))⁻¹*v)=(ζ^(t*c))⁻¹*v := by
  rw [Nat.add_mul,pow_add,mul_inv_rev]
  calc
    _ = (ζ^(s*c)*(ζ^(s*c))⁻¹)*((ζ^(t*c))⁻¹*v) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ nz),one_mul]

theorem cyclic_packet_injective {K D H W : Type*} [Field K] [Fintype D] [Fintype H]
    {r q m v : ℕ} (ζ : K) (nz : ζ≠0) (color : D → ℕ) (N : Matrix D H K)
    (mark : Fin (q*m+v) → Fin r) (start : Fin q → ℕ) (shared : Fin v → ℕ)
    (β : Matrix (Fin q) (Fin v) K) (L : Matrix W D K)
    (tag_exclusive : ∀ g t, (mark (packetLabel (v:=v) (.inl (g,t)))).val=start g+t.val)
    (tag_shared : ∀ s, (mark (packetLabel (q:=q) (m:=m) (.inr s))).val=shared s)
    (ordinary_injective : Function.Injective (ordinary ζ color N m).mulVec)
    (annihilate : L*ordinary ζ color N m=0)
    (small : Function.Injective (residual L (sharedColumns ζ color N start shared β)).mulVec) :
    Function.Injective (Matrix.of (fun (gd : Fin q × D) (tl : Fin (q*m+v) × H) =>
      weights β gd.1 tl.1*((ζ^((mark tl.1).val*color gd.2))⁻¹*N gd.2 tl.2))).mulVec := by
  let E (p : Fin (q*m+v)) (d : D) (l : H) := (ζ^((mark p).val*color d))⁻¹*N d l
  apply packet_injective packetLabel (weights β) E (weights_exclusive β)
    (fun g d => ζ^(start g*color d)) (ordinary ζ color N m) L (sharedColumns ζ color N start shared β)
  · intro g d t l
    simpa only [E,tag_exclusive,ordinary,Matrix.of_apply] using cancel_translation ζ nz (start g) t.val (color d) (N d l)
  · intro g d s l
    simp only [E,weights_shared,tag_shared,sharedColumns,Matrix.of_apply]
  · exact ordinary_injective
  · exact annihilate
  · exact small

end CriticalCyclicQuotient

namespace CriticalCyclicQuotient

def globalWeights {K : Type*} [Zero K] [One K] {q m v r : ℕ} (size : q*m+v=r)
    (β : Matrix (Fin q) (Fin v) K) : Matrix (Fin q) (Fin r) K :=
  fun g t => weights (m:=m) β g (Fin.cast size.symm t)

theorem global_weights_surjective {K : Type*} [Field K] {q m v r : ℕ} (size : q*m+v=r) (hm : 0 < m)
    (β : Matrix (Fin q) (Fin v) K) : Function.Surjective (globalWeights size β).mulVec := by
  subst r
  exact weights_surjective hm β

theorem global_kernel_dimension {K : Type*} [Field K] {q m v r n : ℕ} (size : q*m+v=r)
    (width : n=r-q) (hm : 0 < m) (β : Matrix (Fin q) (Fin v) K) :
    Module.finrank K (LinearMap.ker (globalWeights size β).mulVecLin)=n := by
  have onto := global_weights_surjective size hm β
  have full := LinearMap.range_eq_top.mpr
    (show Function.Surjective (globalWeights size β).mulVecLin from onto)
  have dimensions := (globalWeights size β).mulVecLin.finrank_range_add_finrank_ker
  rw [full,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,Fintype.card_fin] at dimensions
  omega

theorem residual_entry {K G D W H V : Type*} [Field K] [Fintype D]
    (ζ : K) (color : D → ℕ) (N : Matrix D H K) (start : G → ℕ) (shared : V → ℕ)
    (β : Matrix G V K) (L : Matrix W D K) (g : G) (k : W) (s : V) (l : H) :
    residual L (sharedColumns ζ color N start shared β) (g,k) (s,l) =
      ∑ d,(L k d*ζ^(start g*color d))*(β g s*((ζ^(shared s*color d))⁻¹*N d l)) := by
  simp only [residual,sharedColumns,Matrix.of_apply,Matrix.mul_apply,mul_assoc]

theorem global_cyclic_packet_injective {K D H W : Type*} [Field K] [Fintype D] [Fintype H]
    {q m v r : ℕ} (size : q*m+v=r) (ζ : K) (nz : ζ≠0) (color : D → ℕ)
    (N : Matrix D H K) (β : Matrix (Fin q) (Fin v) K) (L : Matrix W D K)
    (ordinary_injective : Function.Injective (ordinary ζ color N m).mulVec)
    (annihilate : L*ordinary ζ color N m=0)
    (small : Function.Injective (residual L (sharedColumns ζ color N
      (fun g : Fin q => g.val*m) (fun s : Fin v => q*m+s.val) β)).mulVec) :
    Function.Injective (Matrix.of (fun (gd : Fin q × D) (tl : Fin r × H) =>
      globalWeights size β gd.1 tl.1*((ζ^(tl.1.val*color gd.2))⁻¹*N gd.2 tl.2))).mulVec := by
  subst r
  exact cyclic_packet_injective ζ nz color N id (fun g : Fin q => g.val*m)
    (fun s : Fin v => q*m+s.val) β L exclusive_val shared_val ordinary_injective annihilate small

theorem global_of_left_inverses {K D H W : Type*} [Field K] [Fintype D] [Fintype H] [Fintype W]
    [DecidableEq H] {q m v r : ℕ} (size : q*m+v=r) (ζ : K) (nz : ζ≠0) (color : D → ℕ)
    (N : Matrix D H K) (β : Matrix (Fin q) (Fin v) K) (L : Matrix W D K)
    (A : Matrix (Fin m × H) D K) (B : Matrix (Fin v × H) (Fin q × W) K)
    (ordinary_left : A*ordinary ζ color N m=1) (annihilate : L*ordinary ζ color N m=0)
    (residual_left : B*residual L (sharedColumns ζ color N
      (fun g : Fin q => g.val*m) (fun s : Fin v => q*m+s.val) β)=1) :
    Function.Injective (Matrix.of (fun (gd : Fin q × D) (tl : Fin r × H) =>
      globalWeights size β gd.1 tl.1*((ζ^(tl.1.val*color gd.2))⁻¹*N gd.2 tl.2))).mulVec := by
  exact global_cyclic_packet_injective size ζ nz color N β L
    (injective_of_left _ A ordinary_left) annihilate (injective_of_left _ B residual_left)

end CriticalCyclicQuotient

namespace CriticalCyclicQuotient

def privatePivot {q m v : ℕ} (hm : 0 < m) (g : Fin q) : Fin (q*m+v) :=
  packetLabel (.inl (g,⟨0,hm⟩))

theorem private_pivots {K : Type*} [Zero K] [One K] {q m v : ℕ} (hm : 0 < m)
    (β : Matrix (Fin q) (Fin v) K) (i j : Fin q) :
    weights β i (privatePivot hm j)=if i=j then 1 else 0 := by
  simpa only [privatePivot,eq_comm] using (weights_exclusive β i j (⟨0,hm⟩ : Fin m))

def globalPivot {q m v r : ℕ} (size : q*m+v=r) (hm : 0 < m) (g : Fin q) : Fin r :=
  Fin.cast size (privatePivot hm g)

theorem global_pivots {K : Type*} [Zero K] [One K] {q m v r : ℕ} (size : q*m+v=r) (hm : 0 < m)
    (β : Matrix (Fin q) (Fin v) K) (i j : Fin q) :
    globalWeights size β i (globalPivot size hm j)=if i=j then 1 else 0 := by
  subst r
  exact private_pivots hm β i j

theorem global_pivot_val {q m v r : ℕ} (size : q*m+v=r) (hm : 0 < m) (g : Fin q) :
    (globalPivot size hm g).val=g.val*m := by
  subst r
  exact (exclusive_val (v:=v) g (⟨0,hm⟩ : Fin m)).trans (Nat.add_zero _)

end CriticalCyclicQuotient

end

section

namespace CriticalCyclicPacked

def digitB (bits w j : ℕ) : ℕ := (w >>> (bits*j))%(2^bits)
end CriticalCyclicPacked

end

section

namespace CriticalCyclicPacked.OrbitWords
def flat {u k : ℕ} (i : Fin u × Fin k) : ℕ := i.1.val*k+i.2.val

private theorem flat_eq {u k : ℕ} (i : Fin u × Fin k) : flat i=(finProdFinEquiv i).val := by
  change i.1.val*k+i.2.val=i.2.val+k*i.1.val
  ac_rfl

theorem flat_inj {u k : ℕ} {a b : Fin u × Fin k} : flat a=flat b ↔ a=b := by
  rw [flat_eq,flat_eq,← Fin.ext_iff]
  exact finProdFinEquiv.injective.eq_iff

theorem flat_lt {u k : ℕ} (i : Fin u × Fin k) : flat i<u*k := by rw [flat_eq];exact (finProdFinEquiv i).isLt

theorem flat_div {u k : ℕ} (i : Fin u × Fin k) : flat i/k=i.1.val := by
  have hk : 0<k := Nat.zero_lt_of_lt i.2.isLt
  change (i.1.val*k+i.2.val)/k=i.1.val
  rw [Nat.mul_comm i.1.val k,Nat.mul_add_div hk,Nat.div_eq_of_lt i.2.isLt,Nat.add_zero]

theorem flat_mod {u k : ℕ} (i : Fin u × Fin k) : flat i%k=i.2.val := by
  change (i.1.val*k+i.2.val)%k=i.2.val
  rw [Nat.mul_comm i.1.val k,Nat.mul_add_mod,Nat.mod_eq_of_lt i.2.isLt]

def oneAt (i j : ℕ) := if i=j then 1 else 0
end CriticalCyclicPacked.OrbitWords

end

section

namespace CriticalOrbitRadix

def encode (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + base*encode base n (fun j => f (j+1))

private def sumUp : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => sumUp n f + f n

private theorem sumUp_eq (n : ℕ) (f : ℕ → ℕ) : sumUp n f=∑ j : Fin n,f j.val := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp,ih,Fin.sum_univ_castSucc]; rfl

private theorem weighted_encode {d : ℕ} (base k : ℕ) (a : Fin d → ℕ) (b : Fin d → ℕ → ℕ) :
    (∑ i,a i*encode base k (b i))=encode base k (fun j => ∑ i,a i*b i j) := by
  induction k generalizing b with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode,Nat.mul_add,Finset.sum_add_distrib]
    congr 1
    have term (i : Fin d) : a i*(base*encode base k (fun j => b i (j+1))) =
        base*(a i*encode base k (fun j => b i (j+1))) := by ring
    simp_rw [term]
    rw [←Finset.mul_sum,ih]

def checkDigits (base p : ℕ) (y : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,j,w => (w%base%p==y j) && checkDigits base p y n (j+1) (w/base)

private theorem digits_sound {base : ℕ} (positive : 0<base) (p n off : ℕ) (y f : ℕ → ℕ)
    (small : ∀ j<n,f j<base) (checked : checkDigits base p y n off (encode base n f)=true) :
    ∀ j<n,f j%p=y (off+j) := by
  induction n generalizing off f with
  | zero => omega
  | succ n ih =>
    have l := small 0 (Nat.succ_pos _)
    rw [checkDigits,encode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
      Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt l,zero_add] at checked
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp checked
    intro j hj
    cases j with
    | zero => simpa using beq_iff_eq.mp one
    | succ j =>
      have next := ih (off+1) (fun i => f (i+1)) (fun i hi => small _ (by omega)) rest j (by omega)
      simpa only [show off+1+j=off+(j+1) by omega] using next

def rowOK (base p inner cols : ℕ) (a W y : ℕ → ℕ) : Bool :=
  checkDigits base p y cols 0 (sumUp inner (fun i => a i*W i))

theorem row_sound {base p inner cols u v : ℕ} (room : inner*(u*v)<base)
    (a W y : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (smallA : ∀ i : Fin inner,a i.val≤u)
    (smallB : ∀ i : Fin inner,∀ j : Fin cols,b i.val j.val≤v)
    (prep : ∀ i : Fin inner,W i.val=encode base cols (b i.val))
    (checked : rowOK base p inner cols a W y=true) (j : Fin cols) :
    (∑ i : Fin inner,(a i.val : ZMod p)*(b i.val j.val : ZMod p))=(y j.val : ZMod p) := by
  let f (j : ℕ) := ∑ i : Fin inner,a i.val*b i.val j
  have value : sumUp inner (fun i => a i*W i)=encode base cols f := by
    rw [sumUp_eq]
    simp_rw [prep]
    exact weighted_encode base cols _ _
  have bound (s : ℕ) (hs : s<cols) : f s<base := by
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin inner) _ =>
      Nat.mul_le_mul (smallA i) (smallB i ⟨s,hs⟩))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    exact lt_of_le_of_lt total room
  unfold rowOK at checked
  rw [value] at checked
  have v := digits_sound (by omega) p cols 0 y f bound checked j.val j.isLt
  have cast := congrArg (fun n : ℕ => (n : ZMod p)) v
  simpa only [Nat.zero_add,ZMod.natCast_mod,f,Nat.cast_sum,Nat.cast_mul] using cast

def spreadStep (bits lane span g w : ℕ) : ℕ :=
  let mask := ((1 <<< (bits*g))-1)*(((1 <<< (lane*span))-1)/((1 <<< (2*lane*g))-1))
  let keep := w &&& mask
  keep + ((w-keep) <<< ((lane-bits)*g))

def spreadStages (bits lane span : ℕ) : ℕ → ℕ → ℕ
  | 0,w => w
  | n+1,w => spreadStages bits lane span n (spreadStep bits lane span (2^n) w)

def spread (bits lane depth w : ℕ) := spreadStages bits lane (2^depth) depth w

end CriticalOrbitRadix

end

section

namespace CriticalOrbitVerifier
open CriticalCyclicQuotient CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (flat flat_div flat_mod flat_lt flat_inj oneAt)

structure Basis (p r h D m k : ℕ) where
  bits : ℕ
  lane : ℕ
  normalDepth : ℕ
  ordinaryDepth : ℕ
  powers : ℕ
  colors : ℕ → ℕ
  normals : ℕ → ℕ
  ordinaryPhases : ℕ → ℕ
  ordinaryLeft : ℕ → ℕ
  annihilator : ℕ → ℕ

namespace Basis
variable {p r h D m k : ℕ}

def digit (C : Basis p r h D m k) := CriticalCyclicPacked.digitB C.bits
def radix (C : Basis p r h D m k) := 2^C.lane
def cap (C : Basis p r h D m k) := max p (2^C.bits)
def power (C : Basis p r h D m k) (t : ℕ) := C.digit C.powers (t%r)
def inversePower (C : Basis p r h D m k) (t : ℕ) := C.digit C.powers ((r-t%r)%r)
def color (C : Basis p r h D m k) (d : Fin D) := C.colors d.val
def normal (C : Basis p r h D m k) (d : Fin D) (l : Fin h) : ZMod p :=
  C.digit (C.normals d.val) l.val
def scalarRow (C : Basis p r h D m k) (start d j : ℕ) :=
  C.inversePower ((start+j/h)*C.colors d)*C.digit (C.normals d) (j%h)
def wide (C : Basis p r h D m k) (depth phases d : ℕ) :=
  spread C.bits C.lane C.normalDepth (C.normals d) *
    spread C.bits (C.lane*h) depth phases
def ordinaryWide (C : Basis p r h D m k) (d : ℕ) :=
  C.wide C.ordinaryDepth (C.ordinaryPhases d) d
def L (C : Basis p r h D m k) : Matrix (Fin k) (Fin D) (ZMod p) :=
  fun i d => C.digit (C.annihilator i.val) d.val
theorem digit_le (C : Basis p r h D m k) (w j : ℕ) : C.digit w j ≤ C.cap :=
  (Nat.mod_lt _ (by positivity : 0<2^C.bits)).le.trans (le_max_right _ _)
theorem row_le (C : Basis p r h D m k) (s d j : ℕ) : C.scalarRow s d j ≤ C.cap*C.cap :=
  Nat.mul_le_mul (C.digit_le _ _) (C.digit_le _ _)

theorem pos_power [Fact p.Prime] [NeZero r] (C : Basis p r h D m k)
    (ζ : ZMod p) (root : IsPrimitiveRoot ζ r)
    (lookup : ∀ i : Fin r,(C.digit C.powers i.val : ZMod p)=ζ^i.val) (t : ℕ) :
    (C.power t : ZMod p)=ζ^t :=
  (lookup ⟨t%r,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩).trans
    (CriticalCyclicCharacter.power_residue root t)
theorem neg_power [Fact p.Prime] [NeZero r] (C : Basis p r h D m k)
    (ζ : ZMod p) (root : IsPrimitiveRoot ζ r)
    (lookup : ∀ i : Fin r,(C.digit C.powers i.val : ZMod p)=ζ^i.val) (t : ℕ) :
    (C.inversePower t : ZMod p)=(ζ^t)⁻¹ :=
  (lookup ⟨(r-t%r)%r,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩).trans
    (CriticalCyclicCharacter.inverse_residue root t)

theorem row_cast [Fact p.Prime] [NeZero r] (C : Basis p r h D m k)
    (ζ : ZMod p) (root : IsPrimitiveRoot ζ r)
    (lookup : ∀ i : Fin r,(C.digit C.powers i.val : ZMod p)=ζ^i.val)
    {v : ℕ} (s : ℕ) (d : Fin D) (j : Fin v × Fin h) :
    (C.scalarRow s d.val (flat j) : ZMod p)=(ζ^((s+j.1.val)*C.color d))⁻¹*C.normal d j.2 := by
  simp only [scalarRow,flat_div,flat_mod,Nat.cast_mul,C.neg_power ζ root lookup,color,normal]

end Basis
end CriticalOrbitVerifier

end

section

namespace CriticalOrbitVerifier
open CriticalCyclicQuotient CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (flat flat_div flat_mod flat_lt flat_inj oneAt)

structure Packet {p r h D m k : ℕ} (C : Basis p r h D m k) (q v : ℕ) where
  shareDepth : ℕ
  quotientDepth : ℕ
  phases : ℕ → ℕ
  weights : ℕ → ℕ
  rawRows : ℕ → ℕ
  quotientRows : ℕ → ℕ
  leftRows : ℕ → ℕ

namespace Packet
variable {p r h D m k q v : ℕ} {C : Basis p r h D m k}

def beta (P : Packet C q v) : Matrix (Fin q) (Fin v) (ZMod p) :=
  fun g s => C.digit (P.weights g.val) s.val
def sharedWide (P : Packet C q v) (d : ℕ) := C.wide P.shareDepth (P.phases d) d
def quotientAt (P : Packet C q v) (i j : ℕ) :=
  (C.digit (P.weights (i/k)) (j/h)*C.digit (P.rawRows i) j)%p
def quotientWide (P : Packet C q v) (i : ℕ) :=
  spread C.bits C.lane P.quotientDepth (P.quotientRows i)
def scaledAt (C : Basis p r h D m k) (i d : ℕ) :=
  (C.digit (C.annihilator (i%k)) d*C.power ((i/k*m)*C.colors d))%p
def B (P : Packet C q v) : Matrix (Fin v × Fin h) (Fin q × Fin k) (ZMod p) :=
  fun i j => C.digit (P.leftRows (flat i)) (flat j)

structure Good (P : Packet C q v) : Prop where
  room : (q*k)*(C.cap*C.cap)<C.radix
  shared : ∀ i : Fin D,P.sharedWide i.val=encode C.radix (v*h) (C.scalarRow (q*m) i.val)
  quotient : ∀ i : Fin (q*k),P.quotientWide i.val=encode C.radix (v*h) (P.quotientAt i.val)
  readout : ∀ i : Fin (q*k),rowOK C.radix p D (v*h) (scaledAt C i.val)
    P.sharedWide (C.digit (P.rawRows i.val))=true
  left : ∀ i : Fin (v*h),rowOK C.radix p (q*k) (v*h) (C.digit (P.leftRows i.val))
    P.quotientWide (oneAt i.val)=true

end Packet
end CriticalOrbitVerifier

end

section

namespace CriticalOrbitVerifier

def colour {a b r : ℕ} [NeZero r] (α : Fin a → ℕ) (β : Fin b → ℕ) (e : Fin a × Fin b) :
    Fin r := Fin.ofNat r (α e.1+β e.2)

structure Chart (p a b r h D : ℕ) [NeZero r] where
  α : Fin a → ℕ
  β : Fin b → ℕ
  pos : (Fin r ⊕ Fin D) ≃ (Fin a × Fin b)
  norm : Fin D → Fin h → ZMod p
  pivot : ∀ g,colour α β (pos (.inl g))=g
  identity : ∀ f : Fin a × Fin b → ZMod p,
    (∀ g : Fin r,(∑ e,if colour α β e=g then f e else 0)=0) →
    (∀ i,(∑ j,f (i,j))=0) → (∀ j,(∑ i,f (i,j))=0) →
    ∃ v : Fin h → ZMod p,∀ d,f (pos (.inr d))=∑ l,norm d l*v l

theorem rank_of_packets {a b n r g : ℕ} (width mark : Fin g → ℕ)
    (positive : 0<r) (cost : (a+b+n-2)*(r-1)<a*b*n) (slots : (∑ i,mark i)≤r)
    (total : (∑ i,width i)=n) (each : ∀ i,CriticalThreeNormals.Augmented ℂ a b r (mark i) (width i)) :
    Arxiv.«0805.3777».IsGenericRank [a,b,n] r := by
  apply CriticalFourNormals.High.rank_of_witness positive cost
  have checked := CriticalHigher.Blocks.different_block_tangent a b g r width mark slots each
  rw [total] at checked
  exact checked

end CriticalOrbitVerifier

end

section

namespace CriticalOrbitVerifier

def RowRange (test : ℕ → Prop) (start length : ℕ) : Prop :=
  ∀ i : Fin length,test (start+i.val)

theorem rowRange_append {test : ℕ → Prop} {start n m : ℕ}
    (left : RowRange test start n) (right : RowRange test (start+n) m) :
    RowRange test start (n+m) := by
  intro i
  by_cases lt : i.val<n
  · exact left ⟨i.val,lt⟩
  · have eq : start+n+(i.val-n)=start+i.val := by omega
    have checked := right ⟨i.val-n,by have := i.isLt;omega⟩
    simpa only [eq] using checked

end CriticalOrbitVerifier

end

section

namespace CriticalOrbitVerifier
open CriticalCyclicQuotient CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (flat flat_div flat_mod flat_lt flat_inj oneAt)
namespace Basis
variable {p r h D m k : ℕ}
structure Light (C : Basis p r h D m k) : Prop where
  room : D*(C.cap*(C.cap*C.cap))<C.radix
  prep : ∀ i : Fin D,C.ordinaryWide i.val=encode C.radix (m*h) (C.scalarRow 0 i.val)
  ann : ∀ i : Fin k,rowOK C.radix p D (m*h) (C.digit (C.annihilator i.val))
    C.ordinaryWide (fun _ => 0)=true

theorem annihilates [Fact p.Prime] [NeZero r] (C : Basis p r h D m k) (ζ : ZMod p)
    (root : IsPrimitiveRoot ζ r) (lookup : ∀ i : Fin r,(C.digit C.powers i.val : ZMod p)=ζ^i.val)
    (ok : Light C) :
    C.L*ordinary ζ C.color C.normal m=0 := by
  ext i j
  have eq := row_sound ok.room _ _ _ (C.scalarRow 0) (fun d => C.digit_le _ d.val)
    (fun d l => C.row_le _ d.val l.val) ok.prep (ok.ann i) ⟨flat j,flat_lt j⟩
  simpa only [L,Matrix.mul_apply,ordinary,Matrix.of_apply,Matrix.zero_apply,
    C.row_cast ζ root lookup,Nat.zero_add,Nat.cast_zero] using eq

end Basis
namespace Packet
variable {p r h D m k q v : ℕ} {C : Basis p r h D m k}
private theorem flat_light {n l : ℕ} (ij : Fin n × Fin l) : flat ij=(finProdFinEquiv ij).val := by
  change ij.1.val*l+ij.2.val=ij.2.val+l*ij.1.val
  ac_rfl

theorem residual_light [Fact p.Prime] [NeZero r] (P : Packet C q v) (ζ : ZMod p)
    (root : IsPrimitiveRoot ζ r) (lookup : ∀ i : Fin r,(C.digit C.powers i.val : ZMod p)=ζ^i.val)
    (basis : C.Light) (ok : P.Good) :
    P.B*residual C.L (sharedColumns ζ C.color C.normal (fun g : Fin q => g.val*m)
      (fun s : Fin v => q*m+s.val) P.beta)=1 := by
  have mod_le (x : ℕ) : x%p≤C.cap := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le.trans (le_max_left _ _)
  have lentry (i : Fin q × Fin k) (d : Fin D) : (scaledAt C (flat i) d.val : ZMod p)=
      C.L i.2 d*ζ^(i.1.val*m*C.color d) := by
    simp only [scaledAt,flat_mod,flat_div,ZMod.natCast_mod,Nat.cast_mul,C.pos_power ζ root lookup,Basis.L,Basis.color]
  let H := sharedColumns ζ C.color C.normal (fun g : Fin q => g.val*m)
    (fun s : Fin v => q*m+s.val) P.beta
  have readout (i : Fin q × Fin k) (j : Fin v × Fin h) :
      residual C.L H i j=(P.quotientAt (flat i) (flat j) : ZMod p) := by
    have eq := row_sound basis.room (scaledAt C (flat i)) _ _ (C.scalarRow (q*m))
      (fun d => mod_le _) (fun d s => C.row_le _ d.val s.val) ok.shared
      (ok.readout ⟨flat i,flat_lt i⟩) ⟨flat j,flat_lt j⟩
    simp only [lentry,C.row_cast ζ root lookup] at eq
    calc
      residual C.L H i j=∑ d,(C.L i.2 d*ζ^(i.1.val*m*C.color d))*
          (P.beta i.1 j.1*((ζ^((q*m+j.1.val)*C.color d))⁻¹*C.normal d j.2)) :=
        residual_entry ζ C.color C.normal (fun g : Fin q => g.val*m)
          (fun s : Fin v => q*m+s.val) P.beta C.L i.1 i.2 j.1 j.2
      _=(P.quotientAt (flat i) (flat j) : ZMod p) := by
        simp only [quotientAt,flat_div,ZMod.natCast_mod,Nat.cast_mul]
        rw [←eq,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        change _*(P.beta i.1 j.1*_)=P.beta i.1 j.1*(_*_)
        ac_rfl
  ext i j
  have eq := row_sound ok.room _ _ _ P.quotientAt (fun t => C.digit_le _ t.val)
    (fun t s => mod_le _) ok.quotient (ok.left ⟨flat i,flat_lt i⟩) ⟨flat j,flat_lt j⟩
  change (P.B*residual C.L H) i j=(1 : Matrix _ _ (ZMod p)) i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  let E : (Fin q × Fin k) ≃ Fin (q*k) := finProdFinEquiv
  rw [← E.symm.sum_comp]
  have addr (t : Fin (q*k)) : flat (E.symm t)=t.val := (flat_light _).trans (congrArg Fin.val (E.apply_symm_apply t))
  simpa only [B,readout,addr,oneAt,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,flat_inj] using eq

theorem consecutive_light [Fact p.Prime] [NeZero r] (P : Packet C q v) (ζ : ZMod p)
    (root : IsPrimitiveRoot ζ r) (lookup : ∀ i : Fin r,(C.digit C.powers i.val : ZMod p)=ζ^i.val)
    (room : q*m+v≤r) (basis : C.Light) (ord : Function.Injective (ordinary ζ C.color C.normal m).mulVec) (ok : P.Good) :
    Function.Injective (Matrix.of (fun (gd : Fin q × Fin D) (tl : Fin (q*m+v) × Fin h) =>
      CriticalCyclicQuotient.weights P.beta gd.1 tl.1*((ζ^(tl.1.val*C.color gd.2))⁻¹*C.normal gd.2 tl.2))).mulVec := by
  have ann := C.annihilates ζ root lookup basis
  exact cyclic_packet_injective ζ (CriticalCyclicCharacter.root_nonzero root) C.color C.normal
    (Fin.castLE room) (fun g : Fin q => g.val*m) (fun s : Fin v => q*m+s.val) P.beta C.L
    (exclusive_val (q:=q) (m:=m) (v:=v)) (shared_val (q:=q) (m:=m) (v:=v))
    ord ann
    (injective_of_left _ P.B (P.residual_light ζ root lookup basis ok))

end Packet
namespace Chart
variable {p a b r h D m k q v : ℕ} [Fact p.Prime] [NeZero r]
variable (T : Chart p a b r h D) (C : Basis p r h D m k) (P : Packet C q v)
variable (colors : ∀ d,C.color d=(colour (r:=r) T.α T.β (T.pos (.inr d))).val)
variable (normals : ∀ d l,C.normal d l=T.norm d l)
variable (ζ : ZMod p) (root : IsPrimitiveRoot ζ r)
variable (lookup : ∀ j : Fin r,(C.digit C.powers j.val : ZMod p)=ζ^j.val)
variable (basis : C.Light) (ord : Function.Injective (CriticalCyclicQuotient.ordinary ζ C.color C.normal m).mulVec) (packet : P.Good)

include colors normals root lookup basis ord packet in
theorem marked_light (room : q*m+v≤r) : CriticalThreeNormals.Augmented ℂ a b r (q*m+v) (q*m+v-q) := by
  let mark : Fin (q*m+v) ↪ Fin r :=
    ⟨Fin.castLE room,fun _ _ eq => Fin.ext (congrArg (fun z : Fin r => z.val) eq)⟩
  have index (t : Fin (q*m+v)) : (mark t).val=t.val := rfl
  refine CriticalCyclicOrbit.complex_augmented_of_power_pivots ζ root T.α T.β T.pos T.norm mark
    (CriticalCyclicQuotient.weights P.beta) T.pivot ?_ ?_
  · exact CriticalCyclicOrbit.arms_of_pivot_identity T.pos (colour T.α T.β) T.pivot T.norm T.identity
  · simpa only [index,colors,normals,colour,Fin.ofNat] using P.consecutive_light ζ root lookup room basis ord packet

end Chart

end CriticalOrbitVerifier

end

section

namespace CriticalSixthNumeric.Power

theorem of_steps {p r : ℕ} [Fact p.Prime] (root : ZMod p) (positive : 0<r)
    (atIndex : ℕ → ZMod p) (first : atIndex 0=1) (wrap : atIndex (r-1)*root=1)
    (step : ∀ j : Fin (r-1),atIndex (j.val+1)=atIndex j.val*root ∧ atIndex (j.val+1)≠1) :
    (∀ i : Fin r,atIndex i.val=root^i.val) ∧ IsPrimitiveRoot root r := by
  have lookup (n : ℕ) (hn : n<r) : atIndex n=root^n := by
    induction n with
    | zero => simpa only [pow_zero] using first
    | succ n ih =>
      rw [pow_succ,←ih (by omega)]
      exact (step ⟨n,by omega⟩).1
  refine ⟨fun i => lookup i.val i.isLt,IsPrimitiveRoot.mk_of_lt _ positive ?_ ?_⟩
  · calc
      root^r = root^((r-1)+1) := congrArg (fun n : ℕ => root^n) (by omega)
      _ = atIndex (r-1)*root := by rw [pow_succ,lookup _ (by omega)]
      _ = 1 := wrap
  · intro t pos lt
    cases t with
    | zero => omega
    | succ j =>
      rw [←lookup (j+1) lt]
      exact (step ⟨j,by omega⟩).2

end CriticalSixthNumeric.Power

end

section

namespace CriticalOrbitChart

theorem pair_free {K E G D : Type*} [Field K] [Fintype E] [Fintype D] [DecidableEq E]
    (pos : G ⊕ D ≃ E) (colour : E → G) (w : E → K) (v : D → K) :
    (∑ e,w e*(∑ d,entry (K:=K) pos colour d e*v d))=
      ∑ d,(w (pos (.inr d))-w (pos (.inl (colour (pos (.inr d))))))*v d := by
  classical
  have one (d : D) : (∑ e,w e*entry (K:=K) pos colour d e)=
      w (pos (.inr d))-w (pos (.inl (colour (pos (.inr d))))) := by
    simp [entry,mul_sub,mul_ite,Finset.sum_sub_distrib]
  calc
    _ = ∑ d,(∑ e,w e*entry (K:=K) pos colour d e)*v d := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by simp only [one]

theorem arms_kill_test {K A B : Type*} [Field K] [Fintype A] [Fintype B]
    (f : A × B → K) (row : ∀ i, (∑ j,f (i,j))=0) (col : ∀ j, (∑ i,f (i,j))=0)
    (l : A → K) (v : B → K) :
    (∑ e : A × B, (l e.1+v e.2)*f e)=0 := by
  have left : (∑ e : A × B,l e.1*f e)=0 := by
    rw [Fintype.sum_prod_type]
    simp only [←Finset.mul_sum,row,mul_zero,Finset.sum_const_zero]
  have right : (∑ e : A × B,v e.2*f e)=0 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [←Finset.mul_sum,col,mul_zero,Finset.sum_const_zero]
  simp only [add_mul,Finset.sum_add_distrib,left,right,zero_add]

end CriticalOrbitChart

end

section

namespace CriticalForestChart

def incidence {K E V : Type*} [Ring K] [DecidableEq V]
    (tail head : E → V) (v : V) (e : E) : K :=
  (if head e=v then 1 else 0)-(if tail e=v then 1 else 0)

theorem balance_iff {K E V : Type*} [Ring K] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → K) :
    (∀ v, (∑ e,incidence (K:=K) tail head v e*f e)=0) ↔
      (∀ v, (∑ e,if head e=v then f e else 0)=∑ e,if tail e=v then f e else 0) := by
  simp only [incidence,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,sub_eq_zero]

theorem sum_gradient {K E V : Type*} [Ring K] [Fintype E] [Fintype V] [DecidableEq V]
    (tail head : E → V) (φ : V → K) (f : E → K) :
    (∑ e,(φ (head e)-φ (tail e))*f e)=
      ∑ v,φ v*(∑ e,incidence (K:=K) tail head v e*f e) := by
  have collect (e : E) : (∑ v,φ v*incidence (K:=K) tail head v e)=φ (head e)-φ (tail e) := by
    simp [incidence,mul_sub,mul_ite,Finset.sum_sub_distrib]
  calc
    _ = ∑ e,(∑ v,φ v*incidence (K:=K) tail head v e)*f e := by simp only [collect]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]

theorem tree_recover {K E V T C : Type*} [Ring K] [Fintype E] [Fintype V]
    [Fintype T] [Fintype C] [DecidableEq V] [DecidableEq T]
    (pos : T ⊕ C ≃ E) (tail head : E → V) (φ : T → V → K) (L : T → C → K)
    (tree : ∀ t s,φ t (head (pos (.inl s)))-φ t (tail (pos (.inl s)))=if t=s then 1 else 0)
    (chord : ∀ t c,L t c=-(φ t (head (pos (.inr c)))-φ t (tail (pos (.inr c)))))
    (f : E → K) (balance : ∀ v,(∑ e,incidence (K:=K) tail head v e*f e)=0) (t : T) :
    f (pos (.inl t))=∑ c,L t c*f (pos (.inr c)) := by
  classical
  have test := sum_gradient tail head (φ t) f
  rw [← pos.sum_comp (fun e => (φ t (head e)-φ t (tail e))*f e),Fintype.sum_sum_type] at test
  have read (c : C) : φ t (head (pos (.inr c)))-φ t (tail (pos (.inr c)))= -L t c := by
    rw [chord,neg_neg]
  apply sub_eq_zero.mp
  simpa [tree,read,ite_mul,balance,← sub_eq_add_neg] using test

theorem cell_recover {K E V T C : Type*} [Ring K] [Fintype E] [Fintype V]
    [Fintype T] [Fintype C] [DecidableEq V] [DecidableEq T] [DecidableEq C]
    (pos : T ⊕ C ≃ E) (tail head : E → V) (φ : T → V → K) (L : T → C → K) (A : E → C → K)
    (tree : ∀ t s,φ t (head (pos (.inl s)))-φ t (tail (pos (.inl s)))=if t=s then 1 else 0)
    (chord : ∀ t c,L t c=-(φ t (head (pos (.inr c)))-φ t (tail (pos (.inr c)))))
    (treeRow : ∀ t c,A (pos (.inl t)) c=L t c)
    (chordRow : ∀ j c,A (pos (.inr j)) c=if j=c then 1 else 0)
    (f : E → K) (balance : ∀ v,(∑ e,incidence (K:=K) tail head v e*f e)=0) (e : E) :
    f e=∑ c,A e c*f (pos (.inr c)) := by
  obtain ⟨t|j,rfl⟩ := pos.surjective e
  · simpa only [treeRow] using tree_recover pos tail head φ L tree chord f balance t
  · simp [chordRow,ite_mul]

end CriticalForestChart

end

section

namespace CriticalForestChart

def closeJumps {V : Type*} (parent : V → V) (finish : V → ℕ) (time : ℕ) : ℕ → V → V
  | 0,x => x
  | fuel+1,x => if time<finish x then x else closeJumps parent finish time fuel (parent x)

theorem nearest_of_jumps {V : Type*} (label finish : V → ℕ) (parent prev : V → V) (steps : V → ℕ)
    (inj : Function.Injective label) (proper : ∀ x,0<label x → label (parent x)<label x)
    (pred : ∀ x,0<label x → label (prev x)+1=label x)
    (transition : ∀ x,0<label x → parent x=closeJumps parent finish (label x) (steps x) (prev x))
    (u v : V) (prior : label u<label v) (active : label v<finish u) : label u≤label (parent v) := by
  have aux (n : ℕ) : ∀ v : V,label v=n → ∀ u : V,label u<label v → label v<finish u →
      label u≤label (parent v) := by
    induction n using Nat.strong_induction_on with
    | h n old =>
      intro v hv u before openU
      have vpos : 0<label v := by omega
      have walk (f : ℕ) : ∀ x : V,label u≤label x → label x<n →
          label u≤label (closeJumps parent finish n f x) := by
        induction f with
        | zero => exact fun x le _ => le
        | succ f ih =>
          intro x le below
          by_cases alive : n<finish x
          · simpa only [closeJumps,if_pos alive] using le
          · have different : u≠x := by intro same; subst x; omega
            have lt : label u<label x := lt_of_le_of_ne le (fun eq => different (inj eq))
            have parentLow := old (label x) below x rfl u lt (by omega)
            have parentHigh := proper x (by omega)
            simpa only [closeJumps,if_neg alive] using ih (parent x) parentLow (by omega)
      have previous := pred v vpos
      rw [transition v vpos,hv]
      exact walk _ _ (by omega) (by omega)
  exact aux (label v) v rfl u prior active

def intervalPotential {K V T : Type*} [Ring K] (label finish : V → ℕ)
    (child : T → V) (down : T → Bool) (t : T) (v : V) : K :=
  if label (child t)≤label v ∧ label v<finish (child t) then
    (if down t then 1 else -1) else 0

private theorem nested_finish {V : Type*} (label finish : V → ℕ) (parent : V → V)
    (inj : Function.Injective label) (proper : ∀ x,0<label x → label (parent x)<label x)
    (contained : ∀ v, finish v≤finish (parent v))
    (nearest : ∀ u v,label u<label v → label v<finish u → label u≤label (parent v))
    (u v : V) (low : label u≤label v) (high : label v<finish u) : finish v≤finish u := by
  have aux (n : ℕ) : ∀ v : V,label v=n → ∀ u : V,
      label u≤label v → label v<finish u → finish v≤finish u := by
    induction n using Nat.strong_induction_on with
    | h n old =>
      intro v hv u low high
      by_cases equal : u=v
      · subst v
        exact le_rfl
      have lt : label u<label v := lt_of_le_of_ne low (fun eq => equal (inj eq))
      have p := proper v (by omega)
      exact (contained v).trans (old (label (parent v)) (by omega) (parent v) rfl u
        (nearest u v lt high) (by omega))
  exact aux (label v) v rfl u low high

theorem interval_tree_gradient {K V E T C : Type*} [Ring K] [DecidableEq T]
    (pos : T ⊕ C ≃ E) (tail head : E → V) (label finish : V → ℕ) (parent : V → V)
    (child : T → V) (down : T → Bool) (labels : Function.Injective label)
    (children : Function.Injective child) (nonroot : ∀ t,0<label (child t))
    (proper : ∀ x,0<label x → label (parent x)<label x)
    (self : ∀ x,label x<finish x) (contained : ∀ x,finish x≤finish (parent x))
    (nearest : ∀ u v,label u<label v → label v<finish u → label u≤label (parent v))
    (ends : ∀ s,(tail (pos (.inl s)),head (pos (.inl s)))=
      if down s then (parent (child s),child s) else (child s,parent (child s)))
    (t s : T) :
    intervalPotential (K:=K) label finish child down t (head (pos (.inl s)))-
      intervalPotential (K:=K) label finish child down t (tail (pos (.inl s)))=
        if t=s then 1 else 0 := by
  let phi := intervalPotential (K:=K) label finish child down
  change phi t (head (pos (.inl s)))-phi t (tail (pos (.inl s)))=_
  have pre := proper (child s) (nonroot s)
  by_cases equal : t=s
  · subst t
    have hc : phi s (child s)=(if down s then 1 else -1) := by
      simp [phi,intervalPotential,self]
    have hp : phi s (parent (child s))=0 := by
      simp [phi,intervalPotential,not_le.mpr pre]
    have ends' := ends s
    cases dir : down s with
    | false =>
      simp only [dir,Bool.false_eq_true,if_false,Prod.mk.injEq] at ends'
      simp [ends'.1,ends'.2,hp,hc,dir]
    | true =>
      simp only [dir,if_true,Prod.mk.injEq] at ends'
      simp [ends'.1,ends'.2,hp,hc,dir]
  · have diff : label (child t)≠label (child s) := fun h => equal (children (labels h))
    have sides : (label (child t)≤label (child s) ∧ label (child s)<finish (child t)) ↔
        (label (child t)≤label (parent (child s)) ∧ label (parent (child s))<finish (child t)) := by
      constructor
      · rintro ⟨lo,hi⟩
        exact ⟨nearest _ _ (lt_of_le_of_ne lo diff) hi,by omega⟩
      · rintro ⟨lo,hi⟩
        have nest := nested_finish label finish parent labels proper contained nearest _ _ lo hi
        exact ⟨lo.trans pre.le,lt_of_lt_of_le (self (child s)) ((contained _).trans nest)⟩
    have same : phi t (child s)=phi t (parent (child s)) := by
      simp only [phi,intervalPotential,sides]
    have ends' := ends s
    cases dir : down s with
    | false =>
      simp only [dir,Bool.false_eq_true,if_false,Prod.mk.injEq] at ends'
      simp only [ends'.1,ends'.2,same,sub_self,if_neg equal]
    | true =>
      simp only [dir,if_true,Prod.mk.injEq] at ends'
      simp only [ends'.1,ends'.2,same,sub_self,if_neg equal]

theorem interval_cell_recover {K E V T C : Type*} [Ring K] [Fintype E] [Fintype V]
    [Fintype T] [Fintype C] [DecidableEq V] [DecidableEq T] [DecidableEq C]
    (pos : T ⊕ C ≃ E) (tail head : E → V) (label finish : V → ℕ) (parent prev : V → V)
    (steps : V → ℕ) (child : T → V) (down : T → Bool) (A : E → C → K)
    (labels : Function.Injective label) (children : Function.Injective child)
    (nonroot : ∀ t,0<label (child t)) (proper : ∀ x,0<label x → label (parent x)<label x)
    (self : ∀ x,label x<finish x) (contained : ∀ x,finish x≤finish (parent x))
    (pred : ∀ x,0<label x → label (prev x)+1=label x)
    (transition : ∀ x,0<label x → parent x=closeJumps parent finish (label x) (steps x) (prev x))
    (ends : ∀ s,(tail (pos (.inl s)),head (pos (.inl s)))=
      if down s then (parent (child s),child s) else (child s,parent (child s)))
    (chord : ∀ t c,A (pos (.inl t)) c=
      -(intervalPotential (K:=K) label finish child down t (head (pos (.inr c)))-
        intervalPotential (K:=K) label finish child down t (tail (pos (.inr c)))))
    (chordRow : ∀ j c,A (pos (.inr j)) c=if j=c then 1 else 0)
    (f : E → K) (balance : ∀ v,(∑ e,incidence (K:=K) tail head v e*f e)=0) (e : E) :
    f e=∑ c,A e c*f (pos (.inr c)) := by
  have near := nearest_of_jumps label finish parent prev steps labels proper pred transition
  have tree := interval_tree_gradient (K:=K) pos tail head label finish parent child down labels children
    nonroot proper self contained near ends
  exact cell_recover pos tail head _ (fun t c => A (pos (.inl t)) c) A tree chord
    (fun _ _ => rfl) chordRow f balance e

end CriticalForestChart

end

section

namespace CriticalForestOrbit

theorem chord_extension {K A D C H : Type*} [Field K] [Fintype A] [Fintype D]
    [Fintype C] [Fintype H] [DecidableEq C]
    (I : Matrix A D K) (L : Matrix D C K) (E : Matrix A C K)
    (R : Matrix C A K) (U : Matrix C H K) (P : Matrix H C K) (N : Matrix D H K)
    (rowMap : I*L=E) (split : R*E+U*P=1) (extension : L*U=N)
    (x : D → K) (w : C → K) (rebuild : L.mulVec w=x) (balance : I.mulVec x=0) :
    N.mulVec (P.mulVec w)=x := by
  have zeroE : E.mulVec w=0 := by
    rw [← rowMap,← Matrix.mulVec_mulVec,rebuild,balance]
  have chordId := congrArg (fun M : Matrix C C K => M.mulVec w) split
  simp only [Matrix.add_mulVec,← Matrix.mulVec_mulVec,zeroE,Matrix.mulVec_zero,zero_add,
    Matrix.one_mulVec] at chordId
  rw [← extension,← Matrix.mulVec_mulVec,chordId,rebuild]

theorem arm_test {K A B G D : Type*} [Field K] [Fintype A] [Fintype B]
    [Fintype G] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (pos : G ⊕ D ≃ A × B) (colour : A × B → G) (pivot : ∀ g,colour (pos (.inl g))=g)
    (f : A × B → K) (zero : ∀ g : G,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) (l : A → K) (v : B → K) :
    (∑ d,((l (pos (.inr d)).1+v (pos (.inr d)).2)-
      (l (pos (.inl (colour (pos (.inr d))))).1+v (pos (.inl (colour (pos (.inr d))))).2))*
      f (pos (.inr d)))=0 := by
  let test (e : A × B) := l e.1+v e.2
  have pair := CriticalOrbitChart.pair_free pos colour test (fun d => f (pos (.inr d)))
  have physical := CriticalOrbitChart.arms_kill_test f row col l v
  simp only [← CriticalOrbitChart.recover pos colour pivot f zero] at pair
  exact pair.symm.trans physical

theorem orbit_forest_identity {K A B G D C H : Type*} [Field K] [Fintype A] [Fintype B]
    [Fintype G] [Fintype D] [Fintype C] [Fintype H]
    [DecidableEq A] [DecidableEq B] [DecidableEq G] [DecidableEq C]
    (pos : G ⊕ D ≃ A × B) (colour : A × B → G) (pivot : ∀ g,colour (pos (.inl g))=g)
    (N : D → H → K) (probe : H → D) (ch : C → D) (L : D → C → K)
    (arm : A → C → K) (rec : C → A → K)
    (forest : ∀ x : D → K,
      (∀ j : B,(∑ d,CriticalForestChart.incidence (K:=K)
        (fun e => (pos (.inl (colour (pos (.inr e))))).2) (fun e => (pos (.inr e)).2) j d*x d)=0) →
      ∀ d,x d=∑ c,L d c*x (ch c))
    (armEq : ∀ i c,arm i c=∑ d,((if (pos (.inr d)).1=i then (1:K) else 0)-
      (if (pos (.inl (colour (pos (.inr d))))).1=i then 1 else 0))*L d c)
    (small : ∀ c j,(if c=j then (1:K) else 0)=
      (∑ i,rec c i*arm i j)+∑ l,N (ch c) l*L (probe l) j)
    (extend : ∀ d l,N d l=∑ c,L d c*N (ch c) l)
    (f : A × B → K) (zero : ∀ g : G,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ z : H → K,∀ d,f (pos (.inr d))=∑ l,N d l*z l := by
  let x (d : D) := f (pos (.inr d))
  let w (c : C) := x (ch c)
  let I : Matrix A D K := Matrix.of fun i d => (if (pos (.inr d)).1=i then 1 else 0)-
    (if (pos (.inl (colour (pos (.inr d))))).1=i then 1 else 0)
  let U : Matrix C H K := Matrix.of fun c l => N (ch c) l
  let P : Matrix H C K := Matrix.of fun l c => L (probe l) c
  have left : I.mulVec x=0 := by
    funext i
    simpa only [I,Matrix.mulVec,dotProduct,Matrix.of_apply,x,Pi.zero_apply,add_zero] using
      arm_test pos colour pivot f zero row col (fun s => if s=i then 1 else 0) (fun _ => 0)
  have right (j : B) : (∑ d,CriticalForestChart.incidence (K:=K)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2) (fun e => (pos (.inr e)).2) j d*x d)=0 := by
    simpa only [CriticalForestChart.incidence,x,zero_add] using
      arm_test pos colour pivot f zero row col (fun _ => 0) (fun s => if s=j then 1 else 0)
  have rebuild : (Matrix.of L).mulVec w=x := funext fun d => (forest x right d).symm
  have rowMap : I*Matrix.of L=Matrix.of arm := by
    ext i c
    exact (armEq i c).symm
  have split : Matrix.of rec*Matrix.of arm+U*P=1 := by
    ext c j
    simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply,U,P]
      using (small c j).symm
  have extension : Matrix.of L*U=Matrix.of N := by
    ext d l
    exact (extend d l).symm
  have done := chord_extension I (Matrix.of L) (Matrix.of arm) (Matrix.of rec) U P (Matrix.of N)
    rowMap split extension x w rebuild left
  exact ⟨P.mulVec w,fun d => (congrFun done d).symm⟩

end CriticalForestOrbit

end

section

namespace CriticalFifthIdentity

def atBit (width word i : ℕ) : ℕ := (word >>> (i*width)) % (2^width)

def rangeOK (f : ℕ → Bool) (off : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => rangeOK f off k && f (off+k)

private theorem range_sound (f : ℕ → Bool) (off k : ℕ) (h : rangeOK f off k=true) :
    ∀ j<k, f (off+j)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨earlier,last⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with old | rfl
    · exact ih earlier j old
    · exact last

structure Read {n : ℕ} (P : Fin n → Prop) (last : ℕ) : Type where
  holds : ∀ i, i.val<last → P i

def start {n : ℕ} (P : Fin n → Prop) : Read P 0 := ⟨fun _ h => by omega⟩

def extend {n : ℕ} [NeZero n] (P : Fin n → Prop) [DecidablePred P] {off : ℕ}
    (first : Read P off) (k : ℕ)
    (ok : rangeOK (fun j => decide (P (Fin.ofNat n j))) off k=true) : Read P (off+k) := by
  refine ⟨fun i small => ?_⟩
  by_cases prior : i.val<off
  · exact first.holds i prior
  · have h := of_decide_eq_true (range_sound _ off k ok (i.val-off) (by omega))
    have index : Fin.ofNat n (off+(i.val-off))=i := by
      apply Fin.ext
      change (off+(i.val-off))%n=i.val
      rw [show off+(i.val-off)=i.val by omega, Nat.mod_eq_of_lt i.isLt]
    exact index ▸ h

def fold {K : Type*} [AddMonoid K] : ℕ → (ℕ → K) → K
  | 0,_ => 0
  | k+1,f => fold k f + f k

theorem sum_as_fold {K : Type*} [AddCommMonoid K] {n : ℕ} [NeZero n] (f : Fin n → K) :
    (∑ i,f i)=fold n (fun j => f (Fin.ofNat n j)) := by
  have h (k : ℕ) (g : ℕ → K) : fold k g=∑ i : Fin k,g i.val := by
    induction k with
    | zero => simp [fold]
    | succ k ih => rw [fold,ih,Fin.sum_univ_castSucc]; rfl
  rw [h]
  simp

theorem right_of_left {A B : Type*} [Fintype A] [Fintype B] (fw : A → B) (bw : B → A)
    (left : Function.LeftInverse bw fw) (card : Fintype.card A=Fintype.card B) :
    Function.RightInverse bw fw := by
  obtain ⟨_,onto⟩ := (Fintype.bijective_iff_injective_and_card fw).mpr ⟨left.injective,card⟩
  intro b
  obtain ⟨x,rfl⟩ := onto b
  rw [left]

end CriticalFifthIdentity

end

section

namespace Friedland430Leading
open scoped BigOperators
def samples {K D H : Type*} [Field K] (x : D → K) (N : Matrix D H K) (m : ℕ) :
    Matrix D (Fin m × H) K := Matrix.of fun d v => x d ^ v.1.val * N d v.2
theorem from_last {K D H : Type*} [Field K] [Fintype D] [Fintype H] [DecidableEq H]
    (x : D → K) (N : Matrix D H K) (m : ℕ) (L : Matrix H D K)
    (extract : ∀ i (t : Fin m) j, (L * samples x N m) i (t,j) =
      if t.val+1=m ∧ i=j then 1 else 0) :
    Function.Injective (samples x N m).mulVec := by
  classical
  induction m generalizing L with
  | zero =>
    intro u v _
    funext t
    exact Fin.elim0 t.1
  | succ m ih =>
    let lower : Matrix H D K := Matrix.of fun i d => L i d * x d
    have readLower (i : H) (t : Fin m) (j : H) : (lower*samples x N m) i (t,j) =
        if t.val+1=m ∧ i=j then 1 else 0 := by
      calc
        _ = (L*samples x N (m+1)) i (t.succ,j) := by
          simp only [lower, Matrix.mul_apply, samples, Matrix.of_apply, Fin.val_succ, pow_succ]
          apply Finset.sum_congr rfl
          intro d _
          ring
        _ = _ := by
          rw [extract]
          simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    have low := ih lower readLower
    have coeff (z : Fin (m+1) × H → K) (i : H) :
        (L*samples x N (m+1)).mulVec z i = z (Fin.last m,i) := by
      have entry (t : Fin (m+1) × H) :
          (L*samples x N (m+1)) i t = if t=(Fin.last m,i) then 1 else 0 := by
        rcases t with ⟨t,j⟩
        rw [extract]
        apply if_congr ?_ rfl rfl
        constructor
        · rintro ⟨ht,rfl⟩
          have eq : t=Fin.last m := Fin.ext (by simpa using ht)
          rw [eq]
        · intro he
          have et : t=Fin.last m := congrArg Prod.fst he
          have ej : j=i := congrArg Prod.snd he
          simp [et,ej]
      change (∑ t, (L*samples x N (m+1)) i t * z t)=_
      simp only [entry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    intro u v same
    have last (i : H) : u (Fin.last m,i)=v (Fin.last m,i) := by
      rw [←coeff u, ←coeff v, ←Matrix.mulVec_mulVec, ←Matrix.mulVec_mulVec, same]
    have row (z : Fin (m+1) × H → K) (d : D) :
        (samples x N (m+1)).mulVec z d =
          (samples x N m).mulVec (fun t => z (t.1.castSucc,t.2)) d +
            ∑ j, (x d)^m*N d j*z (Fin.last m,j) := by
      simp only [samples, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc]
    have front : (fun t : Fin m × H => u (t.1.castSucc,t.2)) =
        (fun t : Fin m × H => v (t.1.castSucc,t.2)) := low (by
      funext d
      have eq := congrFun same d
      rw [row,row] at eq
      simp only [last] at eq
      exact add_right_cancel eq)
    funext t
    rcases t with ⟨k,j⟩
    refine Fin.lastCases (last j) (fun i => ?_) k
    exact congrFun front (i,j)
end Friedland430Leading

end

end FriedlandCyclicFamily
