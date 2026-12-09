import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Complex generic rank of 10 by 507 by 4430 tensors

The first two factors use a cyclic orbit over the field of order 13627.
A spanning forest reduces the physical equations in 528 free matrix
cells to 13 independent normals. Leading-coefficient extraction proves
ordinary tangent injectivity for 40 successive marks. The explicit
short-packet inverse certificates give the necessary marked tangents,
and common specialization assembles them into a spanning witness at
the dimension-count ceiling 4542.
-/

namespace CaseTop507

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

section

namespace B507Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (oneAt flat flat_lt)
local instance : Fact (Nat.Prime 13627) := ⟨by norm_num⟩
private def normalWordsPage0 : Array ℕ := #[
  0x2000800200080010000000000353a000353a0000000,
  0x10004000d4eb53ad4e8000000000000040000000000,
  0x200040010004000d4eb53a0003539d4eb53a0000000,
  0x10004002000c0010004000000353a000353a0000001,
  0x353a000000000000000000000000000100000000004000,
  0x353ad4eb53ad4eb53ad4e800000000000000000,
  0x10000000000000000000000000000000353a0000000,
  0x1000c001000353ad4e8000000353a0000001]
private def normalWordsPage1 : Array ℕ := #[
  0x353ad4eb53ad4e8000000400100000010000000000353a,
  0x1000000100040000000000000353a0000000d4e8001,
  0x353ad4eb53ad4eb53a0000000000000000000010000000,
  0x3539d4eb53ad4e80000004001000400200000010000000,
  0x1000400000000000000000000000000000000004000,
  0x1000000000000000000000000353a,
  0x353ad4e8001000400100040000000000d4e8000d4e8000,
  0x353ad4eb53ad4eb53ad4e8000000000000000000000000]
private def normalWordsPage2 : Array ℕ := #[
  0x10004001000000000000000000000,
  0x353ad4e4000000400100040000000001000353a,
  0x353ad4eb53ad4eb53ad4eb53a000000000000010000000,
  0x40010004000d4eb53a000000000000000000001,
  0x353ad4eb539d4e353a000000100000010004001000353a,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000]
private def normalWordsPage3 : Array ℕ := #[
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001]
private def normalWordsPage4 : Array ℕ := #[
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000]
private def normalWordsPage5 : Array ℕ := #[
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x3538d4e7539d4e753a0000000000000200000010000000,
  0x200040010004000d4eb53a0003539000353a0000000,
  0x1000000000000000000000]
private def normalWordsPage6 : Array ℕ := #[
  0x1000000100040010004000000353a0000000d4e8000,
  0x400000000000000000000000000000000004000,
  0x100000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c0020004000000353a000353a0000001]
private def normalWordsPage7 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000]
private def normalWordsPage8 : Array ℕ := #[
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a]
private def normalWordsPage9 : Array ℕ := #[
  0x10000002000c001000353ad4eb53a000353ad4e8001,
  0x400000000000000000000000000000000004000,
  0x100000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53a000000000000000000000,
  0x1000400100040010004001000000000000000000000,
  0x353ad4eb53ad4eb53a0000000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage10 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a]
private def normalWordsPage11 : Array ℕ := #[
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a]
private def normalWordsPage12 : Array ℕ := #[
  0x2000c001000353ad4e8000000353a0000001,
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage13 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a]
private def normalWordsPage14 : Array ℕ := #[
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000]
private def normalWordsPage15 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage16 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x3538d4e7539d4e753a0000000000000200000010000000,
  0x200040010004000d4eb53a0003539000353a0000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a]
private def normalWordsPage17 : Array ℕ := #[
  0x1,
  0x1000400100040000000000000000000000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000]
private def normalWordsPage18 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage19 : Array ℕ := #[
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x3538d4e7539d4e753a0000000000000200000010000000,
  0x200040010004000d4eb53a0003539000353a0000000,
  0x1000000000000000000000,
  0x1000000100040010004000000353a0000000d4e8000]
private def normalWordsPage20 : Array ℕ := #[
  0x400000000000000000000000000000000004000,
  0x100000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c0020004000000353a000353a0000001,
  0x40000000000000000000000000000000]
private def normalWordsPage21 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1]
private def normalWordsPage22 : Array ℕ := #[
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x10000002000c001000353ad4eb53a000353ad4e8001]
private def normalWordsPage23 : Array ℕ := #[
  0x400000000000000000000000000000000004000,
  0x100000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53a000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage24 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1]
private def normalWordsPage25 : Array ℕ := #[
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x2000c001000353ad4e8000000353a0000001]
private def normalWordsPage26 : Array ℕ := #[
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage27 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1]
private def normalWordsPage28 : Array ℕ := #[
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage29 : Array ℕ := #[
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000]
private def normalWordsPage30 : Array ℕ := #[
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x3538d4e7539d4e753a0000000000000200000010000000,
  0x200040010004000d4eb53a0003539000353a0000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1]
private def normalWordsPage31 : Array ℕ := #[
  0x1000400100040000000000000000000000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c0020004000000353a000353a0000001,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage32 : Array ℕ := #[
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000]
private def normalWordsPage33 : Array ℕ := #[
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x10000002000c001000353ad4eb53a000353ad4e8001,
  0x400000000000000000000000000000000004000]
private def normalWordsPage34 : Array ℕ := #[
  0x100000000000000,
  0x353ad4e800000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53a000000000000000000000,
  0x1000400100040010004001000000000000000000000,
  0x353ad4eb53ad4eb53a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage35 : Array ℕ := #[
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000]
private def normalWordsPage36 : Array ℕ := #[
  0x4000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x2000c001000353ad4e8000000353a0000001,
  0x1000400000000000000000000353a00000000000000]
private def normalWordsPage37 : Array ℕ := #[
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage38 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000]
private def normalWordsPage39 : Array ℕ := #[
  0x4000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000,
  0x1000400000000000000000000353a00000000000000]
private def normalWordsPage40 : Array ℕ := #[
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage41 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000]
private def normalWordsPage42 : Array ℕ := #[
  0x4000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a]
private def normalWordsPage43 : Array ℕ := #[
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000]
private def normalWordsPage44 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x3538d4e7539d4e753a0000000000000200000010000000,
  0x200040010004000d4eb53a0003539000353a0000000,
  0x1000000000000000000000,
  0x1000000100040010004000000353a0000000d4e8000,
  0x400000000000000000000000000000000004000,
  0x100000000000000]
private def normalWordsPage45 : Array ℕ := #[
  0x353ad4e800000000000000000000000000000000000000,
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c0020004000000353a000353a0000001,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a]
private def normalWordsPage46 : Array ℕ := #[
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000]
private def normalWordsPage47 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x10000002000c001000353ad4eb53a000353ad4e8001,
  0x400000000000000000000000000000000004000,
  0x100000000000000]
private def normalWordsPage48 : Array ℕ := #[
  0x353ad4e800000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53a000000000000000000000,
  0x1000400100040010004001000000000000000000000,
  0x353ad4eb53ad4eb53a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a]
private def normalWordsPage49 : Array ℕ := #[
  0x100040010004000d4eb53a000000000000000000001,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000]
private def normalWordsPage50 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x2000c001000353ad4e8000000353a0000001,
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000]
private def normalWordsPage51 : Array ℕ := #[
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage52 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000]
private def normalWordsPage53 : Array ℕ := #[
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000,
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000]
private def normalWordsPage54 : Array ℕ := #[
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage55 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000,
  0x3538d4e7539d4e753a0000000000000200000010000000,
  0x200040010004000d4eb53a0003539000353a0000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x1000400100040000000000000000000000000000000,
  0x353ad4e800000000000000000000000000000000000000]
private def normalWordsPage56 : Array ℕ := #[
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x3539d4e7538d4df539d4e800000000010000001000353a,
  0x10004002000c001000353a000353a000353a0000001,
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001]
private def normalWordsPage57 : Array ℕ := #[
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x10004000000353ad4e8000000000000040000000000,
  0x353ad4e8001000400100040000000000d4e80000000000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage58 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x1000000000000000000000,
  0x1000000100040010004000000353a0000000d4e8000,
  0x400000000000000000000000000000000004000,
  0x100000000000000,
  0x353ad4e800000000000000000000000000000000000000]
private def normalWordsPage59 : Array ℕ := #[
  0x10004000000000000000000000000000353a0000000,
  0x10000000,
  0x353ad4eb53ad4eb53a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001]
private def normalWordsPage60 : Array ℕ := #[
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage61 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x353ad4e4000000400200040000000001000353a,
  0x2000c001000353ad4e8000000353a0000001,
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000]
private def normalWordsPage62 : Array ℕ := #[
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x353ad4e8000000400100000000000000000353a,
  0x100040010004000d4eb53a000000000000000000001]
private def normalWordsPage63 : Array ℕ := #[
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000,
  0x400000000000000000,
  0x1000000000000000000000,
  0x1000400000000000000000000353a,
  0x1,
  0x10004000000000000000000000000d4e8000,
  0x4000,
  0x10004000000000000000000000000000353a0000000]
private def normalWordsPage64 : Array ℕ := #[
  0x10000000,
  0x353ad4eb53ad4eb53ad4eb53a0000000d4e80000000000,
  0x40000000000,
  0x40010004001000000000000000000000,
  0x100000000000000000000000000000000000,
  0x1000400000000000000000000353a00000000000000,
  0x100000000000000,
  0x353ad4eb53ad4eb53ad4eb53ad4e800000000000000000]
private def normalWordsPage65 : Array ℕ := #[
  0x400000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000]
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55,normalWordsPage56,normalWordsPage57,normalWordsPage58,normalWordsPage59,normalWordsPage60,normalWordsPage61,normalWordsPage62,normalWordsPage63,normalWordsPage64,normalWordsPage65]
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def annWordsPage0 : Array ℕ := #[
  0x1d0f81e224da533ab1e5c46d8cbb764b179718cf3f38f1140e1e85d07a9c9e99024cac770651a915dc6159dbe3e4c9b519926b669683e1d8a681a87c4e75bdc5e4b341099e771855a60da41ad850ee51c7ce44bd86af4cc01e91a9e7b9584f4a3a3dd5261ec40d06c5731e5f8f5394b110271494a8e4ef3212998da01854ea61d230d0608a8ad3ac33badae428b810dcb66652928365655efa95e346830327e99af0d8c4a095fd369aae1c582c458f53011bf3b262bff3cfa1a90b5e979ac1d2d42ed6fab779d1630b00a96303a7039a5994e5d341e00e78a193455a695456896b3bc31d7975728bf6de91c104a4fc4d07abac8627928d91c73102f3d532665a96beaf4b8517b1a86622f69bd49f7e4df8890d4313cf4c19c57031c302708824e51a64c485d8accd32273a8aeab66ac3f1a0d9d5f162100666f6aa2cc3d3cf051f25951b595927a3429d1009b4a25481067e48375fb0a504159bae2dfd72d64d202c75d458fc6320ed0d75aad66ee90a3d1db6c67605aab7fc61f9b71a12cecec12185113a54f99dc7a41c07c2634eb9c10d0f0d12239b1098fd844a2182e443440b2324bb9bdd9d0fe06da606a17c83b1c920578d13064c54f40ed238bb9f04299fd20f090251649173db31b9432290558a63e7366ae51bd4591e5ce05718574bc9c9e3b55716ce018ad009adb113aac33507c421784844dbfb4dcd766452c3671ce37ff2d5196da55b4978b1c3fda51bc67eab367b5855a6fed28054231577980d6cb9ac2abae4cb67b460d36a3850e27449580ff116f5424ef129f96f23dbac34cd26d68ceb52084dbb0fac2163bc4c0f2838ead1546cab33d349de417ba1755a6770944e72e1d6aaa6d3ceaa07866e0a81c4bf24980948baba2ee4c088026ac7f27f62ca024b2cb062a4e61dd3448c2b2b35a7fb8e0c68740d637fa8582f67196e9923267339c8a3603028eea965aa5cbcfd966163ca7e7685ec544ff1b4253f1df51d61ca9e8eddc905b4365261aff2035ce76f41f734fa83528f46783a9a18ccb382a1a420c931543953a0b8e37ea6fcb58b019185a64b3e3817ac7223f9e083b3a8318876927ae65f082d66df5c1a2088a5a047b81a550d248d8fdbcf89771ee67efc2605dc656d13a9fde2a99bcddb90104720a0cc8dfa9f49750bbd6d0104f3adb2cd4d7293cc5d1a1a115bd251281e0291bcb66877a26167b944f401d43e75dd4955ca7b506339d3960eba1a492b1630268a4c00dad963aaa462e4f237acec71a26e94155cdb974e29b,
  0x4000c3e719f7b15f0c7d1cf0c49cf0512d62f602bf8ba570f815fa392d910faf2fe31ca28abbf292636cc90d418e47a9986f74968e69b974b0aa153952f0e5438d5723077542234c0bda1610a6580ccecda314fc6fa91cdcf63c9a97d0d16ac207d6830ed0ed5a3153dd4e27d33e86f410b0b475f8a5ddc51dd445b870f86db5af626a8bc01774d43a809af80719ca247748ab52c1914a3f6566d10043d99ee96124ad7e8ee0f23c9f611932e7a519837f3e1833368ed58cb640cd1a43a691c6ee83ec2c82343eea7d09fa020a3d5003997be7d3cad560c9192fc2a0fa05909126e40f6503f82125830c10c5d51f11cd521121b71047297a164dbd23540e21d304b0fb42c99af12c3019d9fa283e9b532c5d6597f89400bd664a230dda617a8f87bf900ced4871ec11906ff5f30963c5485e413f0e932a4983ebc08048226ebdd1ad9abe27259c1cc3ccb4d02a11673c3289234a80d8d758b60b0e05a1e06a7baaf8ab25d66b5c30af11e1d55d20bb389e51701e6d7cd9b062e72159a8a9fc79976098423516eb3cd86e1e9ec5f08a54371d82750502cc73812a4085b680eba8ee8764c361541b642c7cb25b72706112143ec13c37ade59d1ba8418eaa6d96b0ed2d8139fdf552219344b13474794905c17e1984910e3233a8f6c1908c81ca9970b026914461ca5b1a21f100441ad215c18b47b439be3bb5825b9f39bf49bca949d0f5b8a5a3b2462fc03721b3c6764dbf2d2004b1b678f807b86cdd58d0ef2282d220bb4a0dabcc9d8b40629cc0dd2a5f39c098ed652a299f2b5e192c71df0c0d253486fe0ebe9adc0847278e20839d0a9056c494664c5cb7ca6e55358e2f62d1f2c76b2494a6d441767a2f3d646444e47576d6133b4eef078a5e6be641da33e8e41a06c657279edbea95624a373161b2a6e10e95df3992fa1b4c8992bfb4be34b3c8774883730be90c714da9ef080f6bac9e26091b8e5fe4d8eceb8f0674f28d8bf3321d95dc0c043992b30ab0f47d42e694c18868f7c1192a6b05a1b764a6db9c69f42b25c8a64c4f31d46d8f85976909a73ac3164c9c49311b9ce48a49116173133e2a6e6e8aefeb477d925024af4d5e64b3453550b4e7831e9c63c122e8d12b536b4593ef9c2165180125c0a9b9c5165640366cfdb69b29cf9007ec7f50b7eaf6339cb911e04ce62e4a7a5a8c67e6cf0a3846a401a961f729414da7ad61c51fe8c0565207ea95e3901e135bad353109a0fa8e0a2a00ee5d17cad8a900f1d89b4b6634e46ddf9e29943968786626,
  0x10000000c815f0d7edce772149cb654dddf6c70648107f9ae72a3d05f5b21f6acf851263390feca560196cf0e322202cbb6a2d525dbe8c7a038d9fff63c1312699436b60364fe2b90f860ae1db25a8dc3a7a7633c92226944588bd74b28afbcda420f960e982247eb99ab921286ec07e01a3e154d41826559c4e0f0aef2857c6f4fa852268273ce39a545ed10692743814e87f8d3501577e466d55b1a4adab54ebb538f3904503032d1be035055322f7318dcd4dd50a793ad944a5cd8629c062ecbdb9e3464ab236708478b2a01e8f59ed0ca18283dad4b332308f9a325c0a4ce3f19f75cef419dc48dcf635d87da4691345398a7abbf5204329355f91d7478760fc4a673bea8c4ca80712e30deb95358434cf05cc239f2fc109a1aa1a601da08cecf2cae6e35272081752488c22a7c1bb2025b162881ad7471dda1819da2c7c88653096b26c4979ef3a16d72e6293502c33aaf6509e1a32f9c3b154a89987aa95b9461af4853b096353b350bb39101f33825535c51fae62d0c60d1e47b4b53a257af56b907dca4d898feb71b04c732094422c026e5c3baf800885e461fc155776331cc53a218f1e5dd6e981c0cd258f5b3124cb4702c8debb3a422f33841de8a1e0e24c354a3f51ffadad5a9c43c13b903e38f29efae155fbcab69fc4c4ccc874f61ac2329ecd3048fdd4652451b999226c7f265d81dc560d3d20693c9e832c82d1be6ce3230c73a8744f08a7db23f3f2a22a54eb0df2048be2cd66a4683b569afb6271e8ee0f0adfd5fb6b93aeda4acbe8d9bba6404e4893b0a9759281b6c6471b72ec019772166677ee028614434ac18168fafe0e238fcdc088d2cad24aeb23a47ad42baa6314073c1db87884e79ab7964240d63cc9ba0f06059904c41a94ba4276781a0795e232d844a862d4312b92fce286600dc9556be02b495b4405899146507b31a89ff33f280e650062d863074d8339fcf38bcac18f2a1685ae1a2eca7c211c37d595729cd9e984c5aa77c205697b831d545a6ea344574c71d220c8d52de88206c128bb1560435e68444e0902d18dfd9cb2049c73a521928814c6365ed824a554aab7f04e12882c638c1298f2a24a635745eb17cc66434f606be7e3c610973e270b4497dd02ec041c5650b051988e02005757c1a14b2d3e6dd06512f2c4190c33c2e64a46c02a57bd8c06c1771b8a4368a900582dab6691662a776b5067c6b137311edec11c3d7af298337e1e3c116526e693d95d3252836e742ac903b96c2319c315f1ac94f634b0222c007042,
  0x400000000004143092b4a5d2ec48b4618b032f797a86264eb481ba1aa7225b74dc3c968ecb03d1072024a954a0d9d132d69a8d02bcae9045d0fc3abc5b39dee17738c2a7d21511f5b39d8309ee66e76c585f453385caab1cd0756ed21361082a93d6a857a5be2306c71d8e42ceed55b228e660973bba0ad5cc2302846966d1132f29ed663b31fb0a408615c05191ccf6b2314d0fe347f1b56567172d0baa742cd8a50263ef2073af5f2cc81c4a1b2f74fa4570ad0469ef44825e71736e6654786284a6f9a05f20a5bd5598a78bb1cb00a6848330cab6ea81142398c4e7193c224cd43ca64a4a422f1c2a831e01775b3c16b46fd0b01a355f35287c93f19e490b0bd5eecab989cc0e823b32552f7604b9e8c3bc06a04114c849eba2c74901060554baa81879fb350e576048531421637650ef746694dd2dfca28d391e2907e4ab730be025a9c63cb44db0221fd5b262c28d6e97c285d84e0741068c91b353dd32d1ad265c8ca15122b845f855dec0a3b0a593f143dc17634f5036d98791a5d3f634d84b66cb297ccc91d627e51125d034ae363223270e5a3a91a0566281d48a2a2028c5f54b8148c6b4c1c49eb56319b9490496e0505d2b36f302723296c573ec1406ce0cee18a9f19fb98c0ed082635148dcf4ac8d98281423361b204e087a5ef658fea62dc8b8c6239a4770ca7a6ec004529f4c9b08b9650e4aaffd928d19e1595901dc429c94c4639d89d6b18cf8c434b64b520c0d2f7f418b5b082a81b11782cb21fbb80e26464d01f5d17939e1b58424a7033a78c211c03c9a4d533426822bb2045599536bc548f6e892c2b466bec507683471c60e9aa4ea83345ccaf93bf09bd9107d539a7ea09aa7f005f5776a3cac809a0051252959455153856ae83282bac7da4a19a25c85f82e9399505d3c19914f8ab5ada6b44ddbc2215e59358384513600c59b0a53deaac17060022355195a36acfd0becc5d62c9b64aaa72439d1a520f43f18c5a6cd052c909e17173291d9182cb055d7be85e864a87a6121d3f77a24c3db17aefd95754f70e15af812408915d3dff73c25e17aba668c2dd23da235ed0e667f102b75acfc3eea567bf79f7532de6161f7e28096c5a24b37822c450d9699d929091286b7cc226ab53b369a66ff61f74aa228b8ae44a053c4d412f251ea526a3f73dfa8f009cec9f7be649b04addf379d5263817ea72af1974d622471abff47ea09324913dcf1314eb9b3a41c27d85e925345e28b64b54c48a5645cbd95eb20a213286b2ab9d7d1052e8561d50df,
  0x1000000000000005c0a147804b341caa56dcc72d8c71c15a986bd12018e018b21174a04c3c969e5f85fd522ad3843c881db5a68cd528a6d7dba95fe47e4c6db1360fa17eced43be970bc7900240a048e583ced03362642e16e6a61f9c9b0117985b69a75420f65f90c865607901fc08bf5fe4921c4b739b42742c8d03865f1f5584a658e414476b4f047aec4c9868d7b00e9a6900acc6b9d283ca4932a8f9aaaed0817f0c220f6a180a90f434b864e14bfc99004a12887a2e0b38f080384de63209145fd54ed26729522733136b2d8520c2705a7ef2fc50e126037df8e5f1414c31187d9b3cc93a04ccaf806d243acf46bff3080fdb61329e60f595c3c0528dac91d13d264f31939ac3af02c5dbdb14153e9cfd54e473e0c1c2b832cc0a493bcebd4fa1886a7d0cd8eae96974df062e330d16cc6f3eccb86b09a47047e9092021aeb85f1d95d06154df17059949e8166b48b9023a70e2171426b2270f964dcf9de1abb9482d5260f8a0854f9c39105f99339415b6eef58a7f875044484d87538e3bb09f29bb760bab76f0fc8ccfa773551511c31b195661046b2cd4056e1daa2c3ba014e13e11d2fb62b5212814d36d271c93a27b058a5271f187c0cf6034899e390a3dc81c2720bcd9f5ac7dedc50d38edf6ca67632ccb0b903de88fac9ee6957183839a10796c1519aec90c4e42d0a278206c82f3af87c991692503756a56940ee4447ef4ec1406e2eaedcc4c472afea8f8c70e5d51466b3ae7d576454dc300d732a7d50af419c92361be2b105f5de9cf1d03b30e0aea816ca09a0e4a2c91ae40b51d03409bced2b871075598e9c58ca11b9d2d690cf03711944b6c02234bc933356a6484fd6ff48992e87121492b073633fab75cfd4482125b259d1d1968cdb6cb1898394e996b216bccb09e0fe4945e647b2c8f924c0765120a8200ee9298b28a383bf815cf257d82cb7f52875daf4ee8d5d9b101a668d672623992b27b2ce0abea83f5d189c603e8c3e8e963965ef785f2b73c975f45428c2053b7d0552aa46dccbc6b6da4ac7c21599ef0826266665f0e5a1c8c8238eec768907b1e42f0ddac97f5d7311231c5958d7c84ab613d8bf54657fed104c9c60fe64608ee0822661b9ec7173fcc64559c642a5cf85cd7d9ca9f4a5a09d6721a3ecce148ac0f810d70647a023cb108bbe6a7b9b0c92228e519ebf8e30a2c6ac5b25415cdbc10a21c37da240f01e49b47ebf6445ee1174df11c384499b11f1bf0bd4c4b48f059464439f9341d129d96947276406cebce1b38b3a7737c,
  0x400000000000000000528b48ac0409f35892a12a422df0cf20ad21f11d468c168ab047de6a4b5692526be382586d5c66750a4c4c986dcd18c87682f15720e152add2107280421eeb9a7a187a365f68b53679fca5d22f69e2c8b2a98b0007688f3b8b5c237bada73b1c058e83829502d72375747088b0356e324741feb82095f4b2fdc776301fb177e0e1a9f4d50c976ce9893f4a48751c12dccad1546a2268f8c96a5c48f4223975409b5b90d3108020f7769869d1635dbaa1009723ae6e90cf554c6a43a60640f56f72c5a562915d7f8cb4aab9a05c80cbd36acd80c8d301460d471a8de9f3eb2a38625a0cf0ab956b1980def2e2c7606661dee999551897274df7d54fa5365843647e6fb81a4b34795629e03ee570dc1fe358694df6acf3687ec178ccabcce47f7265a856ca48a75a61841d1967591b3d72445e63cf9fe0188533604808632f2cf111e88995eeec9a51a3a6c7065abbb4acafcdf944ac428dd2ae8ca7ca5457bb58513c829bc47aa5ce827a992439f0fe614ec870b6ff02a21dcdc06ed4ec47608abb397a8d8a29db535f4934a107d971a63422f6a26f87b4468ec001079c5ec03aa714d70621625933e62d0f59c0a1a18b5b91a4bad3077033d9d169d09c5ac44b1b38fbcaac85596b1cdb92cf9943b3684cca2804a0286ded88c018eb52252208c48706a84888021c6e1067cf21d5c38dd084416577665e17b0156a531cead20511e12bc300524e52d0eb2d95a83a94dcc89318e520c447f2264f08bd5b3e35358e6d364985b7dd4a7ea3613249d949a749a0becb2296fe7b5dd56c49dd281e795ad32099af66730aa03b0566b3c90331db12d31f16b167c1320c44b41ba69743ab112598006f5a3e5a61ab728d4c14a7b7384b2f4b4246eeeac549a9f74ea07634bd987780908ff745e78067dd6052ac1ccd4a4913e5068e89bfa0d094f92c883d7d02c79660b72839aec8c8864b14074d13341c07440640981f52467a5b2f494ae5241f60c994d8c4e77db0c3dd2c91df8ad29b8bb6a662c850e2c5f1cafe05a9fa04e2ea361592dfa4172a8ea3f22b784005dec7be35164ee6f48e5c4a9b2671bc28ba09832798f13bf66e155ed8094e6ead26151e09460e2b4c189a6ebfda49a88a4be410e591635386975dd54290c28a6d19355613ad6f708c2c1955ce0f57397e06c4fd2e0d923b432192d90b1c8f0aa445f308530149c7ff59a22d2051dd3b5ad7027f0593a6acbc3e8e48b8412c4342ad9ab7632a04ac0cec84ae63bc6b893dbadfc62467c2ee2527ad16,
  0x100000000000000000000088eecc6b8f001ab3273807b0a25b84752b1a0f873c104a6e0690d49b90094a15e2d36797f8a6b7c4a6832d3d6b63921e7b704d9739aa96c5ba4a7344061e658b52ea897f1ba54970e348af28a58236ed008e260c86223d9224822714705497934183b3c33240c0c76727ca6e9a28a57226ba42330ff2f95ba45f986aa9177b6a28207b1d642c76206489a7212f2f3ff21fca6977d5056929d2c64cc69c312d4e8d7932c508a82e367b021fc66543bca5cdfce6b502f8004f14dbcac1ca1890716bf9724b609ec7235706fba638706a122af262ae3eaad6693bc48e18d57a8b926b78c7484b1d142bb2fc018dc54b45b5c4e234c222c785818be89ed421b6e253f0c0a5af9b48ca826d5aa44d2bc575eddbc50156968bcc9fa980e6c18973ea52c24cb2719051c47111c5af9fcad4752a41cc544006927f18b12c5b3a6804c05f0ef74082927c579da84a1409e5fbcea991ecb2f8ac842092697850a5b0fc31a6f727a411f2852530124011e24f4892e026ebc714a9a3977c24ef7b7a2f6bf82305d2ccbf8b4a6798d4045011a2cda6d0b021cd19438016fe164753eb6b2956825a2dc6502cfc6aa40f1f267ed53a55b8c7c33d74548531420746c505c6a2cdfa21d6dc05abc5d95d0294c5a9b350322b40f3066c3f7c8205875e4e1a45895275e0505b44e8a18368008e042d9aa84a63d80772a3d754748e037d08d31f1d13c2349db843ab36852dcf616f5cc451f4ce2829a6546a30e12a3f45161e81f735b42ca35498e57419f510589d33908b8c4754f19c694a61cd1d9c03c0a2c7783f69e1e38955add18a755764ae02c3c084897056409b0ae3ea1c8fb8a599be7a838c3f40a4e2681196df4375e97a5a15c90cec5ba65908df3270ebfaa60ce762aab3fcc88dc68c3b3908452db29ef12cf7915df62e8efce11124d932c496b617a8cbaaea6a4a33b06f400cb5102949953c80f30575aabfc4cb3c7a124b934245b286a534fd06f95442410cb4af525994ca9096945c66091f68bd198251d57c01e4bd40a6164d73e64de03003b280135fd4554a74228da198ae1ace99ce453e2cfca29a7d388ca0538ff3191d7b17268b0407c14afeba388ec8444101112d0a404aa6251781c3bdc1d51bb12f19ffc324590136639870670c42eee530397a4dc21ec8ca1b328ce9ef401ba7e49d10b8319a6fd744868765bc62873846932376afb71811eadb3b6f02c657ab4a274192e900b8f2a8be247e2acc4156b8e4bff1190beb5bd2a378dbd44420a658a01643ec,
  0x4000000000000000000000000b862c49a1dd166c3c123d8d5d67d19d85434cbc7674a72b4c0c91d4a3cac875d30e6cf9aa17b16898d33af9f18d72414d1a2fcd771b48cea46acfc603cf24197140732c99d9031766ec3d3ef9c4270a31d0381eabd2236d8d5583961d91577750e0ad0c6eed8f86b1ec0f2a2882653966e012a5172cf1069c0310430e4000e9129d798cbac0cbe30aca147c18cce6ba05c749c137f2e01455530c807325832e19c8471e5db1bc613c56ccb828f30a8be4162dd065c9a68b2f60bf849495164af7b63ec40cf26d7d23392281051b75722d26a3325ef9bc09cf89260f3156a4a32bf5d83ed0c058f63dcd3053c0bee92cf11510262d13cb9ee6548d152c29f2016ee5a70096650ca7a9fca0cd74d40075b5933260c87c1ae2e8324ddd8e3eff86b150e23f3688bc181037b859a75085abd392b34880c2b2e83a4dcb0324ebfb87eb2dcca7e92d2b56c9b5951d6f207a986c8d03de1fbeee507752ce3beeaf7ac2c5c4196e8d7b9c9c2931194c0774e37bc93613a4fcd65180eb3073aaa801c6c23af49fae65b3cc1121fc9c0845f0bfd4bfe734742a24889a894aa59174c8d81c76c3dd3a287866ad1a0aae2721283677de23162ae97841c93d76e0699d7169933c3719097ee06e4af67402adde26e795a2a1a3271fd6f1dd9101da4c0c18dbf8640d61a6a807462d1b38b5796d3fa65965e90b4d2d217898a535c3361df277ac59818a78fa305971586bd1e7110a9391a7b4443d5253c7834db1476c6c5c6cb3673d4685b3121320384c44ec55bda016d2062c4fbc4dd539f67305694862fa904d2c73f697d9d2aa006aba2116e39995085d04302def9142fb1c7d33612fc659e48d2cce2b3a38d6a8b470249844c268ebc3658082cb32cad806ab8ca7203eed86cd24130795d44d04603c3c129949b1266141616b511dfa4173e0e83e3f6ddecb0a9459517c8c940bc4020b9c3b14c850a7bfe8b847f5f17b427d41019a040cbc2714d0288aa82d91b9102c2b05b59f3b7d19338a7f755cd4cb225646914ff77b59cf61b58de27d95647901c6e86a25f4aeb4283d44825b7e0581690c1a2fa3d1a3f852c64a22df01b381d0e7a4086d59918158d3131684e38607af7afa87cea1eaabff30bc308cf471ba3961862d6d66ec6d86deebee3131c5b29f6189935f103056eb3a51b6d3f02ec22a50ec1b32f6c506c55eaf66fb923b7c262d3ca90a946709c5a57616313842df31b512495cd28b23a89e691b6803b9df06d48d42629a1fa8d0bd02bfa6b6a7f1715eab5]
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0]
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def nodeAt (i : ℕ) : ℕ := CriticalCyclicPacked.digitB 14 0x5ff885a030b276a6b677c30654d192c8170cd16f3a4de4d121ebaa2d6cef3ab49556ba8986ba75deca7fa3c1fc960325c992c618e1b8599f76428ad2b0e76b6724b67a810d46a5f656d2a4705da7bf0f838d098e2622a8ba96932e69f606ebf09604616c25c795e5031ebca0f499140b20fb05a7f4d6420a7a7d39c7b235004dc8ab3de5e45a747a1876e3b093ceb0a23f0e5c0999c8d0760b5f8335ec37158baf49f4f9200ac2f4b6ed81eb4da544c75e62f1f324cf70c07d68c16e402be289591666a79e3e8a3323555b5a9c5d7cfae6d2aa0e12392acd561ac0273937ee9e685c818b20705bd3c0d6b60e5dbc2e0efa77fa47ad54411d10f09e2b33c98948afc58bb0e52a7ca9018215dcca1471db4fc05c13a73fad815f6599e21cf184a98f18200a4df528ba22330a673f06e1bbec619f627f52b5fbc08833741d69acb007256068dfd4d950a66540bc2bc1c74e62e31991ac579070229cc0800437cf4ab4bca5994e5b0cb7a454c5026898569497b50e203592e9c89c3347c8880126e1ee2bfdcaf6ecde3358a4717bf99f4991373729cb6f866cae13d00531a790806442c8216d088f32f2250107434d1439f3c7e5815941d3eaf0edc070055981af126a86f48c3a3101b222475b1284f71b4f16bbb7045ab63c00d214acc63ae1c8636f9405a507029229dd910a85a348b601129099a7c2d4435ec03ed3eb9ee05acd5a18a738c0f84e0ab668c734c8524c53444d2a7e8821ba32f143e888131a5bc857f254940601078310cd7aac12d994e75874fcb8239f63d3c44513ceda616b2dd1fc8ff384ba6b019add0b508df03ab5e8c3571aea15a6b50638c6472b5a434ee1a9ed7ec03b402f88b4a5f10504da853a79f1759ecebea54e84adaff57268a2a0baaf85183aa147ed2f640540e692ae141842427e5ba2f2c8417069d6c92d2322e84e0012e7d0740977fa6e0594554ad8e80ad1295cad8cf0b99ca749f2fb0240a2940a5f3b9bf1056e45e48db2679bf61e44f6d45bcaa5b3258d40805954abecbaba1ff2ee50d6b50c6c62566150e429bf6d77668c78e1546bf4d1295d304bc9ab91234577896df5618cb93336b22a87ed35150eaa6b15fa3e76c723ec68decf46f22fbcc5ca2f6c3be51b8f89c016b918a6a8b061e1d1f1f583448c1b8d6ce07d70b9cacb97d63e0a2f897b936d67747d363a538ad27519f32d2e51ca0f1ff7c1dad1c55f27055d674ba8a1c20aa8d0c44fc8cb70cc91963d1f209a578faa8f453fc3fdc53746f23a4b892a66357a3a95d3b1fcd0dc4fcd1d12f9 i
private def packPowers (node : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packPowers node n (x*node%13627)) <<< 14)
def data : Basis 13627 4542 13 528 40 8 where
  bits := 14
  lane := 52
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x8514ad00568d7a3bfa9cc7f5d7f1910f31c84065652d51c080e061b52b7a94814a61ea4631ccf5e402f236b485d1ecef8a4d0026801346b1886f2d7694648f6220311869d82bc66677813bd49474c03a6a186651983d8b80c5d4598f4047a377a9a814d474ea35ad07665d72990a91d4736039bbc1d9d75cc642bcc667a813d4746a354bc23b1d5cf5ac02d6a11d8ff5c5aacf654032a36d1c5478a03c51c800e46ae90a6a8066852de016f5091d2243cf0b24d949146f0037801bd404747ab9015c8dfd219d503c4d20c47adabc3d03211f60690523d66330119a8799951f680fb47251e31b8f5da02ed1c1478803c6163cb00658032eead31f483753f4947547d69a4088f53c1fadfc8174ab3bfa934c741d7975ba6422474f0ceb81adad3174833be693423edd5ed25947d46e60373bc0932f5971d6993c91ed23947c46e5ab5f658907bc28f4a81a5477a38fa9b47f51e980f4ef0eb73ada6b6866f99891f6244ef0bbd2af5299fa924c739d793c61ae1d31af0219d2662eb2c92e52411bbead9200a454022a3651c500e28dc006e00374ff4927546f13768749ebbf4673f637ab0815861f1960f344841ac0d30a62ca46a02351bba8ca49a024d1bc6223cb6065bbd7d9e2422f0a532f1c3528ba93249d48f6a42f3b5347a99014c8df5219a8f99991f6a44f1cc5290014800a614a45e022f50f1d252931be75dcf1824dfd666aae669c7dc6533cce93b6a98f3e019f1b6d28547ea3931c675e0f184833ac06b5b4c5520c8e5521c8e5d21cefa24d0f0fc82f4abf553aa96b4fd99eac805646d290b8085d4398f31f175f664401220091855d82191265ceb29ad819bd4b86a574bd3c03adeeb6a930473fab8c803d7f80bfd456a9dd945274013a35da99bcf1da6f5d11d86ae74c1bc05d9f99211f2eaf492c98e7ac601631b4f5d802ec6bef1f3d3493e98f091c758bd6bc75d4a56a4dd91d272efcd32862d996804b46cd1e04797abb815dd4a524f1bc528801446b1ab45304018235fd5a6aa8669998604c3bcb2083ca920f245b48d51f08e4756fd6aeab092a7592f15d334f02eb7c930d2426266b0e66cc7ddd7e52691bd2432635eb16058bbd14c900648d818bd4b06a534bd18afd84eabdad4bd0f4d2f5671d5193bd89476c03b6a18f3a019d1b6c782f25533c8eed22147b803dd41524a8e7471b1e2bc96679013c8ded21947b46e51e100f08dc756bd6ac75cf2424e5d66990491d18dfd866abe66a47dc913d233d5100a88da3c120609881ac2d30b482d1eb479d1e6ef87679d733c5e937ea971fe995091f758d496ea4692723e7489bbe9d9ebc74677f639ab099a9acc19b74b83c01209eb00058002c00169fbd8f476f1e5529c8e9d21eefa3d220691885d8399131f275f6f18f68a03451c400e235af0419d34b918add84d26c627bcb8f4f01a7a8c014600a3baa05d51d88e3bc16f49f6a290a00851ae00d71b09929ac819b54b823afd5ceaa9ad419bb4b852060103bad20747ab1e73c98939bc41da175ce642c7c8f278193d4c00a60053ba7adc016e00b7503492989a919c73464df62490618d465af62b1db3c92939809ceee24caf0f99d91f8a450022801146b0035a80763dd7152628e80074003a355a99764a646a4771cd9938049c6cc64abcca67aa4911ce6ae266b6b30f42c848f2b8195d4c18f74b23bfe05ff52daa83cf9211a45c8f7d225d5098f9ac699b492298e291c008e00474ffd676aaef3ebd4467e763cf1b24e14918048eeb8175d4b18f6f30f696034bbbf4c87561d6a75b2f16d3354842395d5c18ff4b27556f13f687ab30159a89999604cbbcb4c8d20e624c7b9d7d3c63ae1eb6c05b6a28f3a819d4776a36f3af69b1debc94678f63a031d1c2ef75325a97f649ab119a9d8cbc6b4cdd210ef9c8246557628645997404ba379a9a999e921ea8c0546a254bba3b1a9c52f8017c6b34a018a14af8057d4223f4f08eb7fadac814f29eb9005c802e615c7b2651eb24059238063052c2016185c6573cd093b759b49751f5a8e7644f1b6b88f4581a2ef653251c300e1a85d2ecf00a4d4026a3671c51933d8900c48db18bef2f3d3c93ed24947cc6e5d76990c91d52388e6bc18675198bd8bc76d4a5ea4e0527526f127686f1d768c648bcc94d0c70fd77eab71ff99511f46af54c223b4f06eb7e930ea93ad36b64f446b9d4c76a5ef3c3d43213f607aaf0157a898144ef36b74f44eb9dadbbd12f51d352f03d32bd58c753d7a00bd1afc77f4a67550f13c8314ac0056002bba66718138ef30179a8a9996921a3e48f418cb4b0d2026246b0d4c2ea5c927d23dd5152528e78073d4300a1a83d2ebd56c752f23d33bd59475403aa3711c56addd9652751bd80deef03d1d212c7b0f26c83af2b19e6f387699d743c5f20cd2b0629d2beeff3d2493e18f065bd2d7d5623fef093d29ae819c54b8a3b001d800eee9bd19da83c7920da45a8f7c7234a398a31eef5f51d980ecef0a4cc0266a0e664c7d9d7e3c640632385486a3971c6993491e98e091bf58baab24a948fc6ef4a1f54e8ff6a7af3d19efd8eeac292b0095a83763f49c754bd69c75c64f3ccc93b5247a9101488df3c1493598ec0476a1ef3a3d4206a1886658812c61dbcb3da500d28db806dd42d24b47cd1e862399631f4f5f802fc6bf4a0754dd69d25eefc3d23212f6071da193e65e47d6913a3dda9dbcf3da700d3a856b3dd9952768e8a3c801e46b690aa3d91c8a438021c6b864a197666001300098004ee96b6fd9aeac892b3c3a936c742f23533ba98a4a002500128d5806aeec99c7acd01668e023c3d5d80aeeeebd1c67d3ce3ae5eb6e05b752b493d1f3d4f00a7a84014200a1856657012ba882497d642405d5f99011f1eaf4057a37fa9ac7f4f28eb8fadb48151ea80f5472238cf05a4d68fba3d1a9d52f88ecbc1b4cb520fa8f47ef1e9529e8e9ea700538029d40bc454cca3ba01dd1b8ef7017ba8aa4991cea43b1cbbc8af4d99f804fc6cf4a0f54e02a7512f11d332f02d32b483d1ebd4ec74ef23bd36f52f6a71df1940f3348411ebeaf12016afbd9747731e575f0643d2cbd55c75264eeb2292e00971ae992891e3c34061a3848f118c9d85bc67da2a4251cb00e5a85f640906f5811d5eae60573bd093375974973bf09347597d6c2409d5fbc54f4beba1206eafe92cea91ad35313a976b46f43769f49f754d494ea45ad0f6660333bbe932ea9492998e60473bc89333c3e936ea96929a3e88f43c1f20ad2af47ff53daa8bcf94d2471090d7584640761dd705262013185af2c19e74b9bc01d9f75cd498ea47ad101688e03c1520a8105472a38d1c6478a9114730039801ceea24c8f0f8187d4ba3f9a9e99a0921f58e9016a7bd9347711e56aedd96d27547e2392f05d32cf02a4d51d080e861b995f1f4d2a46297612644eb1dad7bd10f51c850656d2d54812394630f616030bbbd4c86a5f4bd755c63f3cc493b18eef30bd3d4d46a654bda3b28f2807946e46de90bea811fdeafa057d1d5d4e18f865c197f4b67558f14018a00c51b000d8006ee97672647eb1f202d2ab47fd1e9d4ebc4c676bce067b52e7a96014b1b43c7f20dd2b0efec826f2a7692f1dd338f030181a8ad2ef481f53e8feea7a928c73bd79476403b237148600431abf5d3aad6b51d99f5ca90347291e3244548ca39a01cd1b8622196265f6b2af4299f29248092618eb07ad7016ba8a2498f0e01871b6192c65dbcd3da600d31b075d5d6e190865c997facac80cf29a4e88fc3c2320af6031d9f5ea9044729ab819ad4b7ea571fc994fac9480c0406a1b4bb5207a8f0147a8901448df18c0f2f483f1ebd29fd546aa54bfa3b3a9c6b494c4c709d77bc60f4c484dac13d05ae6f6711dd6ae9d96bc70677d2e5d5698fc91cd238626196465f762d49bea491fc2451d61f5ae9026a7c6683cd9210a45c022ea0c925523c8e6d21d47b6a38f3b019da8bbceaf5099f9ace99b8922bc36676013b1b3bc7ef4d3d4bae924c863a996e9206a8b4bed20947ac6e4f206b8b4c6d20d47aea38926bc38676198c660bcd54d123bc6323cbe065f5308fe757cf1524de63b47c51e800f4007a357a99814cef3a4cdaa53cf7ae68173476188c658bcd14d100688d83c1120a6b0066c52e0017000ba7f249348f1898f2e01971b6992c91e52391bba431aa052fa017d1b5d4d18f7d87241748b3bea9344741ab8d30662c811661d010e8dd6a69d92bc6e677c7e34a998a60453bc7add016e8e06a6b4bdd208ef9817cef524ce63ac7c4f276b8ef45bd47da9a4288f63c2006100308d67568f14818a620a4640232365485a3968f1a3cc8f35223a8feb43203f5ffaaec7fef293d39ae899c5accf664033236d485ea3e051f5268fe23d2f07d32dd58d2566270113a876b3ef433d4693f23f348a1896659012c8de52191baa4311cb6ae0f404847ac101608dff56daaa3cfa067d1ddd4e52511bc6ad94c1470803846c3ab4eb55ad9766a647a477aa28151475003a8d6c712f21d33af0319d2f37d345d5998fe047f521aa7d2fdd575255a9176466468123473988b1ee3c9c064ea2dad03d0d21247b09127586f1576886489975aca7662f1c5338019c6b4649f62290600831adf5d490398d31f075f5d6f1908f318198ef6017b1b5bc7fda36accf3fa4f3aa66b4e66ec7def283d39213a45daa1bcf5da71924f326b94670f636031bbbdd9d52788e8bc194cb470d1e24798911bc2dda0d27a6282467d62a4051ca00e51b100d88dbbc12f49d34ef03bd26f5276a6f1e768cf1da4e28fc007e003f4ffaa6c7faf2919e5d8e991891dbc33da100d08db756b495d1f4ef8eb77ada816d475ea36051bbcdd9dd278efd017e8e0ea6bad224bcf0f24db49151f28e48072617eb07202195265eeb2a92e473e90eea8292900948d998be045f5208fdf57c900d22a625a4668f823cfd5deaaa05551d48e398c31eff5f5aae7654f1beb892062456f0bf683ab2eb5492f98e91f1244c636bcc067a52e71c11931d88f5c202e1868657997d1f5c7a26516b23d9880cc61abcb2679eb38059c6d464af6231daf5eb1d93c91ae3531ba97a49faa3c7f94aa46fc90cd230625d2bceff24d34911899d843c6720d1957d8a2418f0a01851b600db1b0bc7d4ce6a626676b2ef42bd4667e813f4747537d692408634996baca24b8f0f0187a8b0145a88f642032186a657a47faa2c7f8f2901948e198c20461874657f629ab019a94b7c7034a298a291a008d1ae477e910ea83ad2eb6493018e94b1c70064c52d0016800b46ad1df479753a63e2472f0cd33062dd2c0eff48271eb1946f33769749f3bf493498ebac624b6f0ef6851de00ef1b152828e900748d898bdac4bd074d2bc0e674c7e1d7e75bcf1724df491754663e811f47375374943bef20952ae8ea6a70667d2ddd5652551bc80de61b47b51e780f3d4700a3a83eb3d203c7a94a7c6fb4a251fb1b9bc81da375cf498f54a02a51bf1b7d285d5398fb1f1bc9dda4527c013ea051fa00fd1b1c78065052d2016985c917d235d5118f9d873c689383c4120beb01201eafc057ea271fb194ef33bd3ef533d4e93f6a9af3e19f0663d2dbd56475290f8087d43a3f5a9e764cf1ba4e1aa5d2fcf0124d463af61b1dabc92678eb37ad8816c61fbcb4f4eeba293200991aea42b1cb3c8a939474403a2370f04c829d80bc654cda3ba8f2c720f224838916bc30675d2e4f006b7b4c6520d1ba478491118d9d863c6806346d91e0a4440222364f046b7d4c66a5e66747db1e8bc994cf470f1e2529b1bebc846787639d713c5dae1bd15da819254b3a3ada9c3cf32117606644812261d6b09d97bc70f4cc84dd81d26aefc99cfacd480e040751dd68525e012f5071d2193a65e2482f0d53308ee7574f14eb85adaf66b1dd3c93ae36b6cf44a4f6027bbb8f4701a3a8beb41203eafd201c7a8651997a04bd1cfd4deaa2055187bd8347691e52446636811b47351e3a8deb4205a187e65847d3abd6b59d9a3c7206398831edf5f490498d3ac56b5dd9a52771bd99300498024eea6b7066fd2e1d5675a8f16818b476d1e5479a3908f17576640012000900048d518bbd85476a03b51c7a8d01468df23c34889895ac3765f49d754c63ebcc467a763af1b19def383d41213eb0520201011b1ead4056a37f1c5d28cefda4d28fb807dd43524ba91249c6393cc1ae4d31c62d3cbbae4a4c60263bb805dc6d664b0125a87f641ab0d30262c6b114c30061a81d2eaf0099d1acd53108ed757463ff61daafbcfcf5124fc63c3cc320ff605aaef6551dc80ee61bc7b54a823a7d5ca40202018614ad8056eebf673ab26b5466ef6351db80edd46d24d47cea39ad099b9acc99b7acc816661f810fd47ea9f1fed2a947fc6e74a1bbf5d9f1920f324840916f5891d6243ef0b3d2a93e474690f23db48951ee8e46a6d4bdea5a052d1d3479188dd83d26bd52c750f23c8394ac46fdab6bd0067c52e801746b31df75ed499ea4805246d090b7583496989c919d236efaf67b1ddbc93da400d2006985491798dd1f0c79fd7c6ab94c04707ab7015ba89a4988f9bc21da075cdd6dd260efc4825abff65dab1bcfdda7527da92bcee67bc7e54a9a3a88f23c1e060f52e029751263ceb19ad799bd1f7c7a34a798a51ef00f7a868143474988bac324b5490239bd5c4755ab9765a647247748e3bec05f6a2af3a99ee9246a8d4beea5a927c73b4a451fc00fea031f9f5fa904c729d78bc614cd8066eec7673d7300b9a849993acb6b60f444849ac119b1d8cf5c402e236af0499d3acd6b61d9a75caf1799dd1f8c7a3d7c80be61a47b491298da91bc7354a423a5d5c98ffac6c80af2999e604f3bcc9335243a90eb43ad8eb67ada016d1b5478203c186f4adf5548ff98d11f06af34c218b2659eb2805946d4036a36f1c5528c8e9521e8e5ea6e0537527493bbeef48bd494d4c711d77f5b9aac99a7acc016600b3baa932474090ef5851d600eb1b13c7dae2bd1667d013e8deea6a928473bab8a4b00258012ee9d31ef023d260693bd9add99c004e00271ab1926f327696f1df68c909522e8e66a6e667c7db4a951fe8e4ea6dad23d0e0687531d68f5b202d986804346c91e02443d6180b0eeec81ef2a3d3a069d1deef83d21212eb0492d18e7d86a4171ca993691ea3e31c8f5e202f1868f2c819662101108dd756c63fbcc4f4f6ba2f46534d1c44789abb19aef36bd4067e52e91c12434635f618905bc27da0a424021236462f761549b23a14878043d4180a0eee481e915ea860543bcf20852ae015750863c996faca480c91552348e698c491b18def303d3d213c7b14a80054002a3551c480e261b6b08f4181a0ef64822916008b1ae3c7c063ea2d1fb47a51e700f3a866b3e66e47de913ea851fe00ff1b1d282efd53288ee3c1c060ea2bad024bbd65475a03ad1c7478bbe14c98064eec6b714c600631acf5d402ea36b1c53c87ae30171a8a52ef1c1528a8e9471c038ea17acf8167d4aa3f91c9a4388f6bc2067552e48ec18c74b0bbfd4ca6a6066752dda95bcefda6eace92b6a90f3dc846656812b473d1e3d4e80a746fbbdcf4824f7d67240748abbea673a48daa33cf693ca3f201f98611eceaf1ad653151c280e14718038eeb0175a8a7642f1b5337a98814c61ebcb4679f63a906c72af2299e292400920049853ac16b5bd9a477491098d9ac599b404da37a8f0c71fd786ab74c03c0520a01051b200d91b0a42c0216a0bd8fc76f4a5f5508ff757d4966a466668133474188b4aed20147a803d46c6a314bc005e002f4ff1d1d292efdd328f028181476803b46c51e000f0007a7f013fa88c7ebd7ec766f24768fd73eab51ff80ffd476a9ef3e3d4406a2388f058182ef553248ee18c865a997e920ea8bad324bd4906a434bc98afac44809abf19b0f36c842f2b533fa98c7f3d7f00bfa84c7e9d7ebc64677763949c46f5ab67658f1c018e00c7503d6780b3d4500a28da006d1ad477e03bf51baa7a4a7aa4015200a9856917a3dfa9dc7f6654012a00951ae8e26a6c667bcd8f5001a800d46ae035751863d196fd8aeac092af5931d675e8f18818c620bcb54d023bbd5d475603abbc26726b3466df63490698d491b98df1f0d2a26296b0fd97eac720019514b5005a8d7c7134a318a2f2e53411c3eadd200c7a7d7ca4120209861ac1d30af0199d204e9878918bc314cc00660033ba693223ecf08a4d8026c6baf1f19e0f384843ac0eb5bad9a4c08faf57b1d5bc8fda3eacd20047a7abc015e00af5031d1f5e690423d5d5e190065c52d8016c6b2f1ed33948446e9ab619ac661bcd5da6192465d762c645bcc7da5a4268f623cef07bd28f5281a9477c6e34a198a20451873d8300c1a84d2ec62bbcbaf4f19f8f39019c8e1d21aefa19ce662c7d8f28019400ca35a01ad1b74783be1208eaffad6c812f29d33ef033d2693e23f2f08d32e62dc7be65247d09137587496bbf0673d2e3d5680ab46fd1e1d4e75a4f166b86670813861e196065f52d9a95999c04cea21acfd311d57f5a9aac19a74b7bc00f49484c0426a1c6653cd7ae58172ef4d32462d7614644f62003100188d5bc0fd9feacb2003ca520f0107a870143a88eb3fad8c813d8000c000600031a9f5d29038081d43759f4977549494c6f1d76f5b91d7a43faa0c7f7d7f241348b1896f2df69490998d6046bbc8672998a9214738039c6c464a7622f1a53371c399331f375f749a3bf205f98811edeaf2057987d1edc79e65147d003e801f46b7533494189b4af5201a8ed2f148200411abead12006afb4c2520b1ba3c8206418834ae98a891a3c32061988204418734ae18a8659997e04bf523aa7eb4f20452ac0156a05d8f99191f2a44d1cc478dabb3d0293d009e8d9ea6805346d11e06aeb4c1d20aef999ce04e7524f126b846707635d711909d87bc68f4c81a66218110ef1c82065552d48eb98c71f019494b4c701d7775b949846f3ab66b5666f0137a88814461e760cf19a4e08fbf57baaaa4a91cf243b48c51f000f8007d3fa3f3a9e6b4a66ea48b1ce3c8c0646a2d4bbea591fca4520229862918008c00469fd4ba6a586671984f356b95d9c191f4b375574953befade4816915a3de8f3ea751fd80feef13d1dae7bd18f5201a91b7242f48bf543aa8eb4fad94814040a37401ba361a99d2f6f00f67e033f517aa78153d4a00a51af00d7a858142ef35323a97eb4720419534b518abd84c769d7abc626776b36f42f69f1ded29947f46e71e11941d8975c26426b1c66d3cdbae5a4c68fb23d148900448d718bcf2f24eb491d1f2ef8d32662d8116ef1f676908a3d801ec6b6f1ef68d1de4796911a3dc8f3d223d5080a8619995e04af5231d2f5e71d9193dd89526e8e86a6f4bdf55c8ffd229d50bc4d4ccea61ad1d312f01d32af0299d29238091d43f59faabc7fd4aa6a50666d2dd4816a3bd91477003b801dd40524a01251b31b775d949946f4037a36fa9a47f491498dbac5a4b68faa3d11c86adf4c1755e63f47c71e819454b4a3ae01d750c63cbcc34d098b9ac499b3acc6b614c58062eec5320019000c8d552148e598c40462376f04f680034001a000d1aa621a4648f818cd4b0ea53ad16b63d9a80cd470ea33ad06b634c598b4045a3768f0a3cc01e6a0a664a4860243bb720799551f480fa61c2461d6275aef16bd3067dd2e8f00818062052ba015d1b4ef6eb76930a3ec01f6a0af3999ee04f7525493a39da9bbcf2f50d35262eeb1292d8096eedf67490898d5ac5766064752cda953cefae6481a915c73264deb22059187dd83526ba92249cf0e24daf1019d94b94704038236fd5aeaa892a3c3a061d1daef819cd4b8ea57ad18168ef4817a6202463d6280b14700038001c6a8649997604bbbcaf4799f51f980fcef124cc63abcc267a6b3866e19886609981acad30f482f53f1d3d293d5400aa00551ac8e2521b1babc826786b374c43c0720a195665f012fa8847ebabe24b2f0ed33148400420021852656eb2692e23eaf0899d5acd7664647762149b804dd41d24aefb99cf1f852a60153bafadc4815abf765d49d6a49d91bc6dda2d27b47e51e91b92430635d2c4eff6b7af4519f3d8f00c7a8501428df006fa8247e89143c2f20b52afa9447f1abe53091c22434f0aeb80930f59602cbbbb4c8520e0107505d6799051f200f91b1a42c8f652251bb00dda85bce7da6a4271cb1936f32f6971de994091ef58d1d647929118088eed8176ef4f678033c6c14a08050616d2b54802393d5c00ae005750063c52c801646b290a808546ea38b1c63c8806446d9ab599ac04d6a21d9075c5d6d990804846cbab524ae639c7c46527626f1a768af1d99e004f0027a80014000a00051aa00d51b080d861b195ef343d3f213d2b3d5500aa8da471490d98d8046c6caf1f99e11f8eaf7ad6816b475d1e4ef86b774c63c0806046d7ab5815aef419cb4b8d206624811261ceb09ad719bcf3724ef491f5468ff23d34891895d8419134b318aaf2e99e89243c3720b99571f4994bac924b863a196e65fc7d74a93bf9ade99c0922f58f1d652951be80df471753663e011f1b2d28347e9890919758a640a474023a365a99f64a907472b1e33c96939a3f08f47577d6b240948ac6ecf20a4e40272367485bbe7d9ea4231caf5e31d8f5ea02f51c1a8cd2f062bd2bfd556aa5d94991bac7a4b7aa4815261eeb0a92d473e039f51a8fdc72664d8126ef27676f1cf68c0346a154bb23b148800440022354f03eb7d205c7aa651a47c8f8d2266258112ef1d322f02532b1c33c8693923f0633d2c3d5580aaeee99c89233c36936a3ef1c9528e8e96a6fd92eac492b18e6f307695d74190b4b2d20347a988e9196a87d93a41da9fbcf4f50eba3adbeb692052456637011ba87a497aa38151d49f5a290200811adead2056987c918d23662601131b275d6f17f689ab319aaf3699ec924523c011ea04050237bd5b47551e480f261beb092022454f0beb81205eafe057f529aa819a54b7a3afa9c47f5abe765cf1c24e1d6675b0f16c832f2ad33f484753fd696aafd94eac5ad4f66803346c11dfeaeb2013ca5ae3f66fab24800914f58802c46bdab4bcff4d27566f147687d73a40da9f3cf493c98efac6480a9154732039986e043751f4937547494bbef4c9f562900008000400020001
  colors := CriticalCyclicPacked.digitB 14 0x1ba46e01b5c6ce1b146bc1acc6aa1a846981a3c68619f467419b06631968651192063f18d862d189061b184860a18045f817bc5e617745d4172c5c216e45b0169c59e165458c160c57a15c4568157c556153454414ec53214a4520145c50e14144fd13d04eb13884d913444c812fc4b612b44a4126c492122448011dc46e119445c114c44a110843910c0427107841510304030fe83f10fa03df0f583cd0f103bb0ec83a90e803970e383850df03730da83610d6034f0d1833d0cd032b0c883190c403070bf82f50bb02e30b682d10b202bf0ad82ad0a9029b0a482890a0027709b82650970253092824108e022f089821d085020b08081fa07c41e8077c1d607341c406ec1b206a41a0065c18f061817e05d416c058c15a054414804fc13604b4124046c112042410003dc0ee03940dc034c0ca03040b802bc0a60274094022c08201e4070019c05e015404c010c03a00c80290080017003800646ed1b246a51a0465d18e461517c45cd16a4585158453d14644f513444ad1224465110441d0fe43d50ec438d0da43450c842fd0b642b50a4426d092422508041dd06e419505c414d04a410503840bd0264075014402d0023fe4ff03f9cfde3f54fcc3f0cfba3ec4fa83e7cf963e34f843decf723da4f603d5cf4e3d14f3c3cccf2a3c84f183c3cf063bf4ef43bacee23b6ced33b28ec13ae0eaf3a98e9d3a50e8b3a08e7939c0e673978e563934e4438ece3238a4e20385ce0e3814dfc37ccdea3784dd8373cdc636f4db436acda23664d90361cd7e35d4d6d3590d5b3548d4a3504d3834bcd263474d14342cd0233e4cf0339ccde3354ccc330ccbb32c8ca93284c98323cc8631f4c7431acc623164c50311cc3e30d4c2c308cc1a3044c083000bf72fb8be52f70bd32f28bc12ee0bb02e9cb9e2e54b8c2e0cb7a2dc4b682d7cb562d34b442cecb322ca4b202c5cb0e2c14afc2bccaea2b84ad82b3cac62af4ab52ab0aa32a68a912a20a7f29d8a6d2990a5b2948a492900a3728b8a252870a132828a0127e09ef27989dd27509cb27089b926c09a72678995263098325e897125a095f255894d251093b24c89292480917243890523f08f323a88e123608cf23188bd22d08ab2288899224088721f887521b08632168851212083f20d882d209081b204880920007f71fb87e51f707d31f287c11ee07af1e9879d1e5078b1e087791dc07671d787551d307431ce87311ca071f1c5870d1c106fb1bc91404378fd13e94f163338c633148b062b687f11fa476c1a0c66017445b714584c60f2c7f0
  normals := normalWords
  ordinaryPhases := fun i => packPowers (nodeAt i) 40 1
  ordinaryLeft := fun _ => 0
  annihilator := annWords
private def prepAt (index : ℕ) : Prop := data.ordinaryWide index=encode data.radix 520 (data.scalarRow 0 index)
private theorem prepFrom0 : RowRange prepAt 0 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom12 : RowRange prepAt 12 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom24 : RowRange prepAt 24 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom36 : RowRange prepAt 36 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom48 : RowRange prepAt 48 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom60 : RowRange prepAt 60 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom72 : RowRange prepAt 72 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom84 : RowRange prepAt 84 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom96 : RowRange prepAt 96 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom108 : RowRange prepAt 108 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom120 : RowRange prepAt 120 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom132 : RowRange prepAt 132 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom144 : RowRange prepAt 144 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom156 : RowRange prepAt 156 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom168 : RowRange prepAt 168 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom180 : RowRange prepAt 180 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom192 : RowRange prepAt 192 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom204 : RowRange prepAt 204 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom216 : RowRange prepAt 216 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom228 : RowRange prepAt 228 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom240 : RowRange prepAt 240 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom252 : RowRange prepAt 252 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom264 : RowRange prepAt 264 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom276 : RowRange prepAt 276 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom288 : RowRange prepAt 288 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom300 : RowRange prepAt 300 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom312 : RowRange prepAt 312 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom324 : RowRange prepAt 324 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom336 : RowRange prepAt 336 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom348 : RowRange prepAt 348 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom360 : RowRange prepAt 360 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom372 : RowRange prepAt 372 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom384 : RowRange prepAt 384 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom396 : RowRange prepAt 396 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom408 : RowRange prepAt 408 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom420 : RowRange prepAt 420 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom432 : RowRange prepAt 432 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom444 : RowRange prepAt 444 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom456 : RowRange prepAt 456 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom468 : RowRange prepAt 468 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom480 : RowRange prepAt 480 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom492 : RowRange prepAt 492 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom504 : RowRange prepAt 504 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prepFrom516 : RowRange prepAt 516 12 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prep (i : Fin 528) : data.ordinaryWide i.val=encode data.radix 520 (data.scalarRow 0 i.val) := by
  simpa only [prepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom0 prepFrom12) (rowRange_append prepFrom24 prepFrom36)) (rowRange_append (rowRange_append prepFrom48 prepFrom60) (rowRange_append prepFrom72 prepFrom84))) (rowRange_append (rowRange_append (rowRange_append prepFrom96 prepFrom108) (rowRange_append prepFrom120 prepFrom132)) (rowRange_append (rowRange_append prepFrom144 prepFrom156) (rowRange_append prepFrom168 prepFrom180)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom192 prepFrom204) (rowRange_append prepFrom216 prepFrom228)) (rowRange_append (rowRange_append prepFrom240 prepFrom252) (rowRange_append prepFrom264 prepFrom276))) (rowRange_append (rowRange_append (rowRange_append prepFrom288 prepFrom300) (rowRange_append prepFrom312 prepFrom324)) (rowRange_append (rowRange_append prepFrom336 prepFrom348) (rowRange_append prepFrom360 prepFrom372))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom384 prepFrom396) (rowRange_append prepFrom408 prepFrom420)) (rowRange_append (rowRange_append prepFrom432 prepFrom444) (rowRange_append prepFrom456 prepFrom468))) (rowRange_append (rowRange_append prepFrom480 prepFrom492) (rowRange_append prepFrom504 prepFrom516)))) i)
private def annAt (index : ℕ) : Prop := rowOK data.radix 13627 528 520 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true
private theorem annFrom0 : RowRange annAt 0 2 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem annFrom2 : RowRange annAt 2 2 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem annFrom4 : RowRange annAt 4 2 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem annFrom6 : RowRange annAt 6 2 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem ann (i : Fin 8) : rowOK data.radix 13627 528 520 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [annAt,Nat.zero_add] using ((rowRange_append (rowRange_append annFrom0 annFrom2) (rowRange_append annFrom4 annFrom6)) i)
private theorem light : data.Light := ⟨by decide +kernel,prep,ann⟩
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 13627)=(data.digit data.powers index : ZMod 13627)*8 ∧ (data.digit data.powers (index+1) : ZMod 13627)≠1
private theorem successiveFrom0 : RowRange successiveAt 0 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom192 : RowRange successiveAt 192 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom384 : RowRange successiveAt 384 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom576 : RowRange successiveAt 576 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom768 : RowRange successiveAt 768 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom960 : RowRange successiveAt 960 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom1152 : RowRange successiveAt 1152 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom1344 : RowRange successiveAt 1344 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom1536 : RowRange successiveAt 1536 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom1728 : RowRange successiveAt 1728 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom1920 : RowRange successiveAt 1920 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom2112 : RowRange successiveAt 2112 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom2304 : RowRange successiveAt 2304 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom2496 : RowRange successiveAt 2496 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom2688 : RowRange successiveAt 2688 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom2880 : RowRange successiveAt 2880 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom3072 : RowRange successiveAt 3072 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom3264 : RowRange successiveAt 3264 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom3456 : RowRange successiveAt 3456 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom3648 : RowRange successiveAt 3648 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom3840 : RowRange successiveAt 3840 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom4032 : RowRange successiveAt 4032 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom4224 : RowRange successiveAt 4224 192 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successiveFrom4416 : RowRange successiveAt 4416 125 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successive (i : Fin 4541) : (data.digit data.powers (i.val+1) : ZMod 13627)=(data.digit data.powers i.val : ZMod 13627)*8 ∧ (data.digit data.powers (i.val+1) : ZMod 13627)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom192) (rowRange_append successiveFrom384 successiveFrom576)) (rowRange_append (rowRange_append successiveFrom768 successiveFrom960) (rowRange_append successiveFrom1152 successiveFrom1344))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1728) (rowRange_append successiveFrom1920 successiveFrom2112)) (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2496) (rowRange_append successiveFrom2688 successiveFrom2880)))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3264) (rowRange_append successiveFrom3456 successiveFrom3648)) (rowRange_append (rowRange_append successiveFrom3840 successiveFrom4032) (rowRange_append successiveFrom4224 successiveFrom4416)))) i)
private theorem rootChecks :
    (∀ i : Fin 4542,(data.digit data.powers i.val : ZMod 13627)=(8 : ZMod 13627)^i.val) ∧
      IsPrimitiveRoot (8 : ZMod 13627) 4542 :=
  CriticalSixthNumeric.Power.of_steps (8 : ZMod 13627) (by decide : 0<4542)
    (fun i => (data.digit data.powers i : ZMod 13627)) (by decide +kernel) (by decide +kernel) successive
private def topCoeffPage0 : Array ℕ := #[
  0x9fb95c81fddb8a4a3e8948432cab0c92a9d16ee373645c672230a561d341c5589383581235f707ce53755d35cd783b6b877f996802a92b734cf66dcccc5f0ba3c2198246c9d309b5c0f0f89433a23d96501097cf6a4d30ea4d47bcb1105f5562a0d393427e3482f2d737e9f8abaa83480f37060ac4e3594999d4a13225525e0e1d151e694272f70bb7220847808a055b4d1f8d800412db42c895767e80e1a7aa30a4a88a40c0ed180cf68c3974daa9934d9550229aff8381c73184ebb6753822c11f69ee4305b3bc5e921ab54ccd3426dbdb457d65ace951ba09f4c416d457534e469f68e66768d00520380b0c5fbb2ce0c65524382a062456212a5826713b7c105c9718d24eb83f7294404f07fc59004d9501352488aa4e8b1cf2fa1ddb4c040ac9223286bab3fe8fb2379bf50b0e6d7c334817a67917e2b2c8c6b3b0de26bcd9a75439682a66cc7462310ae1f50ea67772535c3269fb9a7909ca8a0c35c49d20bb748d5a4cc93d9077f1a78e1997126bc5332ef9a4b762ec617320df0150715d93c6646bec72bc9413473515f44527e44c17b6a6b67082cce3d030be1e4ee57a22b48749e9369692e27bcc3cc923a7c615ae99a661035ab4127886091aca0a3586f1583fd1ea09d0ebfa7ac8852fe94063e98a4ec634340a64c527576c243be6c818319097d2b86fe0151a8c866ca0e6bb4b0d841b98b59959fd0d01447f72d734f7308a503a271e818cee249308a3e8ccebfd83f97af737125411d6890a50abad2e3a3331a3310393802698eec4999924725311699586d74c01e09787cf704458f0c6b901646ee16d13c91c24984046f319d079fb42959ea319c839312dd73ab782e64446881c75385273b5259376a0dee8841785529ea1441c4f6d55a6058d426b783cfcf209b0e7721959ce727b2a6d641e78929b663f30ad04e3ea6318cade2ec7afcbb619ac5c85bac6c4482f14a38ff3e92110c9e28f5390133c4edd1f516e9a6dbc0254712ab28417068e9f626f0488e65ad2ed0c294daa956de124926a8b8dd63a42c8a8da3a6c19981aa26cf3c6b4767127b3db872a5d3a66e8a6dadf671dd3ea4eacb489d43d24313211602864941383ed3c0284c55d6d8f8b1ded9b7cc971a5fd3ad443233e8a7883d40f28d9b80184ad08733f5129b941b624af00ae56374a72469b14ca51626b083aec4e58e810780679e2ab725e5e9cbd92d008ccb03bc619b1fac886bc846c59059c67647819a5f8652ca556dce9bbb526322d78010ab10b3157174461c04e,
  0x92b8bd604e0d2c1836a7720f8db2d24d22636c26ad1e9593188dd6431d2e243915083313fd4a18c5e85c93d88aaa20c68c6a682ec9f04ac6ac801e3482e474cb1f1025a5b28987342174678081123e92020a820e9b1b08c9ab9f1e91f65a659cc704b6ad6ab3a2c48c522433fc8ecb19681a5841d565f2d43b4699a868bb39f021db5f10ac39d8162013cfec6bc4a8092f70f5a540db26a0538f00f1e1958ecf8c8a5a0724eb186983164f91e4a18837f28920c8049db1baef760634408826d899cbdf54890db027a4f4639bb6ecebd054764cbc4b7a5bd9584000fe989fd67e0f58700a2a34b33b565be7654f489ce83628b13402bf6e4a1a3b26bf6e2d2e178995648fb181b5844cf796684501f3cb9f012a4e542970b4359daa7c84912710a041f377631b68087764491ade87e029aa517193a97f1218c9cf753beb104d0846a806ee64a3569b1c167e1d29228c896ddb4ab22e8a1a8cf213babf738c3edc39db1e6e2560158cd2d3004ab7901b8689e544715a79ebe80c8599d57a097b93cd89ead971c18afaa0b6b20540a4bf530a7935372ce06c5b0fbc901ec23da6ba96a541f45f9c2c9cd8a5cd10acfa9bc8e5463b8afda6c3acba4fc72a2194a5927032c551856e5c784ddee3880108cb1c431738a9764a25bc497927e32f0aab1c1611f16c2c75ace2dba45186890c3123723dbdd8050934cc962932aad1817dbcb90f482a8f2c2531fcd2d14ff7bcd904fb6ea659cad6213c7ae30252b61e3722ce2fb02290b49555fe565698c0a6e3184ea44b32180ee02fb2375bdb0c5101eb018d30a3419155e1a11c90e8792a6182e69f26d08c31f80bdb008740c8c76d8418a63adbf590af2ecc44fbbc6d41c4c760b49232d9350d0685dc37174d8c23204bb20254260e383648d5c8b5eedb0c509ca5bb44223c71b40c0bb2c6c404ea2f2b3ef21c466a133bd8a5bbdaefd56be96e0a0bcdc727f8d77cace977a1bcb71936146495299ed3669794b1fcc8036046c8010f3460b8e81605dec092b15863218225a07946037f6190db08dd9a027f3c0c2f04213b6a90fa5ab180b7a69269ec71ecb95a556b0c4bf286be523bb80a909cf71b0bfaadcd5f4c255b8ce189923040e79b5e9a802aa86251ea72cd6c82322ecda54ae9d9073024fe0a3b47ea1667501892af1a8ba1f1979aaf982fc9995a025dd42e4b322b19e44a28c1bc05fc5dbcd0de539260155852e63c76023f18df104a2c1f4deb67c2e07e7eff58cf554b68259ac2a96d7c806a06c13774db,
  0x1cd58c59009beb78049f68fe221842b6a1844467f699a71f253041dc83c41db5de0d47454ec25cd592187b15f7c78d4bef90d266713856c8acfeae9b79af6204fe94d300ad03947ab69371531f44e9549661c17b00405bd572acfe2000c4c7280800366416bb9fc9f9aa9d6861ae0e640e9849785c994ed400fc78cf24d7aaa2e7f13d5b53a7aafee4461eb074dc0337ebc8e29bb577f009d2a374b1ae9d33aecc76c52fba51480e6b8ae107209a243ea85f4b79de498a8e4bb7a156793942eecb43c24a2d530f116745ad7c490f101e346e2b654e191a2b4542e6c2e1369ad1a9007671642de9a5d1feece9f09183f4d8789f1f7ec9bdc352b42ca393eea508f1d859c96d9e18cc21499d5f30f9b04a538375cbc817299c97df3c461b84cf435eea5b380cf706ad89443b822848290c377a2904c2cecff0acaf2f9e754f5b92605ccdab42f558b2ac71830a60f49d0333e40cf63208f9912e2e783beedd830cb2fd2125d9714696f27cd434cada3176ec958956051ec6c12e4a17855223c1e43f09805f343e480b98c5d6832489f6b6931858eea68666f87df99e9d407d998072e6e9bfa1dcb4b9dd8f514c60c4432730f92dc86755ef521ecc1ac081f04c388c4ea96c9390586bf259315cc1a344dcfdecb04a033f7603e6c51314922f3b6877efbf256cd7628a51dda9086a55112ed672ae43c6a1e60131cd8c7713406f3e22caec6b2e477f9c631bacd2a4a2946d42eaf02b684d566cf2d493127ac1c5de67c205ed85d84f2e81c451b8ab9f1f9acac89bdbcea48817ceedc83f6cf112e8597928a4b004fb27ca85cc9a5e2e0a4b8e13ee43c4dca49a278c164521b85854c8747721f70c9718af2107f4949118a3623e57eaa87d805450610df49d190adceca1ad395bc8b532cc16e07b9067d34f633e585112079fc9eb04384b21760a9acd374c11aadd645a25f4dd4b2a01af982da13799f4c35ccadcfbda4958c52f31709d168e60fdb6ba03fd99517b35320b7f1a8f2b663f87083b0ee59b42266d7f59e3050b27b1b7d4c974775e2eb6d47180cb8511c98980b42fec6d8759c47c4120e20fbc03c40a2e3b44933a62c0712ba3b32bba0791028476fdb63d2f20b3887153eb6db9973eb9fc9c1e9046adcd7b6e51d607d587a8e3a05bc5ee4088b2a25278c93e4426c80a58547146f2742f62410bd00adabf2d79e54b7feae4c83f14a70a99a1789e9e856c5dc7bb6af775aad52a8c818c995db4351bc19508659abe5e40ce561682397bc44ea2203191,
  0x11e8f29a88c9e444088fdb085859196cd397a706fe643ef737c853c63726543650220d00ad1f382c216ac8f2a6d4ffc6e64cd64814ca9dfb613554b09c20432cbe6578df993b86ee98a4aec67132674b476fb5126f9f4e5d1522ef787d65801dcf5e5b3d6c9a3322424045667c14318e38147e64c0743a898922e1bd1c2ea2fb3125b4d84ec6e9aa588ff3302f0d6888ffc8353ea134f57f43a52f0075536b25315c86b862b802d78b2c89c06200c1cc0ce9273c2112c97a67ecf33083336a0c0900e136cda60b9afd5aac6a6d18937034cf86a6cd728fdd92291de325021638cb7a9eb2f0140d95bc76f5e4b0e5417adfd2892edfcecf34474806f16a4037757251772e7d1df998f147222c634cb110084b390740ab4fbb54640f93f380f2480f3fa65f901f8c20f612012fbd83a0d657a2e050b4d2ab4cb5a9ce7602f077a96f09966822c30a82146518e9f6fc842d5b4af072c1df810c91cbdabf914717390eaa19a23f932c21813b1a547a2069d18d58612c423575710be56cd32059fb52cb2cdd94935bde384f29abab9eabae02f95c1525b4cc41dc89013be196245dff97f8091b42261d34da886c3ae012b511162f051c882c82140f8f8abce081c94f1ef32695b9314e001581e09cdc054aed03f52c596021bb3da96420424ab1943a4a5fab0ae6ed64d781129c701128dfa439a04d2302ce406acd3e873807532f71c6430117877a5c0ca6898448bb1f8ec533f95bdf2d19cd54fd2dee491a3072b3663d824cb6c0265f151c91190c7088f31696ab2461d3f535ee041c5388d84aaeef280432bc6ace7b046b499e73fad5ab76e37a1b314ca7081447c2e08b7a0cf1045bd24221d5c37fbdd2d9ad22c21fc2dddde5e94516385cd6788a5ce47a56d2e1f3629632e4b70b7cccab2becf24a25ce21670b06ca482dc4b3ce44aba2ec7552a40de7a454621a11d414a9e5aea14ab9b37b24fc9c252950831c9324d6e62a2b899ccd54f6f32012f95a0b27735c180a99a5c459760e3e2039ef488eca0ab8633c57cf22c6bb492a2b7106933f7e36f75b0d78690035c6ea8ada0fb13300e755ce0d0351171881af1fe8f991cda86578c4cd65a28cc95c933a6515ce2c98cae929d8e84306de1180d04abe21584e45601c57369cead177d6bcaeb8f4f84c5b2c93ce3fad360840829cbbd0140c1235cefc2088924a76fd3f61adf3c7c4a9b6d6e44eb36a71cf4a5aaf6c9ef53c56cbacca6c2edf9819e90f8d3d56c874da0512688ddba1c4f34b1af44621d1dd,
  0xb19a33aa3b73c0cbee35a1a190b0c20f355829072cbc7d4f02a460c58e817f9bb647ca1602cca5739a17c1f4ade6e098dd8f84bba882d9b211386577e851f6aefe4893b8dda7a384bf569bde8456a80cec8260b6bb01577240a64d358800233a06489e9218b98f1d5f3f52833bebc4a35e113fc1829df6448ad811c9a2dd2a2e73568a502a55be6f73a36a48b2605b85c74dad82e2f1b4dc208d85a8c8ab4df4ce83a245c9b9affb08826a87ad1bb7a2994ec837d813b5f44999af2427786e4f789717b9303732e8d4cdef16ae28d0251128627d180523197c66c27b2cd0d807b22cea687ddde4d14a8ce0bbd2e69aaa65f08432540b641d28b0271644805eb39e60fb0cecdd2c7f046fad9a71317b8894668cba934fec37141d9fda0f944270fc0d36d6726e3d0192d13a4f2089b8737675b199576304813a9ca3584cc091ce2bd03e1d44a9f22c0a18ad90a821c5487727251aa8f386009f0ea13ce86604be76d9e0e2aea434710142c072b23b23b6c6d31ba02e850793d0680c01b3d77fad0da0bc285b0aedd55542d188a1552dc53eea7874cd8c4d9454a01baafea20a7af6ee61680ea2baf0aaed16893c11838a60329f00340058a6744e74aab3afed05af90f43af7220b6b45f03752df9c5f8da05116d6ee9a32bdf14222e921baaa39bfdd5c5941756579e5e28b1c80f0cca2d32611a94c88e8023b6b3a96c02a8b300b51499850fd5a89abf2ae566807371092db87a696c8563745b0f7cde24c45175ce22d81754a510c00b600aaa7c4c03d5ca82527dde1ce7762adb6d674e45521d601f7dc0d9b2cba42534eb92054aa244600c4630710c6c4c4cf9ca43bb662653f64e8a5428030783405a7a31e8b0e358f27cc4ca59d9be2664be7121476a8594b48d6062ab0d197279d994fbea4cbaa58514dd52a2ad143c3cbb10c7b70a0325e89a5f7f9752b78fcd6068a0ef4763c8f65821366cf433c730f970b7fd6f5abd071708c1c013485dd4121e088fbbd4f6e78da93fc39a31d20ddeac906171fc30ee7d3a48659cf85332b818a30978cc4303c5e094408d8669095d7073941694170867af979c35686122c3c9c61eae32623d87decff48ae2db4cd883800914d7ed5636d0ae7561e49f8350182c100d30c4689291b807927b5958415898d689e1256a9b80b3641a7ed35729cf4820427152908766e449b112b26809c42870d445a21edd0d249b99266d2a0678082cb4a37abb003947810d1031456dae5a6b95f1147267b97fcc722213cb4a45e14fe,
  0xbfe0c6dcc99602c91a82b6c60964c275d2717bafa7a3d0cd490bd822437b26630dc0528a3cba331e5338a861e4ad252b0502d49f74122335ae150223aa4148642135a03758f1901d6056dd095395f84be76f1a5d282a0947b79727adca4e75542a3d727ce083f7e61a72b86127e0c2529c8ad448fe8d018e2c280a9faf839ae5e4d3df574688b9111c5c0b582008ad3167d41f3141ed530797200158da5a7a28157eca3e15775ba894443d56705149a5c9e1f52c2aebaff8535501ce916c2809e3dcb04d15a599522e4c36c9ee6b7bd6c3065261606d0d878f63f9095261c6e72536df551b263118097d4b68d3a1970b1ef6b019464e929b4a025b9e5c4157db057434aacc18dc2912048028e5e41e8e5da33c47f9ab15c655aeebd8f3462082dd7f774892d95f26632277cf1b9589bd227a8c31c9f4d41ad5e34a650d9f258412ab90e6b60b50909da4ceaff7dff09f3f674ef0950a7b70d5631a378725746c381bd625f3338dc160688f1b99941fc41fada1afa5e605feeb69b9148e9444006a17b32c454f90e7d331c1b7f24d351e67087b92c5675e10de5296894093ce96a354f49ac8c329e190d31534a1e4e2718418028f29b35f31b485413dbcf2e34c9d920111b2b24eceb2b1694e8c65502b1895e1ac4b69a5be307f92a61490028ce064bbcdc65df9425ca4a4ce10bb4299b22ee64c03c06a5491f6720721c968a5d088186894379e056ad12d98fda5da1db0418e0f1db12b0149e5982bbe8b19cf22b25c4460f6df349c00e56e68409a639c0d887a809311683c528ccdcdd110f889ed26aa11c472388631d1641c0cd81aadde3a9c47041613d0ac042344c2ae07fabd5d7d11cddb587a825241b2cac66708e8dcb28a6d7d9a3b260f719c2bc1f530512a6e87bb2dfa1e4ec4aa2593ca1b2fd58826bc088c92215b56886b272c239c051560cde496ac9b476a36e57741eded95375373008e642403e8bb1336032aa5c337ac81c369e6e1a09dd4404336f118201132f36f89761d19c55798c7d282553a8874f2588a79ae297829ea69a9324a504b257c3935a2d0560a348813b83a85f552633e239c0c40cada5e7397b1885905dca81c901d8bbf483bd39301bd228533de6c905a58a40270f1190b297d66639f17b8fa829b41d7312f59787721c2f8c1a101a690909dc804c254175de90e9c399636edfd16dec8352a90423554996c16c406a6181d56082197545a664869c65624f2837214219872b2e9f4638deaaa051c9654478b4f04bc4b365fe2,
  0xa83a173c09c81f46e46a3906dc32bda1e6306c028614aee49537d84b6ad04db861040e12aa3cbcd4f049c7964b3aa6ed32d232f1e4efc5c4432250d0a9f4ec32f1707667c93419d489c4a4a7bdc116d7a8986cef88d4cdea0fcc49ce0b3fb3c173d865dd039ca280af691199ec14c1563eca4c60aa26d08ab1fbccfa710cafa505ca56e50d50a6d9f2e5939842622d33fb919c35845ec32668a4b8829717119b3206246c745f895e015a22b522e284621d27dc83ccbb0085ef3cde598da68020f5ae9cdbac453db7558e4b64c59457f99b8e4d286153fc898f930de1148bd18ec4fa12c6d4ed556bc4b1176a4aa4a1f7493483adac7ee4bae86482eab07275753ac2d494388a65a90e42c73c98ebd10ab35f9495c56e272965ec75fb41e17aaa66d72cb1b45d8b143d1ca2c691096695b9c22c33467483a7a18f4dc84e7ce739713f6c8e9e53f563d979ba6fe8a82f7077eeb83911902033b6e92b3d9e97481329344c4a3ec841b7075f9b7a3ce195d8df5afa0f341585a8f3a03825d257779a5fa069eab0e013fa44432bc85ae88476328f294a050933bd9fc184dfa57a0c29246e483a68adcf28c2dc903f3512912d26227e6df8619f99391734729238471734807e73d9a03ea628461c5f5e6570f8528a27aed10e2dcd4bbec3ccc06cd2bc3ff3e07aba51c8338cc62f9eb31568eea1468dd3c97cc0666005874891ed90cfcca9e4a1573f79902bdad3b0e36690b08658b401d32942a3aed7fabc1e6f08421b7b0f19e858fee278aaf9754add589e91d3174ce9a43e926218c4261cfa8846270b53a70f9fa1d08caecf6fc58decc7d5929eae7976174758baaf800c548c18c15a2d9fe4bec7f63bbe680bc8411042a5215a9da52fa49279c31d43896c02765ad5091181c1eb490874a04e05fb02a1800b0120382d205356690889f39e00f36d785e22a3cfbba3a0edd39f4402d33077c59788c102bce9f03f9dd3d0add2490f35054b6a73b788a3670a6ee4549d54a351f70b68ac527f0cd42435cff02045e0b9ad3eabfab5d50622be654cb91f0ee09b4d450534c8d0d141cb0805fab372db695f762428ae6ed40200e7e0ce8f14b460c9b280637671bea5a771d194a876b943dc4e6b16ae8e54710a34736591a00e08f74ed19d64b41d936c8286728f105d6e7e4102bb033bc795e1e57cf1771a034a3987abcb890865fc7a56c630a0642640ddd663dcf8c386e5cf5e8c388a8c51cfa5c2b3b0c7c578b9f0db1a4ca7aa78fda0158e92dd8d8e11848ac7ea,
  0x8b1d683aeb2e2792ac7694575223c8419870cc2cc7d3b0d600f98bedba95f2e9ec803ca5187a8ce313460668c2a0a41da33bf678a376c68f1cceb1f5f50a21089163769af0668dc6fcd59dd810251cd6bb4998e480d266342aa76d54c95b299c691b9c1123b9686c1c8dc27296b748f78e9ad5a7496ec41b5f108127883a792614aa7a6eef3d30c871c7d0cfd3b82b22d834da925d2c9b968fc2524661253bd0b57099e99b2560e04c0179417302315ecb42e3cf71a61fd968c8b32d71631c501968935766a462a0bbc1ee60a9d1dd2c4a2f5fd74886021a9724983711c21f9fd38ab2a97cf426c86ef5c9c6a66ba68c299a9d4aa74498c27021033f3ed686a2f08b8bc082e315bae1127f781760c9ce6dcbb9346c759d4344f6f6a60ed3aa060013b814dd881b410b05e0714639a31397d6a3eb90fca5b94fd2365076586c244dcaade0ad3d08d75a13fb3e76cf6f9d4e20fd2b93972419ef36879b4a9b8184e1fab00737b62722790d50f365c849746856db36730fe1ae032d6d0cb5415c64fc4baea7a753ecbe476e721a831a506af1e2d9e8c4beccdd98d03461af2b59a38ba618617130c385134e12bb8d38e8f61988c41da483bf679343dc5d391dd72428a880444c816abe9319d139c38db08140c821d7c43f40d379adc93b2f050cd7f6152fced71091225064bf271258e3a86040e9d408785348aaaec7c93b5cb093599070a6301437af0e68c16a980b183c48beafdc0fae102b519692a120a0428bd10e47b65e3663ca8c1ec5374b89af602f0c18704872ce507adda1101d8f6066cc8686ddba18318b06901a4dd3c723231666694692d0a594850e0e389ca98c1f4653958837b355408fe0500ad62859c6eabd3711dd1001cdf3f4b912da6d7291fade50cd2fd28b863fa34acd3affb4c883720522db80658fc18f40e866529ea206a6aec62589b4636e5bc576abf4ba44f6c459cc0c9252669240186387fc31309696b30a2aad995795eabdcd62341f2088cd2d985071a18d38270e3c875987aade0e51806a5dbc2b2fe33029555b90bfb3d66ab5d2731e12e2cf0aa0bc25ecfca52877d9a00c6a845a289ea82b8224bb3fa428d0f88aa0b12eedf4b665b956e4e79b38db2b0d6d88ac3272773e022ad3e42d6fad64962249aab02e604c0048640f2096f0e7369fa95dcd7a7d47310e6c84cdfc0bb35e1e0d54c9099a58683c630347a5515f0df6a457d656cc115a1b874078d11d68475ba2dc49dad5f00bd663451ac6e62943f778c91933ee9b66]
private def topCoeffPage1 : Array ℕ := #[
  0x3d950caac0d4fd37dc0119d8a7df97b42731227135d019bf6b6be6dd6f19a8f3bf2db2b526d353bce32a92b333196d5725bd6eb3190bf3332ed9f2e723eff75e08ab96151ef7117c069436e288972eee9d416eba95544f3bcaadcf08fd77d7bb525c167019a002ac59c1b862018be75cd35735758f0b1c30060270691d2c38008814b7722f19d8a9931ecf7744a909ecab9262804aeea8d0425e09829834a345fbc355d7ab3d8f1fb7fd5fb7fe6d264c3e1df29149ae4ac09c664198ecd2ccb09b18c8163d88046b745041cacb0ff0d69f755e909d5b2eadc8744746e910734e8d719790bfd22d187479d905136b6a0cb85b929ecf2cecac7d279cb06aaef1d70c71a684a56b129b93fe74096ca9cfc833d4a81a5be3534b2ebc91698a0791bc0b32acc91194aa69eae4b414782d0527578005db81f0a5451d1f9e0665237acb29ada6a06f12a6eaf31c787db8660aa82ab4db7bb5f02202c0f18463e385822c3225a490848bb599b9644ffc257b07482f52726959369251ce24a31892739c680084a21497a59cd7adf27972206db4b05eb5a5eb346bd156cad5a1a4d01d6df458b1c2d23c91e78ac1cd2259bf3d35cf698b7e3635b32add2694a8c3bcbc9f0160a731152cf175822905dc8e828d29803870ff97b530625f71ed2fea7c648b211e1d8858ab356b21b44281ad140ce0e939b9f1f3f7fa6b5693fa572b6065a3696083a65f69e24ef0ccdd21b2c481bb4f9c2a684ec44a27e3eb0d396ab14976f414da5579c7f716142285a241b66b8991146a29298fee031a7cdab0412d7b24a60b91bb89ba89c824fbe0ac641535b706e2d23baf098c5632d1f4cfc6a35d0360695cc13f9454e814b0d4e2cc42a3115303139bfb26b59b2ee9669c0581ab1407c1f82aff0d61b19c0e480b9d79aa77da0d193aa6aea70fa13447326cf02cb470769067a928459a5ac6cbe8531ec466224b06fe876303f42b242222c7a4aaad3194a43202e13d5865ad6a96406b874fdb785d454e544aaa8d122d5f5a66ef741dd476c53f24eb4b6042536aed5e7f4978b6331614954208cc9b823c107453f745a6b17d32ed7a00414bb6d2fefc57e7c9bf86f9ebda05314690591392c58bcadc7fec61d16abdd736a82a0ee98f58701d2907cf47a91991124bce16e086d76685ebb7e315009f0e172cd9794811a6797ed8b55c204d788bba0cc3b7e17e56c2a039f98c4c8fa66a61550c8b5572731b91a8fed1f81ad0b3f3cc8669e3d93fe42865a253810131043bff30c2d80914,
  0x7d2eb14770681833da753a19336e4f1b0ce637d15f2ecca277b40fc5a27c71099ae2473b230106b1dcc777250dd1bf2de8b4a884a7e049f9981603f5fb5ee71684ccf995460d2734b696b6aac8b2934a56cec8485ee0afb1fee9807a7c5e14dbefd976106af06949642894fafa315d89806978018f805fadb4644a73e02289fee904c2080a1907066b62218531e9a6f29364581561b235bb93e5068a31bb8f5d688892b7597103447b46017c316e11a6aee761255151652e091ab50152d2127362a89882b45a1d65c5867912096b3905cdc590666ed8548bd959ed786a0253078fcea33701832977fab79b74dc2cbdc02b898f672088344e5518c40138a108bb98c8fca720cf982680cb1ee4da12dcdc68b27cee561d4a79aefdb14801ae5f922dd52b4e95d7b4b19b7602aacb2d6ae4b9daed624ae7232d48098b6666c29c6def5e14ed70352e82297c32f86c514556662081f77fe028451447d869c43b647677c5d25ea004c95c33429c1dabac1d0ccd1ca7447dc5a0a9e8885044f9f7096501959180dcda12b75f081e96b8d9c00e9d6a3432280f75fdc40035c0b22ed022537adb19abb59da80597f8ce732a327df3880756f437445d245675864459647a7e62f4306c63365f30be2a3c6a178830e2d77adff32ae64f38a8c3dc10e43dd0b2f4545da55e7158c5a7bc62f1b5cce4e13daf30c86ae6f91bf580442d52aec6365f452554d55442fb80306d860d78cbb8628783d3d973e6f4859b1b445ec44560810079397b559e4e46c08c3a822f479f198b6a1682fb37ee01f70506a6bda5363d330f72bf74f8484fafc44a2211f52588642b4aa59429f216ae707286f4599d44e089a3eb60444884d0c9dcf4dbd3ca795b5fe4888c6418920d8c6081199926a9cd5f35682259a14d164ff6972871c70b486824dcd270254e11f6071a20dc7f6862b028c7aa3b4d2af7c6e6f4c3c6f22030e2f9806257a0b89fa3aa6c79a090890972161fd3948bfb44ab3e7ae65f3cab4098446a4bfacbee7a888b176a37c83184681c650bf2ca9754293c97a460f53f18aba0261ec765a71cb2734d46e0edd45c1594b530747fcc7b4085804f610d0ac09cf6d5973390c67532c1cd95bd60d13c8307c825c0383a157b3b1d7834648bda2f607e6189aebb53432b461facbfa09da1919df1458d623476a881c58603274386c31464c9793991d35a300ea26cdf001811a25835df56c0b21a5429f671ff9bcf26a72081ba9eeb2c576985286c19f6c15667a02a1aa04149901b,
  0x7c70ec721a6a07be913fd07e0ad400fc951029261747cb1f4a153045abee19882f58d3cfcc6944c02c0a1c29453469b0eea2f68073da58eb1310ebf3fd4a351efdea7b7b0cde20a08926ec4669368ae986b0c8d4d0e91247ec597e5d16cf1451c39e1fe24ad876241a19cb1af0cecd01c279bde6709b4702f5a8062733063b08a1fd452717b32624411c1b3125e52c1baf850d0ea350170a80f149bea55528c857c59543254e42629b78cc61c9949a02ad2de40680300302dd899eed622d1ef5807dde457e59a49347f2475f6222a56aa6448f7cb22cf24a2390bd2f755fd7c910ba6149dd1e30c0b81691c683930b1f24cd1563d6b2d5fb518dc6229d8067f73da9292b4a6561d4cdc624fc31d03b1c39c9845618885dc6885e3ab857428669e5d3e7dda227ccad9033616d4a7b91a314f6e35262540bca93e6af9efedde33dd0ad58b931ea90b4223aac5919c524b41819578a5f01aab0b46ab7c8479e7f111f8cc3105759825e40fd6b37bbd658c9470d355768e8e0ed5db707c4db7cb16b129556a932424a55c9705b0c320be5640c866724c85bc2bc4a13e70ac7ce9d0973eddaa6d482587b1c897ca5fcc096742c1d3e2e5d02ba85e10f373bc21d9c4b07874f4cf294603682b5f23fc1147284fd64b2c438a7217c4d28c7f50a2f1708d15ce11cfd40b33b87343d1ef97a367033afd40decb0a0f5248461731c6d84594e982473eae917b5f0c7c55b5d2fe249b6ca15c4187d16ba968f59b9406f7a399ec4b3b94409618b930e665606dfee8c11fd82eb0dab78011dffb1c0c8c990116d9bfe22725182debcf3c47fce017b18b46539174e5b96575a99024a5ff392dc3ea5a61981f21260a4af4a01fc542ec39d25ec9a8cf4586835fcfeb207d4a9dfb5926c94c2e887abe9ca075185e137c3e12014ecd09cb0888b47cd4147e4ebf28eddb013eba75e2a5d34e2f66b654e455b8bd9d70e5751a55ca75a3f515c24742168e460860cf786d50c0a7948dcd1196b63e74a0a0fc9a2ace228a4eba2380b186c03ee641d1b6c8280252c8e4f06b3218ac7a09c4eeb0caaf463c996534d40943b2b7c9c27c8e5728fa51a427fdcd69a39b7e29a25c51cb864d736e03f6a85b74cfbac53b4357182c598fba8f73c797e43978e36902071efa5885eef134c2304c116e7a36c605264ee76e416c9886b7e93407dd525542cdc38bac87635492da1a8509f989304b8af8a11cdaf169b49abfe7136977c16500f3990fe0c5ac2d39a7021008e41072d1a5dcd1fe6f9,
  0xb37e99688709070f80172af1923d42e26634250730082a51ec00c8e4b054bacad73253bbe64a9acda7a6bf74aa0b379556b874b577891bd35efca997360ad3bafe026b50d4d917c90252ae8060b026058ad41a49a02f230569f454170847c89e12f2a79925b517508a00cd698d154970370605b73be9a19baad7fcf505cd64c00685ea11c57b680d08be2acfc18e1a96f60aa37d21ab6aeac6eb82f5fc307ec4427bea505a194eda0dae08842748437f962420e3deae16f473388b613dd2f1c43b9dd7bead461414dde6c18fe2aee1f719158c1658934cc2d0c052772d44d8c60bb3332b9f9086705da456af6e187706422ada0ea5b42dd3ba4fd84ab2a2c8bbc00a3820e1fae24a9015b342f57a87abee145a877d2d5a5312e54e0702118e3509c4d98f28f3a30d0c23cf9431bfcef55ae8dccec065461b0b2fc3cba28b0b95735d26f405e1c52f6b3aec64b397d45f8782996b91cf98139ae9a030077e88528cc6c19e3abef6a1ac4818da3de52dd7b5d79320b72b54d9e45380bcf90894ce5885a9432855de29a3fe9cf0f5ee69cc9434721299682584bce3c8dc57ca2878e0210768c115ed97d15dcb5f594f5255c7e4084afb575eacc79d7575859f484a1486a4b52fb4dc6620c23bc84a3849832156f8e33e805db10b7cc8d9231109e2579d35cebf16804d0c477e6acc942e49518b1c177559475aa147398661038dbef10aab06f48371313c26d658d8cc9646e266269155152fcb7acd6c36298533a541e6565066f740f38c03e6adf79b4c1954c2f9d4db5bbb234a6862c6834794bca1dceca0f5268489f71fad54c645818003c3890645485b78d8ee14bcde9a0b4da5adb643b7001be335411e79e2ad5f1e368502d94d55414d3e07eee24a22327997f9af8f878f3a219a661a5362b76b0d5ee53a19d9d1458a947534fb89e11248c2adef391ea8629736076832f452b1b6a031f7a87f1ca2c19a810841161524c252db253816b4ebfb9b232990e0ab4d877a2cae48f39451004a2ca0894350db21748d99f667459742d135a9481a4ee97f4864b3f280c2ba072c6539288138a8679c4a7e5d47443d24545e5161fb173499bb64d63b8734f97da53a14fc715c0e4a16217185940a4962902e4f3042049e12bb65807700a194a54bdf06151fe01fdcf737a67499fe888d48f8e9c7e2ee9d9dd122eb729a45510db829a2ac910fdcba6241b3a78ce0e3e5c5ddad539a7fc26a930d14a93139b04e6345da68c551034a8a8827b146584e08aa98e95eaaad,
  0x611ebaa70554662d22ac0367a7c9951441cc419c75902430f6e10983cd0d55a37b23f805e64556272c7b1e2ab0c9c5250693e6e3033804c8300db436a90727aa74134c6a52398308a4469d5c7c79adb74bf7d7296408a73cd521a3618a0b0c0c647aa32f0c22475af8684f1ae837ec0a5d6455039815314ff6b8f46632c2c6da00698565c1c51a3f5348df41c0b941171d86d6958d787932f449217c68d2bc487cbf0546f807d9daad4b202a1cdffad42aa2c42ef4d07a8a7ca9bdace407d1594a49a1a1057682c1c89b7224d16a7be85e94a2ecc30978ccec386166b28a868a8a1520aaae2c388fd019dcafa09a0dca6df75fa7e77362a221eceea095334ad1d334fdcc3da3e8442f0ab8045a79bc111e3ed141d0dcf3e2c38d04daad0ab8877eb6240581fa16545b3a910b41c65643f8af0fd26dd2aee29e0f7fbcb0dfa23bdf7470d10107b080d1cd119c882def0c341090dcb1909229baf3625e5316a7d820592c69aa0455f0c6078e1251747f81ee4bde458aabbc1de25cc13de3240ff460c5929610d847f6a1652846ed3054b75c5fc9eb71774681e625c999c81d83156909f3457d4c37aaf61f149ae5fbb6c7867a92f106c06e545611c952e1412aa080c886531e101635a4d0e1428aa54c1057d74950715a3c544c17814d4f294ebd0f1cb2d08092c1c7454c8f24983cb3c4664a201c2277656a9d999ef00e6d2e0779c4189cf3cb565e08a1ca647e0fb2dd6715117d40ced6f440a9aab257136414142a039dc62675dc14241c81d95086e08291ded34cc90925bdb4607de2317d56d9c7c1238f5a552bc49470f32f94f96c0226efb51046458b43653052b4c550499746023f8c610b048c6266dcac07c02c5017d8e3a9229698705222f45d96e9bf7a59562ba049cf5bc000a4d2833df9a1001b07140a05752fc2cd02e2694924873bcc597839c6374cf17c41e25bf2177db01bdf8e14c1fe74973da7c3a7bf01256ec8fb14ef2506ea03c8555b2276842e866f723939eb2e3058193fe12f2aad26facf65e6d84e3ccb04352009397dea325044f0ae69886f41eae5ec233a84a52f903f1aa4d67a2dea30d2f2ede5fb0274727182a2bc6f5d6e422d7c9909118c7aecc1f628305cd2d94b97c959c75b5042d7273a991ed2b851c01c9b5a9f79cc03ac0e42d422884104479402c2e29cf776c205f67a1bfd55f963a36e9caf89a01d48308b670ec53221fbdc4e919b3d01810bc4d13d512caf0b8c22ecaf2a9565667fc71e518e9523966e4ba7b332b3]
private def topCoeffPages : Array (Array ℕ) := #[topCoeffPage0,topCoeffPage1]
private def topCoeff (i : ℕ) : ℕ := ((topCoeffPages[i/8]?).getD #[])[i%8]?.getD 0
private def leadingRowsAt (index : ℕ) : Prop := rowOK data.radix 13627 528 520 (data.digit (topCoeff index)) data.ordinaryWide (oneAt (507+index))=true
private theorem leadingRowsFrom0 : RowRange leadingRowsAt 0 2 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRowsFrom2 : RowRange leadingRowsAt 2 2 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRowsFrom4 : RowRange leadingRowsAt 4 2 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRowsFrom6 : RowRange leadingRowsAt 6 2 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRowsFrom8 : RowRange leadingRowsAt 8 2 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRowsFrom10 : RowRange leadingRowsAt 10 2 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRowsFrom12 : RowRange leadingRowsAt 12 1 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRows (i : Fin 13) : rowOK data.radix 13627 528 520 (data.digit (topCoeff i.val)) data.ordinaryWide (oneAt (507+i.val))=true := by
  simpa only [leadingRowsAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append leadingRowsFrom0 leadingRowsFrom2) (rowRange_append leadingRowsFrom4 leadingRowsFrom6)) (rowRange_append (rowRange_append leadingRowsFrom8 leadingRowsFrom10) leadingRowsFrom12)) i)
private def coefficientRows : Matrix (Fin 13) (Fin 528) (ZMod 13627) :=
  fun i d => data.digit (topCoeff i.val) d.val
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ordinaryInjective :
    Function.Injective (ordinary (8 : ZMod 13627) data.color data.normal 40).mulVec := by
  let x := fun d : Fin 528 => ((8 : ZMod 13627)^data.color d)⁻¹
  have phases (i j : ℕ) : (((8 : ZMod 13627)^(i*j))⁻¹)=(((8 : ZMod 13627)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (8 : ZMod 13627) data.color data.normal 40=
      Friedland430Leading.samples x data.normal 40 := by
    ext d tl
    change ((8 : ZMod 13627)^(tl.1.val*data.color d))⁻¹ * _ = ((8 ^ data.color d : ZMod 13627)⁻¹)^tl.1.val * _
    rw [phases]
  rw [shape]
  apply Friedland430Leading.from_last x data.normal 40 coefficientRows
  intro i t j
  let u : Fin 40 × Fin 13 := (t,j)
  have eq := row_sound light.room (data.digit (topCoeff i.val)) _ _ (data.scalarRow 0)
    (fun d => data.digit_le _ d.val) (fun d v => data.row_le _ d.val v.val)
    prep (leadingRows i) ⟨flat u,flat_lt u⟩
  have slot : 507+i.val=flat u ↔ t.val+1=40 ∧ i=j := by
    change 507+i.val=t.val*13+j.val ↔ _
    constructor
    · intro ht
      exact ⟨by omega, Fin.ext (by omega)⟩
    · rintro ⟨ht,rfl⟩
      omega
  change (∑ d,coefficientRows i d * Friedland430Leading.samples x data.normal 40 d u)=_
  simpa only [coefficientRows,Friedland430Leading.samples,Matrix.of_apply,x,
    data.row_cast 8 rootChecks.2 rootChecks.1,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq
private def packet2x0Coeffs (_ : ℕ) : ℕ := 0
private def packet2x0Inv (_ : ℕ) : ℕ := 0
private def packet2x0 : Packet data 2 0 where
  shareDepth := 0
  quotientDepth := 0
  phases := fun i => packPowers (nodeAt i) 0 (data.inversePower (80*data.colors i))
  weights := fun _ => 0x0
  rawRows := packet2x0Coeffs
  quotientRows := packet2x0Coeffs
  leftRows := packet2x0Inv
private theorem packet2x0S : ∀ i : Fin 528,packet2x0.sharedWide i.val=encode data.radix 0 (data.scalarRow 80 i.val) := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x0Q : ∀ i : Fin 16,packet2x0.quotientWide i.val=encode data.radix 0 (packet2x0.quotientAt i.val) := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x0R : ∀ i : Fin 16,rowOK data.radix 13627 528 0 (Packet.scaledAt data i.val) packet2x0.sharedWide (data.digit (packet2x0.rawRows i.val))=true := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x0I : ∀ i : Fin 0,rowOK data.radix 13627 16 0 (data.digit (packet2x0.leftRows i.val)) packet2x0.quotientWide (oneAt i.val)=true := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x0Good : packet2x0.Good := ⟨by decide +kernel,packet2x0S,packet2x0Q,packet2x0R,packet2x0I⟩
private def packet5x0Coeffs (_ : ℕ) : ℕ := 0
private def packet5x0Inv (_ : ℕ) : ℕ := 0
private def packet5x0 : Packet data 5 0 where
  shareDepth := 0
  quotientDepth := 0
  phases := fun i => packPowers (nodeAt i) 0 (data.inversePower (200*data.colors i))
  weights := fun _ => 0x0
  rawRows := packet5x0Coeffs
  quotientRows := packet5x0Coeffs
  leftRows := packet5x0Inv
private theorem packet5x0S : ∀ i : Fin 528,packet5x0.sharedWide i.val=encode data.radix 0 (data.scalarRow 200 i.val) := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0Q : ∀ i : Fin 40,packet5x0.quotientWide i.val=encode data.radix 0 (packet5x0.quotientAt i.val) := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0R : ∀ i : Fin 40,rowOK data.radix 13627 528 0 (Packet.scaledAt data i.val) packet5x0.sharedWide (data.digit (packet5x0.rawRows i.val))=true := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0I : ∀ i : Fin 0,rowOK data.radix 13627 40 0 (data.digit (packet5x0.leftRows i.val)) packet5x0.quotientWide (oneAt i.val)=true := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0Good : packet5x0.Good := ⟨by decide +kernel,packet5x0S,packet5x0Q,packet5x0R,packet5x0I⟩
private def packet5x2CoeffsPage0 : Array ℕ := #[
  0x9e20d8d4fc9b46a24c3b1c750c3760874ba779eeaf553b358c5c9ed01ca5a7e5e169fb9cad6fbbef19c676e6712,
  0x1862d68095e1110c22ee28f76ed12632aa52daa58e38191566b01d2006f719473e571dcc29bd652d851fa0342b1,
  0x366841f340afc0aed23d31a16842460656b3434284af2cb784b1aa9a8e575366a88c2d83a011620ec40ba429bba,
  0xca90899adc6a792e44a7f1361af795320077f66131221594b9249fea04d05dc31f649d671639eaa9a844374c9c9,
  0x904c7507924a1b0d3de1d341f09b379ccc27074519d37b05e4e127c08d5c346086b48778021852cb8a5ca868522,
  0x283dcba155dda87926bce4d711cc8fc0ec4a1855d17f9b03296d85a0744dd6e91f8bea75000b6757436771fc72f,
  0x3cc320c1f5c96aa895a43b6418b589633a7cdd626137a32d676f8d1664255d9ccad0805ae342c018ac4b7146fb6,
  0x332941a401b15f862cef36e49c3a3026e0455a6c12b52ace2a272dbc63e82bc4ee4d810de0f4a4e453be0c8d2f2]
private def packet5x2CoeffsPage1 : Array ℕ := #[
  0xd05de4f6781e447bd0e045a3e3b878cadfc115c1007b78378c1a5ecd56531010754d870532665cf1926282e1885,
  0x27e674b9e260dab86a7f75c6bdbc904a2a8c4353a1c66d9b59a6e463e14951169f49a7bb9eca1d0e681c330d56,
  0x75d12a387f719ed34243814989e8b136b1a690215db71843ba10cf467699980d44b2cc60647bb514f2184d92128,
  0xb67d8234f605f06bb051e2b260118364f7258d6b9f45d41e6674416169d17ffd0a41c20585731023a3df0e9d181,
  0xa7da7d8aea49ab3bf46ea6e715ea833251e5f79f2d67deeddb7c4cd14fab12d06b34048a90cd0553b131c094f63,
  0x7e32399a5ed6901a54d601db2ddf1771091245b2ca3191f6142341c7a072c093b99647cb41838ba646a2b362dc0,
  0x635c0c10a6d135bab50cb3f819ae5f46dffca281cb856ad57b7dafbe2b8dd3704e49465b3a7b791a8c479e34f0d,
  0x17a730abb08b9d482e3b3671470875c6406158914724195065c5d48e058b3fa9091896bc298f0adf566f7901d29]
private def packet5x2CoeffsPage2 : Array ℕ := #[
  0x195d8346a1231210759a6aa02b864390cabb6897ce222ec9c56c2f02345ec503b981c4209ac9c6df549b67e52e9,
  0x7db07ac58b61cb97c1f350d9e4e84a806748c48f96c45ebb90a46a3c75e18867c049faa4d6d9f609615539eadaa,
  0x983731ca51259ecff656351faa81b1ee2f812d203737907b0ba34bac7a588bd7881140c53c2cdba62f28c1c5b37,
  0x315abbc2b713a368c23a54344b7fb5b415c45baf7779b97316a05d695cf9ed4234500c2b958b9018abdfa1698fc,
  0x4ef2e6447c85a452f73b49d673635909ae70fc0a84a3a345688284f0a6d749e7bc8702960186a292342b24be437,
  0x181d58c95321946a40f78440d66bd3115e4e2872da6f436971982012709549cd5208455f481137aa4b832109a1,
  0x4770dca1f2163acda167f84d09b52f510ff3c4048f03668959e11d18d46ee9a15194371ef8fb339ad55e5759f89,
  0xcc20b0dc00492200f0a6fb29a357ad513d7ad4ad7974b563b2bd6b4f6f4e600531157106e4e962e127aabad24d5]
private def packet5x2CoeffsPage3 : Array ℕ := #[
  0xb4bd1997f00ae7663a67c4d030682b80a28bd7227566143f67e50c462da0ccdbfe4d5072f30b0ab4e7253ad0b69,
  0xd144a0689cac4f63a63831ca590482716bb2ee6a3a31601b3bbd2ace234d54f513dcac3b846f590852244fa1986,
  0xa3b574b8d6330208c737f96649c6a4be0f704c2b3e2f71779157329171fb1fd6a902a32a1e68171b28cc16790c0,
  0x42ce6afbe7418002f61a409d8a9a995860d2069809beeec3bb6fc542752072521dee90feef7b6d68e35b36153,
  0x9c62a053aea4f6223adfa61ca26d47744052689e1c7405d1dbc764340b8c32c2e0cb6e621b348c5999ebce8e366,
  0x3719d9cc779f526501cc02375538c8262001c7a14fae24ff4d1d4d10745e34c845856510da73695955ffd459cb6,
  0x55fa83118bed01c018a095d5ebfcbc346b9abf6416a46960f634c8afb2153a72d927c541ae5a6b21424a3831613,
  0xb08b1780db243151e2cd37c360d1513752830b252d0e4b4e72d5c52a3bf9bd7c4e420e8f8f1f705f965536398b7]
private def packet5x2CoeffsPage4 : Array ℕ := #[
  0x50597becb84008b5f1f52694ce3d84de6248db0b816ed0cbb59a304c08e70c52950ba20eeea4e521564a6869f83,
  0x6a62a0aa9ea7da7b0117173dcdd57b798548f95809158a2d8b291d474dcdd3184cf0293ea734c025efd18e1aaa7,
  0x645c13d556c296bddd74b8a60b8f67e2d233b932af6ad63691bfc84c82e6621ca815ec74cef547c1a1a90d319df,
  0x13959050a9268f4a172923f5d05c1672e2c16fd1185e99b644be2004b3ae4c7912a17158e581592b920d553c55d,
  0x944cfa96b9532a4a02ca87b91c2a1d500f63a9db5929df383abf4f9a88d18dcb42cdf38c020246b2c4b8189a8c3,
  0x606e494397cd262c6a96391c0b1f7b6af669c8c697d01492033d242a7f1c38337a87b0b8a55e3071d37fb42a8d1,
  0xc66ae84c3e5e70a4e563c03d4c96d046c323261a1b2fddf795aad79390cee165e76284a6d13e1a7418e02dea0cf,
  0x72cc9a4c6441a43e5a36075b1de5958e3eb1475d2e71d4ed2d49a0e3beae30cc5446af5fd635dca568a46598bcf]
private def packet5x2CoeffsPages : Array (Array ℕ) := #[packet5x2CoeffsPage0,packet5x2CoeffsPage1,packet5x2CoeffsPage2,packet5x2CoeffsPage3,packet5x2CoeffsPage4]
private def packet5x2Coeffs (i : ℕ) : ℕ := ((packet5x2CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x2InvPage0 : Array ℕ := #[
  0x152459c528d856a45c9a0c81a19440561273f1e739a4245f157d43b5ac574652b9c5b100c20634c357100e86104,
  0x1cf571a4cb2f7951da39b4b0e37d95eaf4a7ae625551cd4c5707e598b562ca116e887968c5a707a42ff671fb4e9,
  0x40851dfc91c0c6459d780ba3d84995f2dc1171d0e921eb099736585b5055b5aae0e95e13bec0db2e8fdc17c23d4,
  0xcc5e09592484df68c5cdf1c88462a04647ab650cbc98d67fa8aacad5002ec37b9f43a7ca85373af2825d47d4cd9,
  0x819521eae07055a0ca2aa42d72846ba417fbc9722988591b50dd537bc33713fb42cd744c869b8b20050c7945ef9,
  0x30ead937461e7d550b2b73a06673cb5609dbdbc42a75e2f9157bd57d056ea60247a6d5a91d20771aca0e83cd5ef,
  0x1c312093732ded85045afc1deb0fb799d620f3d367594c141a100eb431b52b11d5248693e9a7470a467a882b4fa,
  0xc144ad067526769a5a8fc03902bc6772c15b81cd38bd71a9b995698e768b42974e195b6d3f4616bd84bc9489498]
private def packet5x2InvPage1 : Array ℕ := #[
  0x1d8ce09d30c58060e8dc42b49b22cfdab069e88f76047c3880e8d5e4cb4e3f125732fb5c3ea175506cb778b30b1,
  0xfdcf13091ea278602ed7c47f28133702805b54d9662af497b2c70febd2853e2d8dfbb70e5a063b112152fc64ac,
  0x64f205d7f927a6d390074d318f171f652c8abaae103fe853d1459aaebd28b5942b1817050ccb9474f53075828eb,
  0xb2fd19970758275e82da96c098bf64f97ec2aa42e3aa985bb02a0d173b1073254a491b6f9681c4435ae5aae5603,
  0x67b0fc5c6c9a66baf60931ea8ded2bc1530743cbe2682a64149013a8343027cd0f9a9b838d9a99ff84ee486645d,
  0x3b817414deec356a58609bd79f5282132b46d0ea3e8a0aa1d90f85795e08622aef284e8b634c77eb5fe3b3b5686,
  0x93796544d730fe43e53f46c369344ca001d4b4c2e73f023c495b2cfe177e4873e8237b70fe250a8e48150cde572,
  0xbdfe382596ddd88c98b45c60818c74797a4376d60352160da4a22d37cf69fda52bdcd171e30a48225b4d24a2056]
private def packet5x2InvPage2 : Array ℕ := #[
  0x9700a9727f084b8f0b7859c054233b6218469669153756e1084718d678e5cf571a45555669f2b164ddd5a63241,
  0x676b08a080da744f7cad1999f05551563dd7c3c401b05e39c3c5a035cf9aab23a8d6392879b318dda7e1454caee,
  0x27c4724bff178a588e4d87b0aed34dfe1f20dea43428cf49fbcde960321d68d8f1de7b15c543bcab74967a7ced1,
  0x14ae7e272ed0a307b0f9381d734e206038617cd8c6063831d27b27e0468f46078af2ef771c00b4f3eea65026de6,
  0xad0aa85c6d696597f10ea87cad62465a36005e3391d862be50b9547533c7a134f5bb73a300012c0b018bdfd1c4,
  0x9bb2c12738e14f57f2e16b2be22c3b98cf8afbdb350dcb27cc6f5d30b2567d692859658549f1742286548c24913,
  0x44aac822d527c4346dccc2bf85291944b1c76dc0583afc005082d956d1b2b856df8574aae969babf03dd6d1a69b,
  0x160e234146d3908be20a1d2ff4bf3e267a2759265587344c946bcad38bdc4fe48455930ecec6e5eb8a6594d8b8d]
private def packet5x2InvPage3 : Array ℕ := #[
  0xaca9167c0ac5b06d830a4a7a81b08de5236a9b653d027cc23c336885a3565bf5ad8f3fa46f2b92bfc1da193b029,
  0xa0a21d365d2f349ad6e33179dc8799e44d3d70ab59454daa014e7566cd675546a5bd50fc67c6a293064078087e]
private def packet5x2InvPages : Array (Array ℕ) := #[packet5x2InvPage0,packet5x2InvPage1,packet5x2InvPage2,packet5x2InvPage3]
private def packet5x2Inv (i : ℕ) : ℕ := ((packet5x2InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x2 : Packet data 5 2 where
  shareDepth := 1
  quotientDepth := 5
  phases := fun i => packPowers (nodeAt i) 2 (data.inversePower (200*data.colors i))
  weights := fun _ => 0x4001
  rawRows := packet5x2Coeffs
  quotientRows := packet5x2Coeffs
  leftRows := packet5x2Inv
private def packet5x2SAt (index : ℕ) : Prop := packet5x2.sharedWide index=encode data.radix 26 (data.scalarRow 200 index)
private theorem packet5x2SFrom0 : RowRange packet5x2SAt 0 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom24 : RowRange packet5x2SAt 24 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom48 : RowRange packet5x2SAt 48 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom72 : RowRange packet5x2SAt 72 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom96 : RowRange packet5x2SAt 96 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom120 : RowRange packet5x2SAt 120 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom144 : RowRange packet5x2SAt 144 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom168 : RowRange packet5x2SAt 168 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom192 : RowRange packet5x2SAt 192 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom216 : RowRange packet5x2SAt 216 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom240 : RowRange packet5x2SAt 240 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom264 : RowRange packet5x2SAt 264 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom288 : RowRange packet5x2SAt 288 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom312 : RowRange packet5x2SAt 312 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom336 : RowRange packet5x2SAt 336 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom360 : RowRange packet5x2SAt 360 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom384 : RowRange packet5x2SAt 384 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom408 : RowRange packet5x2SAt 408 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom432 : RowRange packet5x2SAt 432 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom456 : RowRange packet5x2SAt 456 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom480 : RowRange packet5x2SAt 480 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2SFrom504 : RowRange packet5x2SAt 504 24 := by
  unfold RowRange packet5x2SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2S (i : Fin 528) : packet5x2.sharedWide i.val=encode data.radix 26 (data.scalarRow 200 i.val) := by
  simpa only [packet5x2SAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x2SFrom0 packet5x2SFrom24) (rowRange_append packet5x2SFrom48 packet5x2SFrom72)) (rowRange_append (rowRange_append packet5x2SFrom96 packet5x2SFrom120) (rowRange_append packet5x2SFrom144 packet5x2SFrom168))) (rowRange_append (rowRange_append (rowRange_append packet5x2SFrom192 packet5x2SFrom216) (rowRange_append packet5x2SFrom240 packet5x2SFrom264)) (rowRange_append (rowRange_append packet5x2SFrom288 packet5x2SFrom312) (rowRange_append packet5x2SFrom336 packet5x2SFrom360)))) (rowRange_append (rowRange_append (rowRange_append packet5x2SFrom384 packet5x2SFrom408) (rowRange_append packet5x2SFrom432 packet5x2SFrom456)) (rowRange_append packet5x2SFrom480 packet5x2SFrom504))) i)
private def packet5x2QAt (index : ℕ) : Prop := packet5x2.quotientWide index=encode data.radix 26 (packet5x2.quotientAt index)
private theorem packet5x2QFrom0 : RowRange packet5x2QAt 0 12 := by
  unfold RowRange packet5x2QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2QFrom12 : RowRange packet5x2QAt 12 12 := by
  unfold RowRange packet5x2QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2QFrom24 : RowRange packet5x2QAt 24 12 := by
  unfold RowRange packet5x2QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2QFrom36 : RowRange packet5x2QAt 36 4 := by
  unfold RowRange packet5x2QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2Q (i : Fin 40) : packet5x2.quotientWide i.val=encode data.radix 26 (packet5x2.quotientAt i.val) := by
  simpa only [packet5x2QAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet5x2QFrom0 packet5x2QFrom12) (rowRange_append packet5x2QFrom24 packet5x2QFrom36)) i)
private def packet5x2RAt (index : ℕ) : Prop := rowOK data.radix 13627 528 26 (Packet.scaledAt data index) packet5x2.sharedWide (data.digit (packet5x2.rawRows index))=true
private theorem packet5x2RFrom0 : RowRange packet5x2RAt 0 6 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2RFrom6 : RowRange packet5x2RAt 6 6 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2RFrom12 : RowRange packet5x2RAt 12 6 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2RFrom18 : RowRange packet5x2RAt 18 6 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2RFrom24 : RowRange packet5x2RAt 24 6 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2RFrom30 : RowRange packet5x2RAt 30 6 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2RFrom36 : RowRange packet5x2RAt 36 4 := by
  unfold RowRange packet5x2RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2R (i : Fin 40) : rowOK data.radix 13627 528 26 (Packet.scaledAt data i.val) packet5x2.sharedWide (data.digit (packet5x2.rawRows i.val))=true := by
  simpa only [packet5x2RAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet5x2RFrom0 packet5x2RFrom6) (rowRange_append packet5x2RFrom12 packet5x2RFrom18)) (rowRange_append (rowRange_append packet5x2RFrom24 packet5x2RFrom30) packet5x2RFrom36)) i)
private def packet5x2IAt (index : ℕ) : Prop := rowOK data.radix 13627 40 26 (data.digit (packet5x2.leftRows index)) packet5x2.quotientWide (oneAt index)=true
private theorem packet5x2IFrom0 : RowRange packet5x2IAt 0 12 := by
  unfold RowRange packet5x2IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2IFrom12 : RowRange packet5x2IAt 12 12 := by
  unfold RowRange packet5x2IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2IFrom24 : RowRange packet5x2IAt 24 2 := by
  unfold RowRange packet5x2IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x2I (i : Fin 26) : rowOK data.radix 13627 40 26 (data.digit (packet5x2.leftRows i.val)) packet5x2.quotientWide (oneAt i.val)=true := by
  simpa only [packet5x2IAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet5x2IFrom0 packet5x2IFrom12) packet5x2IFrom24) i)
private theorem packet5x2Good : packet5x2.Good := ⟨by decide +kernel,packet5x2S,packet5x2Q,packet5x2R,packet5x2I⟩
private def packet5x3CoeffsPage0 : Array ℕ := #[
  0x208874a238c7a71eb60e5ef92b6d055e7274270955c7ef9e20d8d4fc9b46a24c3b1c750c3760874ba779eeaf553b358c5c9ed01ca5a7e5e169fb9cad6fbbef19c676e6712,
  0x326ae9474ec359476895d52d66aeaf88298d82757d0701862d68095e1110c22ee28f76ed12632aa52daa58e38191566b01d2006f719473e571dcc29bd652d851fa0342b1,
  0x55c52cefb20b896385332491b4903c45050467242a74c366841f340afc0aed23d31a16842460656b3434284af2cb784b1aa9a8e575366a88c2d83a011620ec40ba429bba,
  0xc6b6a0eae14209f337d01870255e6c7a1fd579c3eab09ca90899adc6a792e44a7f1361af795320077f66131221594b9249fea04d05dc31f649d671639eaa9a844374c9c9,
  0x3060a7ac6120123a399158f82df2b87d2ed1c193b51ba904c7507924a1b0d3de1d341f09b379ccc27074519d37b05e4e127c08d5c346086b48778021852cb8a5ca868522,
  0x300baa029c6282aee52ad701a211ca799e323a51804da1283dcba155dda87926bce4d711cc8fc0ec4a1855d17f9b03296d85a0744dd6e91f8bea75000b6757436771fc72f,
  0x1603ddd539a57a143a07aa0b0a121bb5a0d013bcb11193cc320c1f5c96aa895a43b6418b589633a7cdd626137a32d676f8d1664255d9ccad0805ae342c018ac4b7146fb6,
  0x182a267ab47d0724620b555bea6791bb6c9005fb8899de332941a401b15f862cef36e49c3a3026e0455a6c12b52ace2a272dbc63e82bc4ee4d810de0f4a4e453be0c8d2f2]
private def packet5x3CoeffsPage1 : Array ℕ := #[
  0x263a7462104a628713f42cf66be2bc82ae738373ac0ad05de4f6781e447bd0e045a3e3b878cadfc115c1007b78378c1a5ecd56531010754d870532665cf1926282e1885,
  0x15245eb51a82b8498247d9225720561ebc59f584fb7172027e674b9e260dab86a7f75c6bdbc904a2a8c4353a1c66d9b59a6e463e14951169f49a7bb9eca1d0e681c330d56,
  0x4fa482b821cd8d96d45615745fe9db2b322e8aba04a275d12a387f719ed34243814989e8b136b1a690215db71843ba10cf467699980d44b2cc60647bb514f2184d92128,
  0x30e7597036449c5e936ebd9837d65cb2b7f94048ca313db67d8234f605f06bb051e2b260118364f7258d6b9f45d41e6674416169d17ffd0a41c20585731023a3df0e9d181,
  0x179b569ac994fe5bbd1c8f268720f3f19fc118caed324a7da7d8aea49ab3bf46ea6e715ea833251e5f79f2d67deeddb7c4cd14fab12d06b34048a90cd0553b131c094f63,
  0x104724295e01734a4536264fe5150830ab269b393f9e097e32399a5ed6901a54d601db2ddf1771091245b2ca3191f6142341c7a072c093b99647cb41838ba646a2b362dc0,
  0x2ee4392e5f1cff082b74452d70d39218a081c12959e45b635c0c10a6d135bab50cb3f819ae5f46dffca281cb856ad57b7dafbe2b8dd3704e49465b3a7b791a8c479e34f0d,
  0x313566705e39a483f58c1a45c91fef68815cbdb700e9bd17a730abb08b9d482e3b3671470875c6406158914724195065c5d48e058b3fa9091896bc298f0adf566f7901d29]
private def packet5x3CoeffsPage2 : Array ℕ := #[
  0x26ec569ed1aa6525d2964a07e4dcc0687f586db2d3cc07195d8346a1231210759a6aa02b864390cabb6897ce222ec9c56c2f02345ec503b981c4209ac9c6df549b67e52e9,
  0xc1ec488ec0a829b4b68d060c3675faf291463b92bca537db07ac58b61cb97c1f350d9e4e84a806748c48f96c45ebb90a46a3c75e18867c049faa4d6d9f609615539eadaa,
  0x316c0ae26f4449f0c5777d4afa60d33e002cfe9c86985c983731ca51259ecff656351faa81b1ee2f812d203737907b0ba34bac7a588bd7881140c53c2cdba62f28c1c5b37,
  0x1ec3b8827cca486daeb676a649d1708bd34ed33484589e315abbc2b713a368c23a54344b7fb5b415c45baf7779b97316a05d695cf9ed4234500c2b958b9018abdfa1698fc,
  0x179c5536bf58db96b55f2dca9cf2e71924be94f11b5f204ef2e6447c85a452f73b49d673635909ae70fc0a84a3a345688284f0a6d749e7bc8702960186a292342b24be437,
  0x1e2ab33c6be4ef9f7c977a99d198c113c885054d3054120181d58c95321946a40f78440d66bd3115e4e2872da6f436971982012709549cd5208455f481137aa4b832109a1,
  0x6498f95f6bbc457227b748e214919a4f78f4750141af4770dca1f2163acda167f84d09b52f510ff3c4048f03668959e11d18d46ee9a15194371ef8fb339ad55e5759f89,
  0x2e936875de07534f73d24b21ecbc5bf577df3f850f174fcc20b0dc00492200f0a6fb29a357ad513d7ad4ad7974b563b2bd6b4f6f4e600531157106e4e962e127aabad24d5]
private def packet5x3CoeffsPage3 : Array ℕ := #[
  0x20ff8f4a70a188e8e35079d795b8d10d743c3592e529f7b4bd1997f00ae7663a67c4d030682b80a28bd7227566143f67e50c462da0ccdbfe4d5072f30b0ab4e7253ad0b69,
  0x1330a10c3b70a3c5d41951ff546c6dc371221793f545d1d144a0689cac4f63a63831ca590482716bb2ee6a3a31601b3bbd2ace234d54f513dcac3b846f590852244fa1986,
  0x49b9c55cc4a5be9e083b724084ba1e9970f3fa8f6dd65a3b574b8d6330208c737f96649c6a4be0f704c2b3e2f71779157329171fb1fd6a902a32a1e68171b28cc16790c0,
  0x33456f5333a982ec7fb52858296d6bc31244317b4517df0042ce6afbe7418002f61a409d8a9a995860d2069809beeec3bb6fc542752072521dee90feef7b6d68e35b36153,
  0x94f603df45c7dd01827f858f547e2b1b9cc0aeb0fae619c62a053aea4f6223adfa61ca26d47744052689e1c7405d1dbc764340b8c32c2e0cb6e621b348c5999ebce8e366,
  0x17005035fc94a8f09520dcd913bfa2ff7d9231996454c43719d9cc779f526501cc02375538c8262001c7a14fae24ff4d1d4d10745e34c845856510da73695955ffd459cb6,
  0x8315cc6f60d0a16dcc5bae6782dd6806bca0ddcf1728555fa83118bed01c018a095d5ebfcbc346b9abf6416a46960f634c8afb2153a72d927c541ae5a6b21424a3831613,
  0x1edf11018c170fd3b8796471138fad829b14d20919eda6b08b1780db243151e2cd37c360d1513752830b252d0e4b4e72d5c52a3bf9bd7c4e420e8f8f1f705f965536398b7]
private def packet5x3CoeffsPage4 : Array ℕ := #[
  0x26f18ec6763761565935651f9a25d52611a4238a0d45f250597becb84008b5f1f52694ce3d84de6248db0b816ed0cbb59a304c08e70c52950ba20eeea4e521564a6869f83,
  0x1b9b3a2308c440ef24a074b36a40f4ab13fedb819f81bd6a62a0aa9ea7da7b0117173dcdd57b798548f95809158a2d8b291d474dcdd3184cf0293ea734c025efd18e1aaa7,
  0xcf141be2bd4e9404949a33f755746551af8bc367846c9645c13d556c296bddd74b8a60b8f67e2d233b932af6ad63691bfc84c82e6621ca815ec74cef547c1a1a90d319df,
  0x11620ac93070a3a06ec84cf60b87520838e982125d446613959050a9268f4a172923f5d05c1672e2c16fd1185e99b644be2004b3ae4c7912a17158e581592b920d553c55d,
  0x3207c18ceb9c77af3b87364f86f5a6accce1c38a9d6b35944cfa96b9532a4a02ca87b91c2a1d500f63a9db5929df383abf4f9a88d18dcb42cdf38c020246b2c4b8189a8c3,
  0x34374eb8afd93a6a131c44d638a5cb487b9c61803eeb37606e494397cd262c6a96391c0b1f7b6af669c8c697d01492033d242a7f1c38337a87b0b8a55e3071d37fb42a8d1,
  0x19415978240cdc16321ac5169a232721c37b252a746e55c66ae84c3e5e70a4e563c03d4c96d046c323261a1b2fddf795aad79390cee165e76284a6d13e1a7418e02dea0cf,
  0x2f58bf26e64e4d29f08a88532e78146b2fce3a9180b9d72cc9a4c6441a43e5a36075b1de5958e3eb1475d2e71d4ed2d49a0e3beae30cc5446af5fd635dca568a46598bcf]
private def packet5x3CoeffsPages : Array (Array ℕ) := #[packet5x3CoeffsPage0,packet5x3CoeffsPage1,packet5x3CoeffsPage2,packet5x3CoeffsPage3,packet5x3CoeffsPage4]
private def packet5x3Coeffs (i : ℕ) : ℕ := ((packet5x3CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x3InvPage0 : Array ℕ := #[
  0x45ea96e59c69a618714b6d0f47e6dbec3c592f83a6556d3c196bb9c25f9ab6e627b432e4a7062c5d43141eb2ec11db494c850a419a4b5670fd042012ba200a7d13deb192,
  0x3506292c24d9a9305f406972177964c35d89baa299a2f8201d04f319d588a60ef1ca8456ffc9ad43e918e7b93b0c52c71b8337a94e9cb9cca906cf0ee87345dd1f981ae88,
  0x19467b22d6e07685ce135914c84642540dec06e2cf410691570016edac3222b6d47cea49a13470dbb8756ee406ea5dac8641736e7d41e89927dccbec4a59350fdd1119970,
  0x33962be7227b45f20140bad55ae6b4a682e0aa5b1381f79850d59150a0fc362b493a91556a22ce68fab1423792d5f73284166a728481f1f7203b438489c4266f0ace58e91,
  0x6d11cf5b6492c1ac52a49c97a5871d6cb75c500dc1737b8473400f2dd431a01305bc61321c8351007cf0def73c516505eabe48b9742979cec4abcb5527b93d8926e860ab,
  0x2de4916f0f33dd4e66013446b2d0303b4ca98ae2e9d83178f47eecba83c37151ffd30107a694fb10837d888cbc44dba47f9272cbd97c5244d8d434af2c94770dc1305af54,
  0x114d01295dfad347cba33f365af0e548cdccd5a9036b1c9cb52fb5bd63fb6d48f3bc9a55e635919a500909886bb5a7e252d4cf6d532b1b415ed3bee52c65c52918d160f2e,
  0x5e177244c2d02841f25e21509abd6b161cc4672c145fc9ec5a4b129998f593a5b19cf9a47b589b6d651d4fb6c195624ab4128a75d316d14db5f4edb2e24b2d74e695ab79]
private def packet5x3InvPage1 : Array ℕ := #[
  0x97b0a7c925008242fc6d67e2bad4c8ba2529ee026c78c687a99067d0b5551072035de8349863b50809e8d6f831cf66a32de5484b85400336bab788ec5a3d68e98d363359,
  0x258ca000e977eb8bdd3fb0388be28407775e81aba9e467983e7bebe4df87189315ecc8c72d4ee9eaf0ff168d8f2b05299c044d0b38254d1bd049ade8f80a8589e47447055,
  0x2ea76a14b826c5f1904cb5cfc50228c209b2f1e0585ed7608a518c87254d04362f7b9c54bd95aafcfce72417804886a0aec96314c9f4b065d4067d4e9a832573e77f3052d,
  0x2e7bb8133d2b4ad21747e654cc18db11aca4767010e7bc7aa82350e873b70f78dfc2deca8c349e63905f61df7656a5b3815fc78f6a87fa62a41a09b81586581050723ed70,
  0x4d716642d32db280165a7193c091395a7d87be14125715f829acbe274d48afa5e875ee3c6873e7b0cd795ae33641683a1952f13887ba3190f3fcb955bf608c91b068e025,
  0x1c1859e6e3246730569f87268b4d0465359434cb42202cc1124e3ab508bc1ae074e5712e93c9e33a766e2de21b89172cc95536b34542b198a46cb7612ec2786bbf6bd6c0c,
  0x2f465b34ba5b303392330ccc25ca8981973a488c925ddb0d4ea60a302a1a4ae6d109a3857161b0ab548bddbd31bca33ada17c70cc9882bed11bbcd5cbc7801f178b386c2f,
  0xd4952bde8489b8459ab35f6491331e171151ee234906e4950c4e8cc1bdc77900be2de43364aa700c3b159f63cd447a20c8a299f4625c351a5a85f35a54b825720cfed69e]
private def packet5x3InvPage2 : Array ℕ := #[
  0x2fe9308d87c504e563c64059e5f59f01a2fa8826d3ddb7c6fe9344e2d05523ee0c454b8dde1091aab7488c685b5533fbe9d2047905232b5a54fdb0e95858b76d4459bb476,
  0x5d3cf65b1c0f9dec8a045ec3450f366c85a91cc84e150a0271c36e1c6bb161143312448a2390dd93190afde808888e3196c5c4a2da1f6a45f7f62e09b31ce8bcf8c6e845,
  0x9e3142e64678a4de65881be662094d844ec0174c1c5e2a32ee3e20901e12ef0896206cfe29212d48275c3117d62dad487340f6e8c417c66e304d394cfcb812a2cca5dcf9,
  0x3018d0f0cb26ae42b83cc179a8943249374d65ab7f4f7b202989a84815e34209de6b37acc5c7745dba9b294f23c34ab34ec77060ad7dfaed1745677d6ab382024423b0138,
  0x4ec5e9acf7bc81dca7c469ab5dd6f8e06e4c861e330c20e9e76f4b9c3e19e05db4a5d141ba1cd3a5a8b9861b3b73924276960b74ed15abb33a46b2b4391d827d7661a594,
  0x3ec343e25368a8a42a435659a6d1b496b789e7ba7d7472afe47b4111ef7549c9057922de776003309f21c5864ce65d246b3888b3f23504c8dee8e4621a7d41f8bb634b68,
  0x15cb511c9fe6b96d7597e55e54fde6d43bfa64b16e4f166b194e8bcceebc0c3a031b4a809d8c3cf4601bc0cf28d88868c32843086b3153b21a982ff61de2385e10a6c13ba,
  0x52fa8352c12da24f3829093817e5218c8799aba93534dd3cc83a61c87fc67f0b34a745bcd7c9e3639af04686ac941a8fa5b592d36e57b17f0c2d0189545066c6cb84aac1]
private def packet5x3InvPage3 : Array ℕ := #[
  0x7a12fd4aaf6226fb185cd8cccadc22b8384338a004475c33df9f36e1e7985065f3902ceb49895378737ca4b4395ccd10f667b293e2d172d2c16508e44851bdf23a38a3f4,
  0x2de169fead92084b9b251279b2e78e5a905f307c1541dd50dc5c64a5e7da4e0c54533a31d0b5ed8267eb09f3849f32477c0934952c80f69a5f0e6d4850d941c6048a7d77c,
  0x1eb704e4fed1be540eba4122d6d85b0cc72aef04d94911851751211642ca612e2658922bedd43035728deda6138324d390e5bb2b2c541b8e0741799de638760fa01e02357,
  0x1e07a9cff6c6a54ce69b73697e4225abcf32d0287d45dadb8951a7d332f122946f449942accd572d1e1508a59411e3bb258ea3ae8169b73d94a5d370720d669ff8b28d4a,
  0x322ab69553db5ee200503d04c72b5da4a0f4445bd1466e6690de8a92f1c21ba2b1a2a74329378f30fc57d16dd3423c530e1d42488325e3f32b1887089d15c24f8117f1b29,
  0x16d70252f96355e724a851ec72b094073bd235cd145922635ea6e637e338cf70b79c5b823cca7d89b14ddabf3d5cf175db95ff6c8c5880c5946f18da8371d2d60b008e5e2,
  0xd04a94910fa845e1043fa7afaaac343c6a2be6684e4212fa53f66cc05bf931ed611f01b10a6ba159d18af99432490d1122ed907f5fd041ac79d42c2be5a80c7009d1672d,
  0x25acab614ef98aa54a727f353bb94c52a87409049ea5cdae02347938eb335dc56c4d059608c01aba72835eb6cec666bd1788f62c60ece651a3869b3dd773451a8861cf45f]
private def packet5x3InvPage4 : Array ℕ := #[
  0x2888be70719760936a21891f825a4db3beb71c44ec95e90b8e6789f1e1d54b0d3b6c9d12cb74400952ceafd8b4fece6689a3a4167623b653c7398bf560c50eca2511c651f,
  0xdf7242110e48840de7fe23f912dcea463c59b899f2a3d59b2746bfc1b414ff27725976a3ba794972ae6c86337666d89d71b2a55d1b19b4d415b323df2e82742a596f2784,
  0x33836c64ab67b6dea164b470ca7634e1977414b0ecd7ad224ddd4c77298ba8bb40487714529a1e01744e48c3cf60a123fd4046904efdfbcab3c8c0be5a1c0b0f0a4bb9080,
  0xce2839ad0a09b0a4f407d120584224345f2cb244d58a51131b7f7a7d3cdc19d747284db81ab5ece481b5fd7c1056f99203198ad884fa7f2ae44b72e74d81cb4662377328,
  0x1c50030a382cf4af8b4d92de23cc84719ae88aa4e725370e3ee9456857de2b514a9a5fe038755055d15f510f60fef31b9996ecb7543c09eb2baa0c4721762c667014adc19,
  0x263bcad2feb9b18b5ed1cb392967d09a067c8b0c6f43d371010a17346e1ec32259ba5c6eeeb03f465417ad75b725b66cfdf28e822f43f673e1483511c541aa4d4dc809b1d,
  0x44a8869e72b3d4d034a4eab7cd41068138c03d4499e14bb298307e2510e34f0cfd40f4469b1c31ce68cc1a1104e22719cdd78c07efe2986a5723881e2c2d86ce16b79d8a]
private def packet5x3InvPages : Array (Array ℕ) := #[packet5x3InvPage0,packet5x3InvPage1,packet5x3InvPage2,packet5x3InvPage3,packet5x3InvPage4]
private def packet5x3Inv (i : ℕ) : ℕ := ((packet5x3InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x3 : Packet data 5 3 where
  shareDepth := 2
  quotientDepth := 6
  phases := fun i => packPowers (nodeAt i) 3 (data.inversePower (200*data.colors i))
  weights := fun _ => 0x10004001
  rawRows := packet5x3Coeffs
  quotientRows := packet5x3Coeffs
  leftRows := packet5x3Inv
private def packet5x3SAt (index : ℕ) : Prop := packet5x3.sharedWide index=encode data.radix 39 (data.scalarRow 200 index)
private theorem packet5x3SFrom0 : RowRange packet5x3SAt 0 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom24 : RowRange packet5x3SAt 24 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom48 : RowRange packet5x3SAt 48 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom72 : RowRange packet5x3SAt 72 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom96 : RowRange packet5x3SAt 96 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom120 : RowRange packet5x3SAt 120 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom144 : RowRange packet5x3SAt 144 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom168 : RowRange packet5x3SAt 168 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom192 : RowRange packet5x3SAt 192 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom216 : RowRange packet5x3SAt 216 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom240 : RowRange packet5x3SAt 240 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom264 : RowRange packet5x3SAt 264 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom288 : RowRange packet5x3SAt 288 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom312 : RowRange packet5x3SAt 312 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom336 : RowRange packet5x3SAt 336 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom360 : RowRange packet5x3SAt 360 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom384 : RowRange packet5x3SAt 384 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom408 : RowRange packet5x3SAt 408 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom432 : RowRange packet5x3SAt 432 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom456 : RowRange packet5x3SAt 456 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom480 : RowRange packet5x3SAt 480 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3SFrom504 : RowRange packet5x3SAt 504 24 := by
  unfold RowRange packet5x3SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3S (i : Fin 528) : packet5x3.sharedWide i.val=encode data.radix 39 (data.scalarRow 200 i.val) := by
  simpa only [packet5x3SAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x3SFrom0 packet5x3SFrom24) (rowRange_append packet5x3SFrom48 packet5x3SFrom72)) (rowRange_append (rowRange_append packet5x3SFrom96 packet5x3SFrom120) (rowRange_append packet5x3SFrom144 packet5x3SFrom168))) (rowRange_append (rowRange_append (rowRange_append packet5x3SFrom192 packet5x3SFrom216) (rowRange_append packet5x3SFrom240 packet5x3SFrom264)) (rowRange_append (rowRange_append packet5x3SFrom288 packet5x3SFrom312) (rowRange_append packet5x3SFrom336 packet5x3SFrom360)))) (rowRange_append (rowRange_append (rowRange_append packet5x3SFrom384 packet5x3SFrom408) (rowRange_append packet5x3SFrom432 packet5x3SFrom456)) (rowRange_append packet5x3SFrom480 packet5x3SFrom504))) i)
private def packet5x3QAt (index : ℕ) : Prop := packet5x3.quotientWide index=encode data.radix 39 (packet5x3.quotientAt index)
private theorem packet5x3QFrom0 : RowRange packet5x3QAt 0 12 := by
  unfold RowRange packet5x3QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3QFrom12 : RowRange packet5x3QAt 12 12 := by
  unfold RowRange packet5x3QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3QFrom24 : RowRange packet5x3QAt 24 12 := by
  unfold RowRange packet5x3QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3QFrom36 : RowRange packet5x3QAt 36 4 := by
  unfold RowRange packet5x3QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3Q (i : Fin 40) : packet5x3.quotientWide i.val=encode data.radix 39 (packet5x3.quotientAt i.val) := by
  simpa only [packet5x3QAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet5x3QFrom0 packet5x3QFrom12) (rowRange_append packet5x3QFrom24 packet5x3QFrom36)) i)
private def packet5x3RAt (index : ℕ) : Prop := rowOK data.radix 13627 528 39 (Packet.scaledAt data index) packet5x3.sharedWide (data.digit (packet5x3.rawRows index))=true
private theorem packet5x3RFrom0 : RowRange packet5x3RAt 0 6 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3RFrom6 : RowRange packet5x3RAt 6 6 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3RFrom12 : RowRange packet5x3RAt 12 6 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3RFrom18 : RowRange packet5x3RAt 18 6 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3RFrom24 : RowRange packet5x3RAt 24 6 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3RFrom30 : RowRange packet5x3RAt 30 6 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3RFrom36 : RowRange packet5x3RAt 36 4 := by
  unfold RowRange packet5x3RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3R (i : Fin 40) : rowOK data.radix 13627 528 39 (Packet.scaledAt data i.val) packet5x3.sharedWide (data.digit (packet5x3.rawRows i.val))=true := by
  simpa only [packet5x3RAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet5x3RFrom0 packet5x3RFrom6) (rowRange_append packet5x3RFrom12 packet5x3RFrom18)) (rowRange_append (rowRange_append packet5x3RFrom24 packet5x3RFrom30) packet5x3RFrom36)) i)
private def packet5x3IAt (index : ℕ) : Prop := rowOK data.radix 13627 40 39 (data.digit (packet5x3.leftRows index)) packet5x3.quotientWide (oneAt index)=true
private theorem packet5x3IFrom0 : RowRange packet5x3IAt 0 12 := by
  unfold RowRange packet5x3IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3IFrom12 : RowRange packet5x3IAt 12 12 := by
  unfold RowRange packet5x3IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3IFrom24 : RowRange packet5x3IAt 24 12 := by
  unfold RowRange packet5x3IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3IFrom36 : RowRange packet5x3IAt 36 3 := by
  unfold RowRange packet5x3IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x3I (i : Fin 39) : rowOK data.radix 13627 40 39 (data.digit (packet5x3.leftRows i.val)) packet5x3.quotientWide (oneAt i.val)=true := by
  simpa only [packet5x3IAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet5x3IFrom0 packet5x3IFrom12) (rowRange_append packet5x3IFrom24 packet5x3IFrom36)) i)
private theorem packet5x3Good : packet5x3.Good := ⟨by decide +kernel,packet5x3S,packet5x3Q,packet5x3R,packet5x3I⟩
theorem rank_from_chart (chart : Chart 13627 10 507 4542 13 528)
    (colors : ∀ d,data.color d=(colour (r:=4542) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,507,4430] 4542 := by
  have W2x0 := chart.marked_light data packet2x0 colors normals (8 : ZMod 13627) rootChecks.2 rootChecks.1 light ordinaryInjective packet2x0Good (by decide)
  have W5x0 := chart.marked_light data packet5x0 colors normals (8 : ZMod 13627) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x0Good (by decide)
  have W5x2 := chart.marked_light data packet5x2 colors normals (8 : ZMod 13627) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x2Good (by decide)
  have W5x3 := chart.marked_light data packet5x3 colors normals (8 : ZMod 13627) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x3Good (by decide)
  let mark (i : Fin 23) := if i.val<1 then 80 else if i.val<2 then 200 else if i.val<3 then 202 else 203
  let width (i : Fin 23) := if i.val<1 then 78 else if i.val<2 then 195 else if i.val<3 then 197 else 198
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i <;> first | exact W2x0 | exact W5x0 | exact W5x2 | exact W5x3
end B507Numbers

end

section

namespace B507Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 13627) := ⟨by norm_num⟩
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 11 0x37900800e0180280400600800800
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x46d63591a38cd464631117f8bb45b62c915b8a94526281138897c49a23b114885c40a1f30f0873c37a1ad0cd86242ee1650a9850425e11d08583e41ce0d506182c413e08d03d81a40ae045019808401dffcff57f63f8dfb4fd17e4bf01f6efae7d2be75f28f8b7c13de5ee0f677af3d55e98f4379d3cc5e50f1f78b3c39e0aefc779bba9dc2ed8767bb19d7aeb4755ba89d32e90743b9f9ceae6c731b969ca2e4871fb8d9c5ae2470db849c12e006fbb7b9bcaddc6e9b729b82db86d7b699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a62d2868fb459a1ad0467db3c99d2ce066bb33998ccbd65a32ad944c99648321d8fcc75636318d8b6c526253105870c2f6133075828c0b6012fe57e0be75ef2f55798bc35dd2ec5750b9f5cb2e35708b7b5b92da56c0b575a72d15678b335952c85630b0f5832bf95eaaec571ab695a4ac95602add55caa554e2a4d514a8153c29bd4cca5d52a292d484a39518289d43ca15506280d3f49f14f4277d3ac9cd4e226ed3649a94d0265d31c9854be25cd2d49614ac253d28c93d49a24ad244919488241d1fc8f5476238d1b48d146422fd16c8ad452226d12488944021dd0dc86542e214d09484141c20bd04c81d40a202d0047f93f81fa4fc27d83e79f18f7a7b43d59e88f327903c39df8eea76c3b21d6cea47493a01cdce5c72538e1c4ce1470137c1bbcdcc6dd36a1b2cd846b93581a9cd3c6953461a0ccf66723349980cb064f32318f4c6862b3111864c206072ff17d4bd85e32ed1744b925c02db96bcb4c59d2ca162cb045792b8159cabc5552a6150ca74531294147ca2c50e28293f09e64ea270936099e4c625f12d49584a324d124491047f23b11b48c845b2291124880437217109483841320510047f03ef1f30f747a83cb1e18ee87623a81cf8e5871a3841bd8dc86d23601ab8d3868a33c1998ca86423181878c185fa2f41758b885b22d01638af856a2ac1518a6852228813f89d84da26412d894849224011b88b844a21c10988284021f80f787983ba1d40e587083721b00d3867832a18c0c185e82e21680af855829a14409d84c825212008b843820a0fc07983a81c20d8067831817a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x23a4fd76ee2f853cc7eb2f80fd43f51d17eb376d7c09e53f517bc7e81f98e83f55bb4bdf4f21fa4bdc3f30fc473dfa8dd95ef278cfd05ed1f907de39cfd36ec2f753c47e72f60fc43ed1cd7e9375d7b89e13f317ac7e01f58e63f45bacbdb4f01f94bd43ef0fa472dfa0dd55ed277cfc85e91f707ce394fcf6ea2f653bc7e32f40fb43e51c97e7374d7b09dd3f1179c7d81f18e43f35ba4bd74ee1f84bcc3eb0f8471df98dd15eb276cfc05e51f507be38cfcb6e82f553b47df2f20fa43dd1c57e5373d7a89d93ef178c7d01ed7e4b7397a69d83ee97887ce1ec8e1bf21b9abd24eb9f70bc23e60f5c709f8edcc5e8a758fb65e01f287aa382fc66e5af413aa7da2ef8f903d31c07e2b72979e9d43ec97787c61e88dfbf11b92bce4e99f60bba3e20f3c6f9f86dc85e6a748fae5dc1f0879a37afc26e3af313a27d62ed8f803cb1bc7e0b7197969d03ea97687be1e48ddbf01b8abca4e79f50bb23de0f1c6e9f7edc45e4a738fa65d81ee8789f7cdc35e42734fa45d71ee0786370fbd6e12f1d3987d12eb0f6c3c11b77de370578c9cb3e817547b41df8db3eedb80bc54e51f3cba83d90ef46d5f74dbf5e22724f9c5d31ec0776368fb96df2f0d3907cd2e90f5c3b91b37dc36f57849c73e617447ac1db8d93eddb78bc14e31f2cba03d50ed46c5f6cdbb5e02714f945cf1ea0766360fb56dd2efd3887c92e70f4c3b11af7da36e577c9c33e417347a41d78d73ecdb70bbd4e11f1cb983d10eb46b5f64db75de2704f8c5cb1e80756358fb16db2eed3807c52e50f3c3a91ab7d836d57749bf3e2172479c1d38d53ebdb68bb94df1f0cb903cd0e946a5f5cdb35dc26f4f845c71e60746350fad6d92edd3787c12e30f2c3a11a77d636c576c9bb3e017147941cf8d33eadb60bb54dd1efcb883c90e74695f54daf5da26e4f7c5c31e40736348fa96d72ecd3707bd2e10f1c3991a37d436b57649b73de170478c1cb8d13e9db58bb14db1eecb803c50e54685f4cdab5d826d4f745bf1e20726340fa56d52ebd3687b92df0f0c39119f7d236a575c9b33dc16f47841c78cf3e8db50bad4d91edcb783c10e34675f44da75d626c4f6c5bb1e00716338fa16d32ead3607b52dd0efc388fa06d2aea935e7b42dc8ef838719a7cfb6917529ae3d996e077a1c28ccbe79b46ba84d69ec8b6e3bc0e0c661f3ada25d3a6b0f625b61dd870232ef9c6d0ae993567b02da8ee837ef9b6d02e953547af2da0ee437d1957cd367d7489a93d716cc7701bd8ca3e65b3cba34d41eb4b643b70de464df30d9d5d1269cf585b11db06ee324f976ce2e8534c7ab2d80ed43751917cb366d7409a53d516bc7681b98c83e55b34b9f4d21ea4b5c3b30dc463df28d995cf268cf505ad1d906de31cf936cc2e753447a72d60ec436d18d7c9365d7389a13d316ac7601b58c63e45b2cb9b4d01e94b543af0da462df20d955cd267cf485a91d706ce314f8f6ca2e6533c7a32d40eb43651897c7364d73099d3d1169c7581b18c43e35b24b974ce1e84b4c3ab0d8461df18d915cb266cf405a51d506bdf16d905caa668f3e5a41d486ba30af8a6c7ae5133279e2d18ea035b1847c4b6397269983ce968874e1ac8c1be21b1ab924cb9e70b423a60d5c609f0ed8c5c8a658f365a01d286aa302f866c5ae4132a79a2cf8e903531807c2b62971e9943cc96787461a88bfbe11b12b8e4c99e60b3a3a20d3c5f9f06d885c6a648f2e59c1d0869a2faf826c3ae313227962cd8e8034b17c7c0b6197169903ca966873e1a48bdbe01b0ab8a4c79e50b3239e0d1c5e9efed845c4a638f265981ce868a2f2f7e6c1ae2131a7922cb8e703431787beb60970e98c3c896587361a08bbbdf1b02b864c59e40b2a39a0cfc5d9ef6d805c2a628f1e5941cc867a2eaf7a6bfae1131278e2c98e6033b1747bcb5f97069883c6964872e19c8b9bde1afab824c39e30b223960cdc5c9eeed7c5c0a618f165901ca866a2e2f766bdae0130a78a2c78e503331707bab5e96fe9843c496387261988b7bdd1af2b7e4c19e20b1a3920cbc5b9ee6d785bea608f0e58c1c8865a2daf726bbadf13027862c58e4032b16c7b8b5d96f69803c2962871e1948b5bdc1aeab7a4bf9e10b1238e0c9c5a9eded745bca5f8f065881c6864a2d2f6e6b9ade12fa7822c38e303231687b6b5c96ee97c3c096187161908b3bdb1ae2b764bd9e00b0a38a0c7c599ed6d705baa5e8efe5841c4863a2caf6a6b7add12f277e2c18e2031b1647b4b5b96e69783be960870e18c8b1bda1adab724bb9df0b023860c5c589eced6c5b8a5d8ef65801c2862a2c2f666b5adc12ea77a2bf8e103131607b2b5a96de9743bc95f87061888afbd91ad2b6e4b99de0afa3820c3c579ec6d685b6a5c8eee57c1c0861a2baf626b3adb12e27762bd8e0030b15c7b0b5996d69703ba95e86fe1848adbd81acab6a4b79dd0af237e0c1c569ebed645b4a5b8ee65781be860a2b2f5e6b1ada12da7722bb8df03031587aeb5896ce96c3b895d86f61808abbd71ac2b664b59dc0aea37a0bfc559eb6d605b2a5a8ede5741bc85fa2aaf5a6afad912d276e2b98de02fb1547acb5796c69683b695c86ee17c8a9bd61abab624b39db0ae23760bdc549eaed5c5b0a598ed65701ba85ea2a2f566adad812ca76a2b78dd02f31507aab5696be9643b495b86e61788a7bd51ab2b5e4b19da0ada3720bbc539ea6d585aea588ece56c1b885da29af526abad712c27662b58dc02eb14c7a8b5596b69603b295a86de1748a5bd41aaab5a4af9d90ad236e0b9c529e9ed545aca578ec65681b685ca292f4e6a9ad612ba7622b38db02e31487a6b5496ae95c3b095986d61708a3bd31aa2b564ad9d80aca36a0b7c519e96d505aaa568ebe5641b485b9e94d4f5aa2564ebc5631b405b6288f496a72d4d2b075d2b10d9c2d91437a435356a49573ae15846cc16b8a13d1da98b514ab1d6cac03650b54505e8cd4b5a82554eb455f1b205a6280f456a52d3d2a87592af0d8c2d113f7a2352569c9533ac15746c416789f3d0da90b4d4a91d5cab83610b344f5e84d475a62544eac55b1b00596278f416a32d2d2a07552ad0d7c2c913b7a0351569494f3aa15646bc16389d3cfda88b494a71d4cab035d0b13cf9a86b484a69d48aae35c0b0c4e1e7ad425a3a530ea25561ad8581e78d415a3252cea05551ad057e26cf3b6a02d1529474f2aa0d642bd13579d34fd6889493a7154c6b015d89a3ce5a7cb434a41d34aa43570ae44cde70d3d5a1251ce985511ab056e264f3769e2d0528c74b2a80d542b513179b34ed6809453a5153c6a81598983cd5a74b3f4a21d24a9c3530ac44bde68d3959f250ce9054d1a9055e25cf3369c2cf52847472a60d442ad12d79934dd6789413a3152c6a01558963cc5a6cb3b4a01d14a9434f0aa44ade60d3559d24fce885491a7054e254f2f69a2ce527c7432a40d342a512979734cd67093d3a1151c6981518943cb5a64b3749e1d04a8c34b0a8449de58d3159b24ece805451a5053e24cf2b6982cd527473f2a20d2429d12579534bd66893939f150c69014d8923ca5a5cb3349c1cf4a843470a6448de50d2d59924dce785411a3052e244f276962cc526c73b2a00d1429512179334ad66093539d14fc6881498903c95a54b2f49a1ce4a7c3430a4447de48d2959724cce7053d1a1051e23cf236942cb526473729e0d0428d11d791349d65893139b14ec68014588e3c85a4cb2b4981cd4a7433f0a2446de40d2559524bce6853919f050e234f1f6922ca525c73329c0cf428511978f348d65092d39914dc67814188c3c75a44b274961cc4a6c33b0a0445de38d2159324ace6053519d04fe22cf1b6902c9525472f29a0ce427d11578d347d64892939714cc67013d88a3c65a3cb234941cb4a6433709e444de30d1d591249ce5853119b04ede2ed1c590a498e5653019a84ea222f1668dac8124a72a2978cd027311078ab46963e92439494b8666138887bc51a32b1e4919ca0a5a33209bc439e26d1858ea488e4e52c19884d9e24d1758e2484e4c52b19804d6218f1168b2c6d2407252950cbc26910b788345563491f39214a465c1338853c3da28b1948f1c8ca5032d0994425e1cd1358c2474e4452719604c6210f0d6892c5d2387212930cac261107786344562c91b390149465412f8833c2da20b1548d1c7ca483290974415e14d0f58a2464e3c52319404b6208f096872c4d23071d2910c9c259103784343562491738e148464c12b8813c1da18b1148b1c6ca403250954405e0cd0b5882454e3451f19204a6200f056852c3d22871928f0c8c2510ff782342561c91338c147464412787f3c0da10b0d4891c5ca3832109343f5e04d075862444e2c51b19004961f8f016832c2d22071528d0c7c2490fb780341561490f38a146463c12387d3bfda08b094871c4ca3031d09143e5dfcd035842434e2451718e04861f0efd6812c1d21871128b0c6c2410f777e340560c90b388145463411f87b3beda00b054851c3ca2831908f43d5df4cff5822424e1c51318c04761e8ef967f2c0d21070d2890c5c2390f377c33f5604907386144462c11b8793bdd9f8b014831c2ca2031508d43c5deccfb5802414e1450f18a04661e0ef567d2bfd2087092870c4c2310ef77a33e55fc90338414346241178773bcd9f0afd4811c1ca1831108b43b5de4cf757e2404e0c50b18804561d8ef167b2bed2007052850c3c2290eb77833d55f48ff382142461c1138753bbd9e8af947f1c0ca1030d08943a5ddccf357c23f4e0450718604461d0eed6792bdd1f87012830c2c2210e777633c55ec8fb380141461410f8733bad9e0af547d1bfca083090874395dd4cef57a23e4dfc50318404361c8ee96772bcd1f06fd2810c1c2190e377433b55e48f737e140460c10b8713b9d9d8af147b1beca003050854385dccceb57823d4df44ff18204261c0ee56752bbd1e86f927f0c0c2110df77233a55dc8f337c13f460410786f3b8d9d0aed4791bdc9f83010834375dc4ce757623c4dec4fb18004161b8ee16732bad1e06f527d0bfc2090db77033955d48ef37a13e45fc10386d3b7d9c8ae94771bcc9f02fd0814365dbcce357423b4de44f717e04061b0edd6712b9d1d86f127b0bec2010d776e33855cc8eb37813d45f40ff86b3b6d9c0ae54751bbc9e82f907f4355db4cdf57223a4ddc4f317c03f61a8ed966f2b8d1d06ed2790bdc1f90d376c33755c48e737613c45ec0fb8693b5d9b8ae14731bac9e02f507d4345daccdb5702394dd44ef17a03e61a0ed566d2b7d1c86e92770bcc1f10cf76a33655bc8e337413b45e40f78673b4d9b0add4711b9c9d82f107b4335da4cd756e2384dcc4eb17803d6198ed166b2b6d1c06e52750bbc1e90cb76833555b48df37213a45dc0f38653b3d9a8ad946f1b8c9d02ed0794325d9ccd356c2374dc44e717603c6190ecd6692b5d1b86e12730bac1e10c776633455ac8db37013945d40ef8633b2d9a0ad546d1b7c9c82e90774315d94ccf56a2364dbc4e317403b6188ec96672b4d1b06dd2710b9c1d90c376433355a48d736e13845cc0eb8613b1d998ad146b1b6c9c02e50754305d8cccb5682354db44df17203a6180ec56652b3d1a86d926f0b8c1d10bf762332559c8d336c13745c40e785f3b0d990acd4691b5c9b82e107342f5d84cc75662344dac4db1700396178ec16632b2d1a06d526d0b7c1c90bb76033155948cf36a13645bc0e36622b2519c6d326c0b741c4ebe661ab2119a6d226b8b701c30b875eb30958e8cc36893585b60e085bbaf1982ac64659b409aa2da06fc2d9d76cc0562a328d9e4d416c837a16aeba65fab111926ce2698b601bb0b475cb2f95868c836693485ae0dc859bae197aac24639b309a22d606dc2c9d6ecbc560a318d964d016a836a162eb665dab0118a6ca2678b501b30b075ab2e957e8c436493385a60d8857bad1972abe4619b2099a2d206bc2b9d66cb855ea308d8e4cc168835a15aeb265baaf11826c62658b401ab0ac758b2d95768c0362932859e0d475832d55748bf362132459c0d38553abd968ab945f1b0c9902cd06942a5d5ccb355c22f4d844c71660346150ead6592add1786c12630b2c1a10a775632c556c8bb36013145940cf8533aad960ab545d1afc9882c90674295d54caf55a22e4d7c4c31640336148ea96572acd1706bd2610b1c1990a375432b55648b735e130458c0cb8513a9d958ab145b1aec9802c50654285d4ccab55822d4d744bf1620326140ea56552abd1686b925f0b0c19109f75232a555c8b335c12f45840c784f3a8d950aad4591adc9782c10634275d44ca755622c4d6c4bb1600316138ea16532aad1606b525d0afc18909b75032955548af35a12e457c0c384d3a7d948aa94571acc9702bd0614265d3cca355422b4d644b715e0306130e9d6512a9d1586b125b0aec18109774e328554c8ab35812d45740bf84b3a6d940aa54551abc9682b905f4255d34c9f55222a4d5c4b315c02f6128e9964f2a8d1506ad2590adc17909374c32755448a735612c456c0bb8493a5d938aa14531aac9602b505d3a59936aa04529aa895e2b405cc241d2ac9a54fa290d524ae15982e211ee9464caa791466a82568ac816f08e749b26153a8a235392b05620b6749325d5388a135312ac5600b58463a4592ca9b4501a949542af05a422dd20c9554d227cd484a915702ce114e8f64a2a6513c6a32540ab4165089747324d53089d351129c5580b18443a35924a9744e1a8494c2ab058421dd18c9154b226cd404a515502be10ce8b6482a5513469f2520aa415d085745323d52889934f128c5500ad8423a2591ca9344c1a749442a7056420dd10c8d549225cd384a115302ae104e876462a4512c69b2500a94155081743322d52089534d127c5480a98403a15914a8f44a1a6493c2a305441fdd08c89547224cd3049d151029e0fce836442a3512469724e0a8414ce82643aa3112269624d8a8014b07c740b21951689034a926853e0a483dba0190aa8a4479a5093229e051b9fd908a894471a4c93029d05141e5cfcc835442234d2449714e02860f0e7d6412a1d11869124b0a6c14107773e320550c88b348125453409f83b39ed900a854451a3c92829904f41d5cf4c7f5422224d1c49314c02760e8e7963f2a0d11068d2490a5c13907373c31f5504887346124452c09b83939dd8f8a814431a2c92029504d41c5cecc7b5402214d1448f14a02660e0e7563d29fd1086892470a4c13106f73a31e54fc883344123452409783739cd8f0a7d4411a1c91829104b41b5ce4c7753e2204d0c48b14802560d8e7163b29ed1006852450a3c12906b73831d54f487f342122451c09383539bd8e8a7943f1a0c91028d04941a5cdcc7353c21f4d044871460245cdac7253ba1f0d0248614582420cee6c638a9d90f66802428a2811f066735b1c14ea87a33f921051208e832b9a98dea7443c99f8906288046c191cd2c6e539a1e0cfa48214382320c6e68636a9c90ee67c2408a18117062733b1b14e287633d920050a08a830b9998d6a7043a99e88fe284044c181ccac6a537a1d0cf247e1418221cc8c6953721cccf047d141021e0bce6363429b50e467723e0a0410d05d731319d4d887133b11ec50008582e39858cca6b43819d48f427f042416dcc0c6553521bcce847913f020e0b4e5f63229a50dc67323c09f410505972f318d4d086d33911dc4f808182c39758c4a6743619c48ec27b040415dcb8c6153321acce047513d01fe0ace5b63029950d466f23a09e40fd05572d317d4c886933711cc4f007d82a39658bca6343419b48e427703e414dcb0c5d531219ccd847113b01ee0a4e5762e29850cc66b23809d40f505172b316d4c086533511bc4e807982839558b4a5f43219a48dc27303c413dca8c5952f218ccd046d13901de09ce5362c29750c466723609c40ed04d729315d4b886133311ac4e007582639458aca5b43019948d426f03a412dca0c5552d217ccc846913701ce094e4f62a29650bc66323409b40e5049727314d4b085d331119c4d807182439358a4a5742e19848cc26b038411dc98c5152b216ccc046513501be08ce4b62829550b465f23209a40dd045725313d4a885932f118c4d006d822392589ca5342c19748c4267036392189aa5242b99708c2266035c109c8ec4c528a158cb646013281aa082e46625a9410aa65a22f89900d3040722b12949e85432c91784c606881fb911892a4e42999608ba262033c0f9c86c48526a148cae45c130819a07ae42623a9310a265622d89800cb03c720b11949685032a91684be06481db90188aa4a42799508b225e031c0e9c7ec44524a138ca645812e818a072e3e621a92109a65222b89700c303871eb10948e84c32891584b606081bb8f1882a4642599408aa25a02fc0d9c76c40522a128c9e45412c817a06ae3a61fa91109264e22989600bb03471cb0f948684832691484ae05c819b8e187aa4242399308a225602dc0c9c6ec3c520a118c9645012a816a062e3661da90108a64a22789500b303071ab0e947e84432491384a6058817b8d1872a3e421992089a25202bc0b9c66c3851ea108c8e44c128815a05ae3261ba8f108264622589400ab02c718b0d9476840322912849e054815b8c186aa3a41f991089224e029c0a9c5ec3451ca0f8c86448126814a052e2e619a8e107a64222389300a3028716b0c946e83c3209118496050813b8b1862a3641d990088a24a027c099c56c3051aa0e8c7e444124813a04ae2a617a8d107263e221892009b024714b0b946683831e910848e04c811b8a185aa3241b98f0882246025c089c4ec2c518a0d8c76440122812a042e26615a8c106a63a21f8910093020712b0a945e83431c90f848604880fb891852a2e41998e087a242023c079c46c28516a0c8c6e43c120811a03ae22613a8b106263621d890008b01c710b09945683031a90e847e04480db88184aa2a41798d087223e021c069c3ec24514a0b8c6643811e810a032e1e611a8a105a63221b88f008301870eb08944e82c31890d847604080bb871842a2641598c086a23a01fc059c36c20512a0a8c5e43411c80fa02ae1a60fa89105262e21988e007b01470cb07944682831690c846e03c809b86183aa2241398b086223601dc049c2ec1c510a098c5643011a80ea022e1660da88104a62a21788d007301070ab06943e82431490b8466038807b851832a1e41198a085a23201bc039c26c1850ea088c4e42c11880da01ae1260ba87104262621588c006b00c708b05943682031290a845e034805b84182aa1a40f989085222e019c029c1ec1450ca078c4642811680ca012e0e609a86103a62221388b0063008706b04942e81c3109098456030803b831822a1640d988084a22a017c019c16c1050aa068c3e42411480ba00ae0a607a85103261e21188a005b004704b03942681830e908844e02c801b82181aa1240b9870842226015c009c0ec0c508a058c3642011280aa002e06605a84102a61a20f8890053000702b02941e81430c90784460287ffb811812a0e409986083a222013bff9c06c08506a048c2e41c1108099ffae02603a83102261620d888004affc700b01941681030a906843e0247fdb80180aa0a407985083221e011bfe9bfec04504a038c2641810e8089ff2dfe601a82101a61220b8870042ff86feb00940e80c30890584360207fbb7f1802a06405984082a21a00fbfd9bf6c00502a028c1e41410c8079feadfa5ffa81101260e209886003aff46fcaff9406808306904842e01c7f9b7e17faa02403983082221600dbfc9beebfc500a018c1641010a8069fe2df65fda80100a60a2078850032ff06faafe93fe80430490384260187f7b7d17f29fe401982081a21200bbfb9be6bf84fea008c0e40c1088059fdadf25fba7f1002606205884002afec6f8afd93f6800302902841e0147f5b7c17ea9fa3ff981081220e009bfa9bdebf44fc9ff8c064081068049fd2dee5f9a7e0ffa6022038830022fe86f6afc93ee7fc30090184160107f3b7b17e29f63fd980080a20a007bf99bd6bf04fa9fe8bfe4041048039fcadea5f7a7d0ff25fe201882001afe46f4afb93e67f82fe900840e00c7f1b7a17da9f23fb97f0802206005bf89bcebec4f89fd8bf64001028029fc2de65f5a7c0fea5fa1ff8810012fe06f2afa93de7f42fc8ff84060087efb7917d29ee3f997e07fa202003bf79bc6be84f69fc8bee3fc1008019fbade25f3a7b0fe25f61fd880000afdc6f0af993d67f02fa8fe83fe0047edb7817ca9ea3f797d07f21fe001bf69bbebe44f49fb8be63f80fe8009fb2dde5f1a7a0fda5f21fb87f0002fd86eeaf893ce7ec2f88fd83f6000
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x9e6cf327973ca9e4cf2278f3c69e2cf127873c29e0cf0277f3be9decef27773ba9dccee276f3b69daced27673b29d8cec275f3ae9d6ceb27573aa9d4cea274f3a69d2ce927473a29d0ce8273f39e9cece7273739a9ccce6272f3969cace527273929c8ce4271f38e9c6ce3271738a9c4ce2270f3869c2ce127073829c0ce026ff37e9becdf26f737a9bccde26ef3769bacdd26e73729b8cdc26df36e9b6cdb26d736a9b4cda26cf3669b2cd926c73629b0cd826bf35e9aecd726b735a9accd626af3569aacd526a73529a8cd4269f34e9a6cd3269734a9a4cd2268f3469a2cd126873429a0cd0267f33e99eccf267733a99ccce266f33699accd2667332998ccc265f32e996ccb265732a994cca264f326992cc92647322990cc8263f31e98ecc7263731a98ccc6262f31698acc52627312988cc4261f30e986cc3261730a984cc2260f306982cc12607302980cc025ff2fe97ecbf25f72fa97ccbe25ef2f697acbd25e72f2978cbc25df2ee976cbb25d72ea974cba25cf2e6972cb925c72e2970cb825bf2de96ecb725b72da96ccb625af2d696acb525a72d2968cb4259f2ce966cb325972ca964cb2258f2c6962cb125872c2960cb0257f2be95ecaf25772ba95ccae256f2b695acad25672b2958cac255f2ae956cab25572aa954caa254f2a6952ca925472a2950ca8253f29e94eca7253729a94cca6252f29694aca52527292948ca4251f28e946ca3251728a944ca2250f286942ca12507282940ca024ff27e93ec9f24f727a93cc9e24ef27693ac9d24e7272938c9c24df26e936c9b24d726a934c9a24cf266932c9924c7262930c9824bf25e92ec9724b725a92cc9624af25692ac9524a7252928c94249f24e926c93249724a924c92248f246922c912487242920c90247f23e91ec8f247723a91cc8e246f23691ac8d2467232918c8c245f22e916c8b245722a914c8a244f226912c892447222910c88243f21e90ec87243721a90cc86242f21690ac852427212908c84241f20e906c83241720a904c82240f206902c812407202900c8023ff1fe8fec7f23f71fa8fcc7e23ef1f68fac7d23e71f28f8c7c23df1ee8f6c7b23d71ea8f4c7a23cf1e68f2c7923c71e28f0c7823bf1de8eec7723b71da8ecc7623af1d68eac7523a71c48dcc66e32d1868a2c4e626f112886c2ea1730ab848c2360fb07a834417e086ebf
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x279b3cc9e5cf2a7933c89e3cf1a78b3c49e1cf0a7833c09dfcefa77b3bc9ddceea7733b89dbceda76b3b49d9ceca7633b09d7ceba75b3ac9d5ceaa7533a89d3ce9a74b3a49d1ce8a7433a09cfce7a73b39c9cdce6a7333989cbce5a72b3949c9ce4a7233909c7ce3a71b38c9c5ce2a7133889c3ce1a70b3849c1ce0a7033809bfcdfa6fb37c9bdcdea6f33789bbcdda6eb3749b9cdca6e33709b7cdba6db36c9b5cdaa6d33689b3cd9a6cb3649b1cd8a6c33609afcd7a6bb35c9adcd6a6b33589abcd5a6ab3549a9cd4a6a33509a7cd3a69b34c9a5cd2a6933489a3cd1a68b3449a1cd0a68334099fccfa67b33c99dccea67333899bccda66b334999ccca663330997ccba65b32c995ccaa653328993cc9a64b324991cc8a64332098fcc7a63b31c98dcc6a63331898bcc5a62b314989cc4a623310987cc3a61b30c985cc2a613308983cc1a60b304981cc0a60330097fcbfa5fb2fc97dcbea5f32f897bcbda5eb2f4979cbca5e32f0977cbba5db2ec975cbaa5d32e8973cb9a5cb2e4971cb8a5c32e096fcb7a5bb2dc96dcb6a5b32d896bcb5a5ab2d4969cb4a5a32d0967cb3a59b2cc965cb2a5932c8963cb1a58b2c4961cb0a5832c095fcafa57b2bc95dcaea5732b895bcada56b2b4959caca5632b0957caba55b2ac955caaa5532a8953ca9a54b2a4951ca8a5432a094fca7a53b29c94dca6a53329894bca5a52b294949ca4a523290947ca3a51b28c945ca2a513288943ca1a50b284941ca0a50328093fc9fa4fb27c93dc9ea4f327893bc9da4eb274939c9ca4e3270937c9ba4db26c935c9aa4d3268933c99a4cb264931c98a4c326092fc97a4bb25c92dc96a4b325892bc95a4ab254929c94a4a3250927c93a49b24c925c92a493248923c91a48b244921c90a48324091fc8fa47b23c91dc8ea47323891bc8da46b234919c8ca463230917c8ba45b22c915c8aa453228913c89a44b224911c88a44322090fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f08f7c7ba3db1ec8f5c7aa3d31e88f3c79a3cb1e48f1c78a3c31e08efc77a3bb1dc8edc76a3b31d88ebc75a3ab1d48e9c6f63691ab8d146663211878bf45d62d91638ad45462911d289bc4ba24b11c889c42a2030f8877c39a3a30d5866430e1750b1854427e12d08d84241ee0e5069830415e09d04581e40ce05502180c403e00cffd7fa3fadfc4fd98e83f21f7efb67d6c73df38f937c53e05ef0f6f7b33d75ea8f4b7a13ce5e60f2778f4739e1af0477dbbc9dd2ee076bbb39d8aebc759baa9d42e98747ba19cfae74735b989cb2e50723b8f9c6ae2c711b869c22e086ffb7d9bdade46edb749b92dc06dbb6b9b4ad9c6c9b629b02d786b7b599abad546a5b509a72d30693b479a2ad0c681b3e99e2ce866fb35a39acc565e32cd954ca164c323d90cc7d63a31ae398c5a8e5b125880c376173095838c1360530057f0bef5f32f757a8bcb5e12ee5760ba75cf2e55718b835bd2dc56d0b5f5ab2d35688b3b5992ca5640b1758747295faaf4575ab8a392ad15642afd56caad5522a6d524a8954029dd4dca6552e294d494a4151c28bd44ca1d50a282d4049f94f8279d3bc9d54e6270d3749b14d4267d32c98d4c225ed2e49694b0255d29c94549e24cd25492148c243d20c8fd47a23ad1c48d9468231d17c8b5456228d13489144421fd0ec86d432216d0a484942020dd05c82540e204d0148013fc472238e7e03eb9f38f8a7bc3d99ea8f427983c79e18efa7748e31d8ceb47513a41cfce6c72d3921c6ce247093801bdcddc6e536e1b4cd946c135c1abcd4c69d34a1a2e38a67a33899a23886573271914c786333151884c3060f30317f4be85eb2f117663865c82dfc708b5c5a52ce164cb145812bc15bcacc55d2aa152ca84539298149ca3d1c128694109f64f227493809ae4ce8e012f49684ab251126492048723f11d48d846322d114489043f21b10b484841b20910248003f71f70f947b83d38df8f087723b01d38e7872a38c1c18de86e23681af8d5869a34419d8cc865232018b8c3860a2fc1798ba85c22d81678b1857a2b41558a8853229014389f84ea26c13189684a224811f88d845a22410d88484122000fb87b83ca1dc0e987283821b80d7869833a1940c586082f21700b385782aa14c0a184e826212808f845821a10407d83c81d20e006b833818a0bc05982a814209804782180fa07403581880b205002380f806a02c01180680220088de46ce3551a18cc463e30d17d8ba45ae2c51598a8451e27f136896c492237112884c4021ef0ee872c3761a90cb86142e61610a784f425611908383d41c60d105f82b413608903b81940a60410178074015ff8ff37f53f85fb0fd07e3bef9f6afac7d23e6df24f897c03dddedcf657ae3d4de94f4179c3cbde4cf1d78abc31e06efa778bba1dbeed6766bb11d76eb2754ba81d2ee8e742b9f1ce6e6a730b961c9ee4671eb8d1c56e2270cb841c0edfe6fab7b1bc6dda6e8b721b7edb66d6b691b36d926c4b601aeed6e6b2b571aa6d4a6a0b4e1a5ed2668eb451a16d0267cb3c19cecde66ab335988cbb65932a5940c9764732158f8c7363531898b2c5162430fd86cc2d612306d824c096002fdd7dcbe55ee2f4d794bc15dc2ebd74cb9d5ca2e2d704b795b82d9d6bcb555a62d0d674b315942c7d62cb0d582abf15e6aea570ab655a0ac755f2ad5558aa354d2a45510a7f53b29b54c8a5b5292925480a375172895438a1350528053f09ef4f327753a89cb4e126e53609a74cf26553189834bd25c52d095f4ab253528893b49924a524091748724151f88f347523851b08cf46322f51688ab451226512088743f21d50d886342d214509083f41b20b504881b40920250007f78df1fa0fbe7d63e69f10f767b23d49e80f2e78e3c29df0ee676b3b11d64ea074739f1cd4e5872338d1c44e106ff37b1bb4dc86db3691b24d806b73571a94d386933451a08cf2670333997ccac64d32218ecc64629310185cc1c6052fe17ccbd45e12ec1740b8e5be2db16b4b4859b2c91624b005772b71594ab85532a51504a7052f2931474a2a50c28193e89e24e826f935899a4c525e12cc9544a124c123c90c47d23a11ac8c4459228111c87c435216108c8344112040ffc7ec3ed1f20f6c7a43ca1e08ee075e3a61ce8e507163821bc8dc06ce35e1aa8d3068633a1988ca063e3161868c105f62f21748b805ae2ce1628af05662aa1508a6051e28613e89d04d626212c894048e23e11a88b044621a10888203fe1f60f687903b61d20e4870036e1ae0d2867032618a0c085e02de1660ae855029614209c84c024e11e08a84302060fa07883a01be0d606683101760b2054828012e08e04281f00e606a030816009e04601e80d005602200c804000f1bb8d946a63411978c746162f91738b545862b114f8a344fa26b12c891c46a22310887fc3da1db0e486e434e1950c185c42be14d09d84a422e105079838419e0bd055826410e075031814407e02d00d8023fedfe4fe97f03f5df9efc67debed1f56fa37cd3e45f10f7f7bb3db5ec8f5b7a93d25e80f377973c95e38f14785bc09df2ef0773bb79daaecc761bae9d62ea874fba59d1ae8473db9c9cd2e6072bb939c8ae3c719b8a9c42e18707b819bfadf46f5b789bb2dd06e3b6f9b6adac6d1b669b22d886bfb5d9adad646adb549a92d4069bb4b9a4ad1c689b429a02cf8677b3999bacd4666330d974cb1654327d92cc8d64231ed8e4c69630b1618a0c4761f30d5858c2360d3045810bff5fb2fb57c8bdb5e92f25780bb75d72e95738b935c52e056f0b6f5b32d756a8b4b5a12ce5660b2758f2c55618b0457dabc95d2ae056c2b3d58cabd55a2aad544a995482a1d4fca75536298d4b4a5152428fd46ca2d512286d424a0950027dd3dc9e54ee274d3949c14dc26bd34c99d4ca262d3049794b8259d2bc9554a6250d274931494247d22c90d48223ed1e48e9470235d19c8c545e22cd1548a144c223d10c87d43a21ad0c4859428211d07c835416208d0348114041ffcfec7ef3f39f78faa7cc3e19ee8f627a83cf9e58f1a7843bd9dc8ed47613ac1d3ce8c73d39a1cace447193881c1cdfc6f53761b8cdb46d13641afcd6c6ad3521a6cd2468934099e0cde66632f1954c9864331d18c4c5061f30b1834c085fb2f917a4bc05d72e79718b7a5b52d6168cb345912c415fcaec56d2b2156caa45492a014dca5c52528e1450a1650227c93c09ce4de26a93309884bb25912a494049724712148f847323511848b044f22310f486842b21110648204071ff0fd47d83e31ed0f447923c01db8eb874a39c1c98e287023781b78d986ba3541a58d086723301938c7862a30c1818be85e22e816f8b5859a2c415d8ac85522a014b8a3850a27c13989a84c2258127891847a234115888843221010387f83ea1ec0f187683a21c80df86d835a1a40cd86483121800bb85b82ca15c0a98528282138097849823a11408584081f20f007383781aa0cc06182e81620a804f825811a08403d81c80d206002b813808a03c01980a8042018007801a3751b18d4467e32d18d8c245ee2e51698b0455e29d14589ec4d225712288cc44220f0fe87ac3b21c70db86943261810b7857429613909384542060f106f83341760a904b82140e606102780f40560190037fd3fc5fd0fdf7eb3f39f8afbc7d9bea9f44f997c83e1defcf757b63d8deb4f517a43cfde6cf2d7923c6de26f0a780bbe1ddeee676ebb51d96ec275cbac1d4ee9e74aba31d06e7a738b9a1cbee56726b911c76e32714b881c2ee0e702b7f1be6dea6f0b761b9edc66deb6d1b56da26ccb641b0ed7e6bab5b1ac6d5a6a8b521a7ed36696b491a36d12684b4019eecee672b3719a6ccb66132e5960ca764f3255918c8363d31c58d0c6062bb13d88cc3d61a30ad844c19608301d7fcbf55f62f8d7b4bd15e42efd76cbad5d22e6d724b895c02ddd6dcb655ae2d4d694b4159c2cbd64cb1d58a2c2d606afa578aba15bead75672b15578ab35552a85530a8f54329f54e8a6b53129654a0a4751f28d5458a2350d28454109ff4fb27b53c89db4e927253809b74d726953389934c526052f096f4b325752a894b4a124e526092748f245521890347d23c51d08df46b23351888bb45922a514089744722150f887343521850b084f42320f506882b41120650208073ff1fd4fdc7e63ee9f50f967c23dc9ec0f4e79e3ca9e30f0677a3b89da4ec07573a71d14e787333951c84e3070f3831bf4de86eb3711b64da06c735f1ad4d586a334d1a44d1068033b99b8cca65d32a192cc84639318189cc3c615306180cbf45f12f4177cbac5ce2e296f0b685ab2d11664b205872bf15d4ad85632ad1544a9053f29b14b4a4851b2899428a024f827793989ba4d4265930c9744b1254127c92c48d24211ec8e4469230115c89c44521e10cc85442120c103c80c3fd1fa0fac7c43d91e80f2077e3b61d68e907363921c48e006ee36e1b28d706a634a1a08ce065e32618e8c5061630217c8bc05ce2de16a8b305862ba1588aa053e2961468a104f627213489804ae24e12288f046622a110886041e2060fe87d03d61e20ec874038e1be0da86b034619a0c886202fe1760b685902b61520a4850026e12e092847022610a08083e01de0e606e83501960c205c82c014e09e04a823010607a03881a00be0560268110076032014808002e00e002c6e63611a78cf46563191838bd45c62d115f8ab453628913c899c4aa243118887c41a1fb0f4875c38a1b50d186442fe16d0ad852426e12508984041de0dd06582e414e09504181c40be04d01d80a402e004ff97f83f9dfbcfd57e6bf11f76fb27d4be85f30f8f7c33df5ee8f6b7b13d65ea0f4779f3cd5e58f2378d3c49e12f0077bbbb9dcaedc769bb29d82eb8757ba99d3ae94745ba09cf2e70733b979caae4c721b8e9c62e2870fb859c1ae046fdb7c9bd2de06ebb739b8adbc6d9b6a9b42d986c7b619afad746b5b589ab2d506a3b4f9a6ad2c691b469a22d0867fb3d99dace466db349994cc165c32bd94cc9d64a322d904c79638319d8bec566273115878c336153085830c0f6032ff57e8beb5f12f657a0bc75df2ed5758ba35cd2e45710b7f5bb2db56c8b5b5a92d25680b375972c95638b135852c095f2af0573ab795acacd5622aed564aa95502a5d51ca8553e29cd4d4a6152c293d48ca3d51a28ad444a19508281d3fc9f54f6278d3b49d14e426fd36c9ad4d2266d3249894c025dd2dc9654ae254d29494149c24bd24c91d48a242d2048f9478239d1bc8d5466230d1748b1454227d12c88d44221ed0e4869430215d09c84541e20cd05482140c203d00c7fd3fa1fb4fca7dc3e99f28f827b83d79e98f3a7943c59e08ef27703b41d7ceac74d3a21cece647293901c5ce1c70537e1bccdd46e136c1b3cd8c6bd35a1aacd446993481a1ccfe6763369990cb86533251904c7062f3131874c2860b30117e4be05e72ef1754b9a5c42dd96ccb545a12cc163cb0c57d2ba15acac45592a8151ca7c535296148ca3451228494009ee4ee27293709a64ca26112e49604a724f125491848323d11c48d045f22b113488843b21910a484041720710147f83f31f50f847b03cf1e38ef876a3ac1d18e687223881bf8dd86da3641ad8d4869234019b8cb864a31c1898c286022f81778b985ba2d41658b085722b01538a7852a28c14189e84e226812f895849a24411d88c845222010b883840a1fc0f987a83c21d80e7871837a1b40d586883321900c385f82ea16c0b185682a214809f84d825a12408d844821210007b83b81ca0dc06983281820b8057829813a09404582080f207003381780aa04c02180e806202800f805801a0048dc46be34d19d8ca462e3051798b8459e2bd1558a6450e277132894c48222f10e882c3f21e70ea870c3661a10c785f42d61590a384d424611107f83b41b60c905b829412608103781740960390138054005ff0fef7f33f75fa8fcc7e1bee9f62fa87d03e5df1cf857be3dcded4f617ac3d3de8cf3d79a3cade44f19788bc21dfeef6776bb91db6ed2764bb01d6eeae752ba71d26e8a740b9e1cdee6672eb951c96e4271cb8c1c4ee1e70ab831c06dfa6f8b7a1bbedd66e6b711b76db26d4b681b2ed8e6c2b5f1ae6d6a6b0b561a9ed4669eb4d1a56d2268cb441a0ecfe67ab3b19c6cda668b325980cb76573295938c9364532058f0c6f63331798aac4d62230ed864c29610305d81cc055fe2fcd7d4be15ec2f3d78cbbd5da2ead744b995c82e1d6fcb755b62d8d6b4b515a42cfd66cb2d5922c6d624b09580abe15deae656eab55598ac355d2ac5550a9f54b2a35508a7b53929a54c0a575272915478a335152885430a0f50327f53e89eb4f127653a09c74df26d53589a34cd264531097f4bb25b52c895b4a92525280937497249523891348524051f08ef47323751a88cb46122e51608a744f225511888343d21c50d085f42b213508883b41920a50408174072014ff87f33f61f90fb67d23e49f00f6e7ae3d29e70f2678a3c09de0ede7673af1d54e9874339d1cc4e5071f38b1c34e086fb3791ba4dc06d73671b14d786b33551a84d3068f34319f8cea66c331996cca464932018dcc5c62530e184cc146012fc17bcbcc5dd2ea1730b865ba2d916a4b405972c71614af85732b51584ab054f2a314f4a6852b2911464a2250827f93d89da4e426d93489924c125c12bc94c49d24a122c904479238119c8bc455226110c874431214107c82c40d2020fec7e43e91f00f5c79c3c61de8ed07563a21cc8e4070e37e1ba8db06c635a1a88d2067e3361968c906363121848c005ee2ee1728b705a62ca1608ae055e2a614e8a5051628213c89c04ce25e12a893048623a11888a043e21610688103f61f20f487803ae1ce0e286f03661aa0d0866031e1860be85d02d61620ac854028e13e09a84b024611a08884201fe0f607683901b60d2064830016e0ae052827012608a04081e00de06602e815009604201c80c004e01e00a80300071b78d746963391938c546062f116f8b345762a914b8a144ea26312888fc45a21b10487dc3ca1d30e086c433e18d0bd85a42ae145099848421e0fd075836418e0b505182440fe06d02d812406e0250098003fddfdcfe57ee3f4df96fc27dcbec1f4ef9f7cb3e35f08f7b7b93da5ec0f577a73d15e78f337953c85e30f10783bbf9deaeec771bb69da2ec875fbad9d5aea474dba49d12e8073bb9b9ccae5c729b929c82e38717b899c3ae14705b809bf2df06f3b779baadcc6e1b6e9b62da86cfb659b1ad846bdb5c9ad2d606abb539a8ad3c699b4a9a42d18687b4199facf4675b3899b2cd066432fd96ccad652326d924c8964031dd8dcc6562eb151898c4361d30c5850c1f60b3035808bfb5f92fa57c0bd75e72f15778bb35d52e85730b8f5c32df56e8b6b5b12d656a0b4759f2cd5658b2358d2c45610b0057babb95caadc56a2b2d584ab95582a9d53ca955462a0d4f4a71534297d4aca4d52228ed464a29510285d41ca054fe27cd3d49e14ec273d38c9bd4da26ad3449994c8261d2fc9754b6258d2b49514a424fd26c92d492246d22490948023dd1dc8e546e234d1948c145c22bd14c89d44a222d104879438219d0bc855426210d074831414207d02c80d4021fecfe47eb3f19f68fa27c83df9ed8f5a7a43cd9e48f127803bb9db8ecc75d3aa1d2ce847393981c9ce3c7153861c0cdf46f13741b7cdac6cd3621aecd646a93501a5cd1c68533e99d0cd666232d1944c9063f31b18b4c4861b3091824c005f72f71794bb85d32e59708b725b12d4167cb2c58d2c215ecae45692b0155ca9c54529e14cca5452128c1440a0e4fe27a93b09c64da26893209804b7257129493849324512048f046f23311748a844b22110e486042720f10548184031fd0fc47d03df1eb0f3478a3bc1d98ea87423981c78e186fa3741b58d886b23501a38cf866a32c1918c6862230817f8bd85da2e416d8b485922c015b8ab854a29c1498a2850227813789984ba2541258908472230113887842a20c10187e83e21e80ef875839a1c40dd86c83521a00cb863830a17c0b985a82c21580a7851827a134095848823211008383f81ea0ec07183681a20c805f82d815a0a404d824811208003b81b80ca05c0298128082038017809803a014005800a36d1ad8d2466e3251898c045de2dd1658ae454e29514189cc4c224f11e88ac4322070fa878c3a21bf0d786743161790b3855428613108f84341f60e906b83141660a104781f40d605902380d4046010fff7fb3fb5fc8fdb7e93f29f82fb87d7be99f3cf957c63e0def4f717b43d7deacf4d7a23cede64f297903c5de1ef0677ebbd1dd6ee276cbb41d8eebe75abab1d46e9a748ba21cfee76736b991cb6e52724b901c6ee2e712b871c26e0a700b7e1bdede66eeb751b96dc26dcb6c1b4ed9e6cab631b06d7a6b8b5a1abed566a6b511a76d32694b481a2ed0e682b3f19e6cea670b36199ecc765f32d5958ca364d3245910c7f63b31b58c8c5c629b12d884c39618309d83cc15606300d7f4bf15f42f7d7acbcd5e22eed764ba95d02e5d71cb855be2dcd6d4b615ac2d3d68cb3d59a2cad644b195882c1d5feaf6576ab915b6ad35652b05570aaf5532a75528a8b54129e54e0a6752f2955498a4351d28c5450a1f50b28354089fb4f927a53c09d74e727153789b34d5268533098f4c325f52e896b4b125652a094749f24d525892348d24452108ff47b23b51c88db46923251808b7457229513889344522050f086f43321750a884b42120e506082740f20550188033fd1fc4fd47e23ec9f40f8e7be3da9eb0f4679a3c89e20efe7763b69d94eb87533a51d04e7072f3931c74e2870b3811be4de06e736f1b54d986c335d1ac4d5069f34b1a34d0867c33999a8cc2659328191cc7c635316188cc3461130417fcbec5ed2f2176cba45ca2e096e0b605a72cf1654b185832bd15c4ad055f2ab1534a8853b29914a4a4051728794189fa4f427593889b24d026392fc96c4ad252126c92448924011dc8dc46522e114c89444121c10bc84c41d20a102c8043f91f80f9c7bc3d51e60f107763b21d48e8072e38e1c28df06e636a1b08d6069e34619e8cd065632218c8c4060e2fe17a8bb05c62da1688b2057e2b61568a905362921448a004ee26e13289704a624a12088e045e22610e88504162020fc87c03ce1de0ea87303861ba0d886a033e1960c686102f61720b485802ae14e0a284f026612a090846021e10607e83d01d60e206c834018e0be05a82b014609a04882200fe07603681900b6052024810006e02e012807002600a000c6d63591a38cd464631117f8bb45b62c915b8a94526281138897c49a23b114885c40a1f30f0873c37a1ad0cd86242ee1650a9850425e11d08583e41ce0d506182c413e08d03d81a40ae045019808401dffcff57f63f8dfb4fd17e4bf01f6efae7d2be75f28f8b7c13de5ee0f677af3d55e98f4379d3cc5e50f1f78b3c39e0aefc779bba9dc2ed8767bb19d7aeb4755ba89d32e90743b9f9ceae6c731b969ca2e4871fb8d9c5ae2470db849c12e006fbb7b9bcaddc6e9b729b82db86d7b699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a62d2868fb459a1ad0467db3c99d2ce066bb33998ccbd65a32ad944c99648321d8fcc75636318d8b6c526253105870c2f6133075828c0b6012fe57e0be75ef2f55798bc35dd2ec5750b9f5cb2e35708b7b5b92da56c0b575a72d15678b335952c85630b0f5832bf95eaaec571ab695a4ac95602add55caa554e2a4d514a8153c29bd4cca5d52a292d484a39518289d43ca15506280d3f49f14f4277d3ac9cd4e226ed3649a94d0265d31c9854be25cd2d49614ac253d28c93d49a24ad244919488241d1fc8f5476238d1b48d146422fd16c8ad452226d12488944021dd0dc86542e214d09484141c20bd04c81d40a202d0047f93f81fa4fc27d83e79f18f7a7b43d59e88f327903c39df8eea76c3b21d6cea47493a01cdce5c72538e1c4ce1470137c1bbcdcc6dd36a1b2cd846b93581a9cd3c6953461a0ccf66723349980cb064f32318f4c6862b3111864c206072ff17d4bd85e32ed1744b925c02db96bcb4c59d2ca162cb045792b8159cabc5552a6150ca74531294147ca2c50e28293f09e64ea270936099e4c625f12d49584a324d124491047f23b11b48c845b2291124880437217109483841320510047f03ef1f30f747a83cb1e18ee87623a81cf8e5871a3841bd8dc86d23601ab8d3868a33c1998ca86423181878c185fa2f41758b885b22d01638af856a2ac1518a6852228813f89d84da26412d894849224011b88b844a21c10988284021f80f787983ba1d40e587083721b00d3867832a18c0c185e82e21680af855829a14409d84c825212008b843820a0fc07983a81c20d8067831817a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 7 0x2c5685c284e5cb328c74d99
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x81604805ff7f5fb7e9f97e1f67d5f47cdf27c5f07bdee7b5eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7759d474dd2745d073dcd731cb729c9721c7719c5711c2705c06fdbe6f5bc6edb96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811f4791d4711b46919461174591545113449114410f4390d4310b4290942107419054110340901400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184511043108411003f0f83d0f03b0e8390e0370d8350d0330c8310c02f0b82d0b02b0a8290a0270982509023088210801f0781d0701b06819060170581505013048110400f0380d0300b0240801c060140400c0200400
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x83e0e8360c82e0a8260881e0680e02801fe7f1f77b1d5739c36e80a
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x83e0e8360c82e0a8260881e067e5f8816047de037da027d6017d1f37c9f1801f07bdee7b5ec7adea7a5e879dff799e5791e3789e1781df779dd771db769d9761d7759d5751d3749d17f9d073dce735cc72dfd729c9721c7719c5711c3709c17f1c06fdbe6f5bc6edba6e5fb6e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811f4791d4711b46919461174591545113449114410f4390d4310b4290942107419054110340901400ff3f8fd3f0fb3e8f93e0f73d8f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184511043108411003f0f83d0f03b0e8390e0370d8350d0330c8310c02f0b82d0b02b0a8290a0270982509023088210801f0781d0701b06819060170581505013048110400f0380d0300b029fa0240801c060140400c0200400
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x75bcf9fd3562c6fa1905e3f0962a08a652fa70f5982b7cfdd02002cba5ad73b223ec93d96b6f104622ec864de4f6b1987a4d11da250545e50d238a0d1a9a4da92e7035aad87c48e777f2796a856de42a07c4a46cd361acc5ecddaa55d679bb807a34e9f93419baad81ee2f0a47218c83f958bbf1e06a6ff6c9e3943a0298cd5b47945fe52db5d85ee0ec15f118a1c6ebe3f094ca0ba844078d4adaa7443241229e50dda00fd5c90497cbee62b1347a33bc4e0c8ac99a06f34197d3b8535c6cab36e8e86fd0f0e8f3152aebd0581188485967c2c983ddbd55ab2d3397106431d5f367b4b57b13e462168f4298c812a16fe7c2d5e06dd3e7387c092f99b60ee89fba5367aebcc1586bc2213b91d9c6e1a954376090131894b4ce4844726538a3ba409f6b71f9279bdec96569f5a788a41d1392338da6a31faf74a857ac162df1e0d7a5e3d0e6aa95f7b0b8270e86b24fc572f7c37fa8bf5ae76e40e00665366d9e919fa4bedb637c843017e4728f178990c1d3680e91081a372c6b1d50ff54927d41777fbf974422672bb78bc45228aee1302e2d27689c0ce66f46dd4b72b32d1b8391c73fc1a4cbd46b8f3158422322661ecb461f6ef154adb44e1c21a19f53cb9dce55ac2f8180563b0b63a00aa5cf97075580b6cf5cc1e01cc268d93c22bf095da6bef506612f48a4fe3f631d85a5d09d6230446654d439a151e984ea8aeb017e2e0804ae67772394a7565e02806c524acf371a4c9eadca9ee164593787636e8f8b4599a9d79ea2d0943e40ca3e960bfefdf69efb6a9d38c3600
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x3030c518bf7551eb9297f28ce044f4efac73082aa8ffccccdba26e05a9685dd3d05d634ef4a1846bdfea686ed1b742f4c436edea2fb227ba70d23df16cb5f5490bd936681e7876d5b943f54472fb084f8af6d7b8327453b5e99197724cc037de6284a5055b7a1fc4c8d86bd0368294941ee1e42cdcbcc5ab4bd11617d14e58ac29be8428897959fa2445cc8b2c0abcc113627d9525a86afbe0a32a41df3c84b790650127273d422ea21cfacbcd39e6c04a8e81db3c055f6981ab3ed909d2105b7788ad657821c279e9ab057d33ce8410aeeb1f3480b58f6480e7072d3b1314558db1716568e78bc2acb90f607c94a5684aebd89f2840df8caccb9a56dcc7d04e5256b626766c8fb4307351a799324abe0bbc093225d8e03e8696951a8ad0337cfd25c68ceb5c2346406d5de29af2639b0720dd961e58f9671cc8014dce3a67006a9e8961e24a91af02aee23c817212759123ab607ba0831a59831ca7dfd78892f00ba5cdfc9510eb286ce327c6fb7e8aa806dc2e271ea4e93a9d9d754e40f54d1bc27e0dad6a5535b06efde1f11fc385fe14a116ee29edb6e1cbff8ac1c394a31de54dbc7500e37ba5062cbb4417403d30b10538cf7d55701dc078e92ac08dd3afd73a0455748a42ac2173eb4f13e04b3f2a60931e67e0a68658c327f6fb16f7d2443ba89fb28c1edbc5c5f8930feaa82cc317bef74adf0cd391087a6861bda437fce5a67ce35821453fed1dc28aea5f9906205d55fe48f1631ac7009c26d35f94b0cd9b6a83e887ed9bb44f5c4b72e0a3fba2bbc71d2be318c00
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x75fd1a0d3d66c8fb1986241376e20cb7fbfafa35ba7b8591f6330c4ce6edc3da37f698dbecafb3762b7091fbebfa323a7a7591f6330c4726edc3da37f7f5f46b6fb049bbec91fbebfa329a7acd91f6330c4726edc41a0ff7f5f46b6fb70b23ec7dfbebfa34ba7acd91f6330c4826edc4196ff7f5f46b74f70b23ec661899cddb87b46fed31b7d95f66ec56e123f7d7f46474f4eb23ec66188e4ddb87b46fefebb7d6df609376e123f7d7f46534f59b23ec66188e4ddb87b41fefebe8d6df6cf377d8fbf7d7f46974f59b23ec66188e4ddb8832dfefebe8d6e9ee1647d8cff7d7f46834f59b23ec6618904ddb8832dfefebe8d6e9ee1647d8cc31339bb70f68dfda636fb2becdd8adc247efafe8c8e9e9d647d8cc311c9bb70f68dfdfd76fadbec126edc247efafe8ca69eb3647d8cc311c9bb70f683fdfd7d1adbedc2c8fb1f7efafe8d2e9eb3647d8cc31209bb71065bfdfd7d1add3dc2c8fb1986267376e1ed1bfb4c6df657d9bb71b848fdf5fd191d3d3ac8fb1986239376e1ed1bfb4c6df657d9bcddb848fdf5fd191d3d3ac8fb1986239376e1ed1bfbfafa35b7db3cddf648fdf5fd1a5d3d66c8fb1986239376e20cb7fbfafa35b7db8591f61bfdf5fd1a5d3d66c8fb1986241376e20cb7fbfafa35ba7b8591f6330c4ce6edc3da37f698dbecafb3762b7091fbebfa323a7a7591f6330c4726edc3da37f7f5dbeb6fb049bb7091fbebfa329a7acd91f6330c4726edc3da0ff7f5f46b6fb679bbec7dfbebfa34ba7acd91f6330c4726edc4196ff7f5f46b74f70b23ec67fb
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x4d2673298cc25f2e96cb256bb5d4a3d8b792c92472290c823f1e8ef8558ab552a550a75329548a388a85409f86c31390a4d4220f0682a5528934924520fee23f118fa456fd10877abd1e6f278bc1deee769f4f87bd73a0f0e672b90e8e270b81be6f6eb70d8da6cb61aed66ab50c86368984c0ce66b3196ca64b218ec62b154a85329144a04f2713498ba2512490b65a915664358ac15eae1f0f4783b1d0e6dc37528d54633190c4609e4ed85375f4ca612e96130944823488851e8e46874381b44a20308642855068240a00fe7e07034187a05024ee763acece67238cd4006e369b0d66a349a0ce6632fc3de62f6fb0be5e2e970b65a2c960afe2f0f83bfdeeef73b7daecf6097d6eaf508e46e89139e42209007fcae4f238fc6e28e38636e08d37fbedeef05e2e168b0562a148a04fb2d8ec35e22d68803e1ed4b8dc41a0ce902e16d08502612088401ed3cce601796ca8200e0602810060200803178ac4e230f86c2e130782c0ae6ff7ebead7d57af45e3cde5f278ee772b8dc2df6eb6db14d6a515a2cf66b2f4fa562e85839dcde672eb75aacd612156e270f8552a8d437c87a6eef754adc6df6db5da6ce8742a0ebe7f3ed66af553ad469f4d369ae8f446bd067f3d9dce66f352a94e5e4f26ca64f2591c863f1d8dc6472371a8cc622f168ac522712c04421f0ebe5ee177984ddeed75ba412070280c01ff6d7edadf7697cbe1eef6b258ec561b057ebd5dae3b1d6ea74d5dcf55aa54dc6e270d3e9cdea652db749a451e8d45a2351a6d2a03419f3d9e4ee75399c4de6c00
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x4d2673298cc25f2e96cb256bbebca3d8b792c92472290c823f1e8ef8558ab552a550a75efa549c088a85409f86c31390a4d4220f0682a552893497b982fee23f118fa456ff4ab87abd1e6f278bc1deee769f4f87bd73a0f0e672b90e88b62381be6f6eb73f0da6cb61aed66aab4c86368984c0ce66b3196ca64b218ec62b154a85329144a04f2713498ba2512490b6fd115664358ac15eae1f0f4783b1d0e6dc37528d54633190c4609e4ed85375f4ca612e96130944823488851e8e46874381b44a20308642855068240a00fe7e07034187a05024ee763acece67238cd7e46e369b1086a349a0ce6632fc3de62f69e4be5e2e970b65a2c960afe262f83bfdeeef73b7daecf6097d6eaf508e46e89139e42209007fcae4f238fc6e28e38636e08d3e9bedeef05e2e168b0562a148a04fb2d8ec35e22d68803e1ed4b8dc41a0ce902e16d08502612088401ed3cce601796ca8200e0602810060200803178ac4e230f86c2e130782c0ae6ff7ebead7d57af45e3cde5f278ee772b8dc2dfebb6db14d6a515a2cf66b2f4fa562e85839dcde672eb75aacd612156fcafb8552a8d418687a6eef754adc6df6db5da6ce8742a0b0a7f3ed66af553ad469f4d36f9e8f446bd067f3d9dce66f352a94e5e4f26ca64f2591c863f1d8dc6472371a8cc622f168ac522712c04421f0ebe5ee177984ddeed75ba412070280c01febf7edadf7697cbe1eef6b258d69b9597dabd5dae3b1d6ea74d5dcf55aa54fcff570d3e9cdea652db749a451e8d45a2353e2d2a03419f3d9e7dd79399c4dce000
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0x10000000000000000000000000000019100400000000000000000000000000d2c000000000010b00000000000000000000000000000394000000008000000000d0000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000018000000000000000800000000000000014000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000080900000084000000000000000000000e00000000000000064000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000018418c00000000000000000029c000000000000000000000140000000019400000040
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x3e1eff62d566b1582bd5de1f077fbdddee76fb5d9ec75babd44f277a29be7a6530974b72b93c8e3f1b8a8f4723783bf44ef7788642a0d0481401fcfdb2d8ec0f5ad3b9d8eba9399c8e3a4371b7426b351a4d0673319733983165b2a5f2f174b85b2d164b057c5e2b1388c3e1b0b84c1e0b024bbfdfafa47235e8897821104803fb9dcae370b7db8716c1b5a86968b3d9aca2f170b4582b150a45027add6ab35811558401f0f54aa3500d0669a170b528281309044200fa1d0a820b9fcf81007030140803010066bfafcfe3eff6fafd3e7f2f8caa53ee93c9bd7eaf4fa3cfe6f2f93c71c8dc6a33188bc5a2b1489c4baf1087c3ba7d285f4213cee6f33970481c0a03007ff11fbc27df01f2f87bbdb77badcee36fb6daed366ec75ba9d3ae73eb357aa71ea34fa6d2b7b47a26de833f9ecee73379a69b4b2ed067e532792c8e431f8ec6e318ac461b0982c05faf97abc5de0172b85bdf2f6b4bcacaef76badd15aac55aa952a853a9ad6a4b4a8942a04fd92c69cb0a6abf5eaed712a9449a4aae90aad52a68c45a2a9f4e43d329684a4d228f46a2d10fa7c3dd00f2789ecf276749cce26e7037cd2673298cc25f2e96cb2566431ca0c26092c92472290c823f1e8e958aa5429948a250279389a4c88928924886c308b0a21c220f06828f87a3c1d8e872fe1bbf06afa198c862307abd1e6f278bc1deee768984a2411ba042e672b903a1c0db81be186eb702ada6cb61aed66a8381a0c6882812ce66b3196ca64b218ec6f6f8b87bed7db6c5609d4d9c2d45d2d94aa348a20d8e2
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x5228f46a2d128742a0d027ff9fc4f027f79cce26f369acd267329884be1eff77b7d9ebf57a7d1e792f9bcbe490c83c31eefc72371a8cf6bb3d8ebf5bab1208c43a30ee80439dcd84c220f0682c12070280f1387c207bf380fa7cbe378f67abd1e7b878bc36aee76bb1d6ea74ba35bac72eab52e270b81bede6eb71b6dacfe7b3b9ccde6b3398cbe5b2acec9e4b22ca64e398f8c62b1186c2c3e1b0b84c1e081d805cdf96f7cbddeaf2b2588355e0c56ab156aab7dbadb6c52da946a250d9acb644ea72c29a4cd792e964aa512692abd5aaa8ea9d49168a4482d0e864282a928240a00fe7e3e9f0f67a3ccfa7a769dce8e672389c0de6e369b0d73097cba5b2c95caa532893c98bf2491c88b65a8f9623a562a950a7188bc5a2b1489932224a879221b0c85c288642209007e3e1e8f077007fbf9fa367d8d066327b800122e16bc8562a778a04e2612890460873b983ee471870361a0c8602e160a851b2d86bb59aad469b49a2d06781d9acc6581becc8fab1be9f3f97c582c05faf97abc5dae80ab8022d96ab459f8fc4b0f02bbbdddee76d52a853a9806a4ea74fa4a04fa7b9e024df339698e572791c7e3715229047f051a8cdfefb7a88ddeeb728441edf6c01da6cf65b1d86bf5c783beacea74d469f4da5d268f45a1d01a8d26833998ca6431988c260ca178ba5cc863cb38d2be2f1589c4148a250279389b8125dfc937d239188a44bc5deed75ba5cee571b80e872381bdac6b69b459c623017d8ec42cb057c535dae56eb559ac0884220aa0783b51a853e9d4da652e9400
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0x381fff287e3601d11203600ffee50fd5e00f47240ec02006c01ffdca1fabc01e88480d803ffb943fd7943d1c903b11801b007ff7287eaf007a3920760034a21
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x4000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000040000000000000040000000000100000000142000000000004000050000080000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000000000004000400040080000000100000000142000004000000000010000000000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000000400000000028144000000000004000050000080000a15408000000000100000000000000100540824002000004000000000000100000000142000004000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000000100050000002000040000000000000040000000000000010000140000200000004000050000080000a154080000054a8040000000000004000005000080000004000000000000000004000140000084000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000100000050002000000040000000000000040000000000000010000140000200000004000050000080000000000100000500002000000000004000005000080000004000000000010000000000040000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000000000004000400040080000000100000000142000004000000000010000000000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000000400000000028144000000156880000052a94400000a15408000000000100000000000000100500020006000400040080000000100000000142000004000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000000100050000002000040000000000100000000002000400010000140000200000004000050000080000a15408000000000100000000000000100540824002000004000000000000000004000140000084000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000000100050000002000040000000000000040000000000000010000140000200000004000050000080000000000100000500002000000000004000005000080000004000000000010000000000040000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000040000000000000040000000000000010000140000200000004000050000080000000000100000500002000000000004000005000080000004000000000010000000000040000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000000000004000400040080000000100000000142000004000000000010000000000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000000400000000028144000000156880000052a94400000a15408000000000100000000000000100500020006000400040080000000100000000142000004000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000000100050000002000040000000000100000000002000400010000140000200000004000050000080000a154080000054a8040000000000004000005000080000004000000000000000004000140000084000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000100000050002000000040000000000000040000000000000010000140000200000004000050000080000000000100000500002000000000004000005000080000004000000000010000000000040000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000000000004000400040080000000100000000142000004000000000010000000000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000000400000000001000000000004000000052a94400000a15408000000000100000000000000100500020006000400040080000000100000000142000004000000000010000000000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000002000400010000140000200000004000050000080000a15408000000000100000000000000100540824002000004000000000000000004000140000084000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000000100050000002000040000000000000040000000000000010000140000200000004000050000080000a154080000054a8040000000000004000005000080000004000000000000000004000140000084000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000040000000000000040000000000000010000140000200000004000050000080000000000100000500002000000000004000005000080000004000000000010000000000040000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000050002000000000000004000400040080000000100000000142000004000000000010000000000000000100000500002000000000004000005000080000004000000000010000000000040000000000000100050000002000040000000000100000000000400000000028144000000156880000052a94400000a15408000000000100000000000000100500020006000400040080000000100000000142000004000000000010000000000000000000400500000008000400000000001000000000004000000000010000000000040000000000000100050000002000040000000000100000000002000400010000140000200000004000050000080000a1540800000000010000000000000010054082400200000400000000000000000400014000008400000000001000000000000000000040050000000800040000000000100000000000400000000001000000000004000000000000010005000000200004000000000000004000000000000001000014000020000000400005000008000000000010000050000200000000000400000500008000000400000000001000000000004000000000001000208000000100002a94440000040804008000200040000002a14400000000000200400040000800052a80410000000100000080000000000154a8240420000001002000080000004004000008000052a84400000a000100010002800400010000002000040400000008054a82400002
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 14 0x103539d4c7535d4d7530d4d7533d4bf5380103539d4c3536d4db52fd4d7533d4bf538010353ad4bb536d4db530d4d7535d4b753800a7533d4bc000d4df534d4df536d4cc00700a7534d4bf53ad4df533d4df537d4cc00700a7534d4bf53ad4df532d4e3537d4d000600a7534d4c3539d4df532d4e3536d4d4006010353ad4bf536d4d752fd4d7535d4bf537010353ad4bf535d4db52fd4db534d4bf5370000002d4e0000000400000000000000000005c007d4e7537d4eb537d4eb539d4d753100000000000000000000000075390004000000000000000000000000d4e8001000753a000353a0004000000753a000000000000000000000d4e80010000001d4e8000000000000000000000000000353a000b53a000000000000000000001d4e8000d4e800100000000000001d4e8000d4e80010000000000000000000000000000000000000075390004000000000000075390004000000000000000000000001d4e40010000000000000000000000000001d4e800000000000000000d4e8001
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 14 0x1f806cc16e04a40e4027c05a005750b000000000000000000000000000000000000003211cb47391d147511025815608582d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303d06d886a3c795d2721e33ba7bf0a300011719c8879875272fa4dc69232669f4b00005fa31c92ea6589fdb994eccbcd0c480000221ba72f17b0fc0ba04d41b008ac6a610001e1911b9ffe19521e420ea3cb28865b100029e95dfc5169fa157e0c565e74df81140001d778f8ea4fc2ec1ec2160ec454c1b9d
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x35b1ad4d686b33591ac4d606af3571ab4d586ab25792b8d506a725592a89524a8253929894a4a42519a74d3869b34d1a64d3069724d926893229d14e0a6c53429914c0a5c52c29514a0a4c5242911480a3c51c28d146024011e2891440a1c50c28523f91f850428114009fc4fc27d13e09ec4f427913c09dc4ec27523791b88da46c23591a88d246823391988ca46423191884cc265132098c4c4261130097c4bc25d12e096c4b425912c095c4ac25512a094c4a4251128093c49c24d126092c494249124091c48c245122090c48424112008fc47c23d11e08ec47423911c08dc46c23511a10b885a42c21590a8852428213909884a4242119874c3881640aa051026812408a04101e80e406a03101680a404a02100e806402a011006802400a000ffe7fe3fe9ff0ff67fa3fc9fe0fee7f63fa9fd0fe67f24f627ad3d49e94f42f89bb8ddb6ed3765bb0dd76eb3755ba8dd36e93745ba0dcf5e9af497a2bd05e7af3979abcc5e5af297929cd4e6272d3949c94e4271d38c9c54e2270d3849c14e026fd37c9bd4de26ed3749b94dc26dd36c9b54da26cd3649b14d81ed0f667b23d89ec0b685b32d916c4b605af2d716b4b585ab2d516a4b505a72d316947523a81d38e9874a3a43cca64d3249914c8263d31c98d4c6262d3149894c4261d30cb805bfadf96fab7c5bdade96f2b785bbadd96eab745b9adc96e2b705b7adb96dab6c5b5ada96d2b685b3b585ac0d5f6af3d61eaef567aabd51ea6f527a8bd41e9ef4e7a6bd31e96d4f6a73d21e8ef468a044fe27d13d89e44ee274f3e79eb505a80d3f69f34f5a78d3b69d34e5e66f32798bcc1e5ef2e796bcb1e57125892448e245121890447e23d11d88e446e23511988c445e22d11588a444de2ef1678abc51e26d1768b3455a28f0e786bc31e16f0a784bc21e0ef06782bc11e06f02780bc01dfeefe77ebbf1df6efa77cbbe1deeef677abbd1de6ef2778bbc1ddeeee776bbb1dd6eea774bba1dceee6772bb91dc6ee2770bb81dbeede76ebb71db6eda76cbb61daeed676abb51da6ed2768bb41d9eece766bb31d96eca764bb21d8eec6762bb11d86ec2760bb015928cd466232d1948c9464231d18c8c5462230d1848c14601b10d866c23609b00d7e6be35e9af0d766ba35c9ae0d6e1ed0f1071037e1af0b705882c013b09b0b781c40d405d02d814c0a304882200d80e3
def alpha (i : Fin 10) : ℕ := alphaCode i.val
def beta (j : Fin 507) : ℕ := betaCode j.val
def colour (e : Fin 10 × Fin 507) : Fin 4542 := Fin.ofNat 4542 (alpha e.1+beta e.2)
def pivotCell (g : Fin 4542) : Fin 10 × Fin 507 := finProdFinEquiv.symm (Fin.ofNat 5070 (pivotCode g.val))
def freeCell (d : Fin 528) : Fin 10 × Fin 507 := finProdFinEquiv.symm (Fin.ofNat 5070 (freeCode d.val))
private def opposite (d : Fin 528) : Fin 10 × Fin 507 := finProdFinEquiv.symm (Fin.ofNat 5070 (negativeCode d.val))
private def forward : Fin 4542 ⊕ Fin 528 → Fin 10 × Fin 507 := Sum.elim pivotCell freeCell
private def backward (e : Fin 10 × Fin 507) : Fin 4542 ⊕ Fin 528 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<4542 then .inl (Fin.ofNat 4542 i) else .inr (Fin.ofNat 528 (i-4542))
private abbrev pivotInversePred (i : Fin 4542) : Prop :=
  backward (forward (.inl i))=.inl i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil70 : CriticalFifthIdentity.Read pivotInversePred 70 :=
  CriticalFifthIdentity.extend pivotInversePred (CriticalFifthIdentity.start pivotInversePred) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil140 : CriticalFifthIdentity.Read pivotInversePred 140 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil70) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil210 : CriticalFifthIdentity.Read pivotInversePred 210 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil140) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil280 : CriticalFifthIdentity.Read pivotInversePred 280 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil210) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil350 : CriticalFifthIdentity.Read pivotInversePred 350 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil280) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil420 : CriticalFifthIdentity.Read pivotInversePred 420 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil350) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil490 : CriticalFifthIdentity.Read pivotInversePred 490 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil420) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil560 : CriticalFifthIdentity.Read pivotInversePred 560 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil490) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil630 : CriticalFifthIdentity.Read pivotInversePred 630 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil560) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil700 : CriticalFifthIdentity.Read pivotInversePred 700 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil630) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil770 : CriticalFifthIdentity.Read pivotInversePred 770 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil700) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil840 : CriticalFifthIdentity.Read pivotInversePred 840 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil770) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil910 : CriticalFifthIdentity.Read pivotInversePred 910 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil840) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil980 : CriticalFifthIdentity.Read pivotInversePred 980 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil910) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1050 : CriticalFifthIdentity.Read pivotInversePred 1050 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil980) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1120 : CriticalFifthIdentity.Read pivotInversePred 1120 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1050) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1190 : CriticalFifthIdentity.Read pivotInversePred 1190 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1120) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1260 : CriticalFifthIdentity.Read pivotInversePred 1260 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1190) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1330 : CriticalFifthIdentity.Read pivotInversePred 1330 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1260) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1400 : CriticalFifthIdentity.Read pivotInversePred 1400 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1330) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1470 : CriticalFifthIdentity.Read pivotInversePred 1470 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1400) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1540 : CriticalFifthIdentity.Read pivotInversePred 1540 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1470) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1610 : CriticalFifthIdentity.Read pivotInversePred 1610 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1540) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1680 : CriticalFifthIdentity.Read pivotInversePred 1680 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1610) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1750 : CriticalFifthIdentity.Read pivotInversePred 1750 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1680) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1820 : CriticalFifthIdentity.Read pivotInversePred 1820 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1750) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1890 : CriticalFifthIdentity.Read pivotInversePred 1890 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1820) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil1960 : CriticalFifthIdentity.Read pivotInversePred 1960 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1890) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2030 : CriticalFifthIdentity.Read pivotInversePred 2030 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil1960) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2100 : CriticalFifthIdentity.Read pivotInversePred 2100 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2030) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2170 : CriticalFifthIdentity.Read pivotInversePred 2170 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2100) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2240 : CriticalFifthIdentity.Read pivotInversePred 2240 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2170) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2310 : CriticalFifthIdentity.Read pivotInversePred 2310 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2240) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2380 : CriticalFifthIdentity.Read pivotInversePred 2380 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2310) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2450 : CriticalFifthIdentity.Read pivotInversePred 2450 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2380) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2520 : CriticalFifthIdentity.Read pivotInversePred 2520 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2450) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2590 : CriticalFifthIdentity.Read pivotInversePred 2590 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2520) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2660 : CriticalFifthIdentity.Read pivotInversePred 2660 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2590) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2730 : CriticalFifthIdentity.Read pivotInversePred 2730 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2660) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2800 : CriticalFifthIdentity.Read pivotInversePred 2800 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2730) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2870 : CriticalFifthIdentity.Read pivotInversePred 2870 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2800) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil2940 : CriticalFifthIdentity.Read pivotInversePred 2940 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2870) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3010 : CriticalFifthIdentity.Read pivotInversePred 3010 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil2940) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3080 : CriticalFifthIdentity.Read pivotInversePred 3080 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3010) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3150 : CriticalFifthIdentity.Read pivotInversePred 3150 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3080) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3220 : CriticalFifthIdentity.Read pivotInversePred 3220 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3150) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3290 : CriticalFifthIdentity.Read pivotInversePred 3290 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3220) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3360 : CriticalFifthIdentity.Read pivotInversePred 3360 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3290) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3430 : CriticalFifthIdentity.Read pivotInversePred 3430 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3360) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3500 : CriticalFifthIdentity.Read pivotInversePred 3500 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3430) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3570 : CriticalFifthIdentity.Read pivotInversePred 3570 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3500) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3640 : CriticalFifthIdentity.Read pivotInversePred 3640 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3570) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3710 : CriticalFifthIdentity.Read pivotInversePred 3710 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3640) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3780 : CriticalFifthIdentity.Read pivotInversePred 3780 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3710) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3850 : CriticalFifthIdentity.Read pivotInversePred 3850 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3780) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3920 : CriticalFifthIdentity.Read pivotInversePred 3920 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3850) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil3990 : CriticalFifthIdentity.Read pivotInversePred 3990 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3920) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4060 : CriticalFifthIdentity.Read pivotInversePred 4060 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3990) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4130 : CriticalFifthIdentity.Read pivotInversePred 4130 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4060) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4200 : CriticalFifthIdentity.Read pivotInversePred 4200 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4130) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4270 : CriticalFifthIdentity.Read pivotInversePred 4270 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4200) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4340 : CriticalFifthIdentity.Read pivotInversePred 4340 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4270) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4410 : CriticalFifthIdentity.Read pivotInversePred 4410 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4340) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4480 : CriticalFifthIdentity.Read pivotInversePred 4480 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4410) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4542 : CriticalFifthIdentity.Read pivotInversePred 4542 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4480) 62 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 4542) : pivotInversePred i := pivotInverseUntil4542.holds i i.isLt
private abbrev freeInversePred (i : Fin 528) : Prop :=
  backward (forward (.inr i))=.inr i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil64 : CriticalFifthIdentity.Read freeInversePred 64 :=
  CriticalFifthIdentity.extend freeInversePred (CriticalFifthIdentity.start freeInversePred) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil128 : CriticalFifthIdentity.Read freeInversePred 128 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil64) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil192 : CriticalFifthIdentity.Read freeInversePred 192 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil128) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil256 : CriticalFifthIdentity.Read freeInversePred 256 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil192) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil320 : CriticalFifthIdentity.Read freeInversePred 320 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil256) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil384 : CriticalFifthIdentity.Read freeInversePred 384 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil320) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil448 : CriticalFifthIdentity.Read freeInversePred 448 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil384) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil512 : CriticalFifthIdentity.Read freeInversePred 512 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil448) 64 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeInverseUntil528 : CriticalFifthIdentity.Read freeInversePred 528 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil512) 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem freeInverse (i : Fin 528) : freeInversePred i := freeInverseUntil528.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 4542 ⊕ Fin 528) ≃ (Fin 10 × Fin 507) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)
private abbrev pivotColourPred (i : Fin 4542) : Prop :=
  colour (pos (.inl i))=i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil75 : CriticalFifthIdentity.Read pivotColourPred 75 :=
  CriticalFifthIdentity.extend pivotColourPred (CriticalFifthIdentity.start pivotColourPred) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil150 : CriticalFifthIdentity.Read pivotColourPred 150 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil75) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil225 : CriticalFifthIdentity.Read pivotColourPred 225 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil150) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil300 : CriticalFifthIdentity.Read pivotColourPred 300 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil225) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil375 : CriticalFifthIdentity.Read pivotColourPred 375 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil300) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil450 : CriticalFifthIdentity.Read pivotColourPred 450 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil375) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil525 : CriticalFifthIdentity.Read pivotColourPred 525 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil450) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil600 : CriticalFifthIdentity.Read pivotColourPred 600 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil525) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil675 : CriticalFifthIdentity.Read pivotColourPred 675 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil600) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil750 : CriticalFifthIdentity.Read pivotColourPred 750 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil675) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil825 : CriticalFifthIdentity.Read pivotColourPred 825 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil750) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil900 : CriticalFifthIdentity.Read pivotColourPred 900 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil825) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil975 : CriticalFifthIdentity.Read pivotColourPred 975 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil900) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1050 : CriticalFifthIdentity.Read pivotColourPred 1050 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil975) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1125 : CriticalFifthIdentity.Read pivotColourPred 1125 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1050) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1200 : CriticalFifthIdentity.Read pivotColourPred 1200 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1125) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1275 : CriticalFifthIdentity.Read pivotColourPred 1275 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1200) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1350 : CriticalFifthIdentity.Read pivotColourPred 1350 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1275) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1425 : CriticalFifthIdentity.Read pivotColourPred 1425 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1350) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1500 : CriticalFifthIdentity.Read pivotColourPred 1500 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1425) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1575 : CriticalFifthIdentity.Read pivotColourPred 1575 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1500) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1650 : CriticalFifthIdentity.Read pivotColourPred 1650 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1575) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1725 : CriticalFifthIdentity.Read pivotColourPred 1725 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1650) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1800 : CriticalFifthIdentity.Read pivotColourPred 1800 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1725) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1875 : CriticalFifthIdentity.Read pivotColourPred 1875 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1800) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil1950 : CriticalFifthIdentity.Read pivotColourPred 1950 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1875) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2025 : CriticalFifthIdentity.Read pivotColourPred 2025 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil1950) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2100 : CriticalFifthIdentity.Read pivotColourPred 2100 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2025) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2175 : CriticalFifthIdentity.Read pivotColourPred 2175 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2100) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2250 : CriticalFifthIdentity.Read pivotColourPred 2250 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2175) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2325 : CriticalFifthIdentity.Read pivotColourPred 2325 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2250) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2400 : CriticalFifthIdentity.Read pivotColourPred 2400 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2325) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2475 : CriticalFifthIdentity.Read pivotColourPred 2475 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2400) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2550 : CriticalFifthIdentity.Read pivotColourPred 2550 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2475) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2625 : CriticalFifthIdentity.Read pivotColourPred 2625 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2550) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2700 : CriticalFifthIdentity.Read pivotColourPred 2700 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2625) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2775 : CriticalFifthIdentity.Read pivotColourPred 2775 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2700) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2850 : CriticalFifthIdentity.Read pivotColourPred 2850 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2775) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil2925 : CriticalFifthIdentity.Read pivotColourPred 2925 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2850) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3000 : CriticalFifthIdentity.Read pivotColourPred 3000 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil2925) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3075 : CriticalFifthIdentity.Read pivotColourPred 3075 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3000) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3150 : CriticalFifthIdentity.Read pivotColourPred 3150 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3075) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3225 : CriticalFifthIdentity.Read pivotColourPred 3225 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3150) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3300 : CriticalFifthIdentity.Read pivotColourPred 3300 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3225) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3375 : CriticalFifthIdentity.Read pivotColourPred 3375 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3300) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3450 : CriticalFifthIdentity.Read pivotColourPred 3450 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3375) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3525 : CriticalFifthIdentity.Read pivotColourPred 3525 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3450) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3600 : CriticalFifthIdentity.Read pivotColourPred 3600 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3525) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3675 : CriticalFifthIdentity.Read pivotColourPred 3675 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3600) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3750 : CriticalFifthIdentity.Read pivotColourPred 3750 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3675) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3825 : CriticalFifthIdentity.Read pivotColourPred 3825 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3750) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3900 : CriticalFifthIdentity.Read pivotColourPred 3900 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3825) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil3975 : CriticalFifthIdentity.Read pivotColourPred 3975 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3900) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4050 : CriticalFifthIdentity.Read pivotColourPred 4050 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3975) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4125 : CriticalFifthIdentity.Read pivotColourPred 4125 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4050) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4200 : CriticalFifthIdentity.Read pivotColourPred 4200 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4125) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4275 : CriticalFifthIdentity.Read pivotColourPred 4275 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4200) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4350 : CriticalFifthIdentity.Read pivotColourPred 4350 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4275) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4425 : CriticalFifthIdentity.Read pivotColourPred 4425 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4350) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4500 : CriticalFifthIdentity.Read pivotColourPred 4500 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4425) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4542 : CriticalFifthIdentity.Read pivotColourPred 4542 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4500) 42 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 4542) : pivotColourPred i := pivotColourUntil4542.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 4542) : colour (pos (.inl g))=g := pivotColour g
def norm (d : Fin 528) (l : Fin 13) : ZMod 13627 := B507Numbers.data.normal d l
def probe (l : Fin 13) : Fin 528 := Fin.ofNat 528 (probeCode l.val)
def ch (c : Fin 22) : Fin 528 := Fin.ofNat 528 (chordCode c.val)
def cycles (d : Fin 528) (c : Fin 22) : ZMod 13627 :=
  let v := cycleCode (d.val*22+c.val)
  if v=2 then -1 else (v : ZMod 13627)
def arm (i : Fin 10) (c : Fin 22) : ZMod 13627 := (armCode (c.val*10+i.val) : ZMod 13627)
def recov (c : Fin 22) (i : Fin 10) : ZMod 13627 := (recCode (c.val*10+i.val) : ZMod 13627)
private def tree (t : Fin 506) : Fin 528 := Fin.ofNat 528 (treeCode t.val)
private def forestForward : Fin 506 ⊕ Fin 22 → Fin 528 := Sum.elim tree ch
private def forestBack (e : Fin 528) : Fin 506 ⊕ Fin 22 :=
  let j := forestInverse e.val
  if j<506 then .inl (Fin.ofNat 506 j) else .inr (Fin.ofNat 22 (j-506))
private abbrev treeInversePred (i : Fin 506) : Prop :=
  forestBack (forestForward (.inl i))=.inl i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil75 : CriticalFifthIdentity.Read treeInversePred 75 :=
  CriticalFifthIdentity.extend treeInversePred (CriticalFifthIdentity.start treeInversePred) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil150 : CriticalFifthIdentity.Read treeInversePred 150 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil75) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil225 : CriticalFifthIdentity.Read treeInversePred 225 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil150) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil300 : CriticalFifthIdentity.Read treeInversePred 300 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil225) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil375 : CriticalFifthIdentity.Read treeInversePred 375 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil300) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil450 : CriticalFifthIdentity.Read treeInversePred 450 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil375) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeInverseUntil506 : CriticalFifthIdentity.Read treeInversePred 506 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil450) 56 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 506) : treeInversePred i := treeInverseUntil506.holds i i.isLt
private abbrev chordInversePred (i : Fin 22) : Prop :=
  forestBack (forestForward (.inr i))=.inr i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordInverseUntil22 : CriticalFifthIdentity.Read chordInversePred 22 :=
  CriticalFifthIdentity.extend chordInversePred (CriticalFifthIdentity.start chordInversePred) 22 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordInverse (i : Fin 22) : chordInversePred i := chordInverseUntil22.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem forestLeft : Function.LeftInverse forestBack forestForward := by
  rintro (t|c)
  · exact treeInverse t
  · exact chordInverse c
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def forest : (Fin 506 ⊕ Fin 22) ≃ Fin 528 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)
private def height (v : Fin 507) : ℕ := label v.val
private def stop (v : Fin 507) : ℕ := finish v.val
private def parent (v : Fin 507) : Fin 507 := Fin.ofNat 507 (parentCode v.val)
private def prev (v : Fin 507) : Fin 507 := Fin.ofNat 507 (prevCode v.val)
private def jumps (v : Fin 507) : ℕ := jumpCode v.val
private def child (t : Fin 506) : Fin 507 := Fin.ofNat 507 (childCode t.val)
private def down (t : Fin 506) : Bool := downCode t.val==1
private def head (d : Fin 528) : Fin 507 := (freeCell d).2
private def tail (d : Fin 528) : Fin 507 := (opposite d).2
private abbrev heightInvPred (v : Fin 507) : Prop :=
  Fin.ofNat 507 (dfsCode (height v))=v
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil75 : CriticalFifthIdentity.Read heightInvPred 75 :=
  CriticalFifthIdentity.extend heightInvPred (CriticalFifthIdentity.start heightInvPred) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil150 : CriticalFifthIdentity.Read heightInvPred 150 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil75) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil225 : CriticalFifthIdentity.Read heightInvPred 225 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil150) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil300 : CriticalFifthIdentity.Read heightInvPred 300 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil225) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil375 : CriticalFifthIdentity.Read heightInvPred 375 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil300) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil450 : CriticalFifthIdentity.Read heightInvPred 450 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil375) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def heightInvUntil507 : CriticalFifthIdentity.Read heightInvPred 507 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil450) 57 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 507) : heightInvPred v := heightInvUntil507.holds v v.isLt
private abbrev childInvOkPred (t : Fin 506) : Prop :=
  Fin.ofNat 506 (childInv (child t).val)=t
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil75 : CriticalFifthIdentity.Read childInvOkPred 75 :=
  CriticalFifthIdentity.extend childInvOkPred (CriticalFifthIdentity.start childInvOkPred) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil150 : CriticalFifthIdentity.Read childInvOkPred 150 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil75) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil225 : CriticalFifthIdentity.Read childInvOkPred 225 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil150) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil300 : CriticalFifthIdentity.Read childInvOkPred 300 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil225) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil375 : CriticalFifthIdentity.Read childInvOkPred 375 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil300) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil450 : CriticalFifthIdentity.Read childInvOkPred 450 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil375) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInvOkUntil506 : CriticalFifthIdentity.Read childInvOkPred 506 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil450) 56 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 506) : childInvOkPred t := childInvOkUntil506.holds t t.isLt
private abbrev verticesPred (v : Fin 507) : Prop :=
  (0<height v → height (parent v)<height v) ∧ height v<stop v ∧ stop v ≤ stop (parent v) ∧
    (0<height v → height (prev v)+1=height v) ∧
    (0<height v → parent v=CriticalForestChart.closeJumps parent stop (height v) (jumps v) (prev v))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil32 : CriticalFifthIdentity.Read verticesPred 32 :=
  CriticalFifthIdentity.extend verticesPred (CriticalFifthIdentity.start verticesPred) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil64 : CriticalFifthIdentity.Read verticesPred 64 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil32) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil96 : CriticalFifthIdentity.Read verticesPred 96 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil64) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil128 : CriticalFifthIdentity.Read verticesPred 128 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil96) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil160 : CriticalFifthIdentity.Read verticesPred 160 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil128) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil192 : CriticalFifthIdentity.Read verticesPred 192 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil160) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil224 : CriticalFifthIdentity.Read verticesPred 224 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil192) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil256 : CriticalFifthIdentity.Read verticesPred 256 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil224) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil288 : CriticalFifthIdentity.Read verticesPred 288 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil256) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil320 : CriticalFifthIdentity.Read verticesPred 320 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil288) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil352 : CriticalFifthIdentity.Read verticesPred 352 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil320) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil384 : CriticalFifthIdentity.Read verticesPred 384 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil352) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil416 : CriticalFifthIdentity.Read verticesPred 416 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil384) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil448 : CriticalFifthIdentity.Read verticesPred 448 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil416) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil480 : CriticalFifthIdentity.Read verticesPred 480 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil448) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def verticesUntil507 : CriticalFifthIdentity.Read verticesPred 507 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil480) 27 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 507) : verticesPred v := verticesUntil507.holds v v.isLt
private abbrev edgesPred (t : Fin 506) : Prop :=
  0<height (child t) ∧ (tail (tree t),head (tree t))=
    if down t then (parent (child t),child t) else (child t,parent (child t))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil40 : CriticalFifthIdentity.Read edgesPred 40 :=
  CriticalFifthIdentity.extend edgesPred (CriticalFifthIdentity.start edgesPred) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil80 : CriticalFifthIdentity.Read edgesPred 80 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil40) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil120 : CriticalFifthIdentity.Read edgesPred 120 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil80) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil160 : CriticalFifthIdentity.Read edgesPred 160 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil120) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil200 : CriticalFifthIdentity.Read edgesPred 200 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil160) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil240 : CriticalFifthIdentity.Read edgesPred 240 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil200) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil280 : CriticalFifthIdentity.Read edgesPred 280 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil240) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil320 : CriticalFifthIdentity.Read edgesPred 320 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil280) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil360 : CriticalFifthIdentity.Read edgesPred 360 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil320) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil400 : CriticalFifthIdentity.Read edgesPred 400 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil360) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil440 : CriticalFifthIdentity.Read edgesPred 440 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil400) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil480 : CriticalFifthIdentity.Read edgesPred 480 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil440) 40 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def edgesUntil506 : CriticalFifthIdentity.Read edgesPred 506 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil480) 26 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 506) : edgesPred t := edgesUntil506.holds t t.isLt
private abbrev treeRowsPred (t : Fin 506) : Prop :=
  ∀ c : Fin 22, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 13627) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 13627) height stop child down t (tail (ch c)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil8 : CriticalFifthIdentity.Read treeRowsPred 8 :=
  CriticalFifthIdentity.extend treeRowsPred (CriticalFifthIdentity.start treeRowsPred) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil16 : CriticalFifthIdentity.Read treeRowsPred 16 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil8) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil24 : CriticalFifthIdentity.Read treeRowsPred 24 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil16) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil32 : CriticalFifthIdentity.Read treeRowsPred 32 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil24) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil40 : CriticalFifthIdentity.Read treeRowsPred 40 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil32) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil48 : CriticalFifthIdentity.Read treeRowsPred 48 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil40) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil56 : CriticalFifthIdentity.Read treeRowsPred 56 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil48) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil64 : CriticalFifthIdentity.Read treeRowsPred 64 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil56) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil72 : CriticalFifthIdentity.Read treeRowsPred 72 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil64) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil80 : CriticalFifthIdentity.Read treeRowsPred 80 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil72) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil88 : CriticalFifthIdentity.Read treeRowsPred 88 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil80) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil96 : CriticalFifthIdentity.Read treeRowsPred 96 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil88) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil104 : CriticalFifthIdentity.Read treeRowsPred 104 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil96) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil112 : CriticalFifthIdentity.Read treeRowsPred 112 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil104) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil120 : CriticalFifthIdentity.Read treeRowsPred 120 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil112) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil128 : CriticalFifthIdentity.Read treeRowsPred 128 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil120) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil136 : CriticalFifthIdentity.Read treeRowsPred 136 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil128) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil144 : CriticalFifthIdentity.Read treeRowsPred 144 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil136) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil152 : CriticalFifthIdentity.Read treeRowsPred 152 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil144) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil160 : CriticalFifthIdentity.Read treeRowsPred 160 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil152) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil168 : CriticalFifthIdentity.Read treeRowsPred 168 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil160) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil176 : CriticalFifthIdentity.Read treeRowsPred 176 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil168) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil184 : CriticalFifthIdentity.Read treeRowsPred 184 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil176) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil192 : CriticalFifthIdentity.Read treeRowsPred 192 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil184) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil200 : CriticalFifthIdentity.Read treeRowsPred 200 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil192) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil208 : CriticalFifthIdentity.Read treeRowsPred 208 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil200) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil216 : CriticalFifthIdentity.Read treeRowsPred 216 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil208) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil224 : CriticalFifthIdentity.Read treeRowsPred 224 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil216) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil232 : CriticalFifthIdentity.Read treeRowsPred 232 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil224) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil240 : CriticalFifthIdentity.Read treeRowsPred 240 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil232) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil248 : CriticalFifthIdentity.Read treeRowsPred 248 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil240) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil256 : CriticalFifthIdentity.Read treeRowsPred 256 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil248) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil264 : CriticalFifthIdentity.Read treeRowsPred 264 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil256) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil272 : CriticalFifthIdentity.Read treeRowsPred 272 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil264) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil280 : CriticalFifthIdentity.Read treeRowsPred 280 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil272) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil288 : CriticalFifthIdentity.Read treeRowsPred 288 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil280) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil296 : CriticalFifthIdentity.Read treeRowsPred 296 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil288) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil304 : CriticalFifthIdentity.Read treeRowsPred 304 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil296) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil312 : CriticalFifthIdentity.Read treeRowsPred 312 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil304) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil320 : CriticalFifthIdentity.Read treeRowsPred 320 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil312) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil328 : CriticalFifthIdentity.Read treeRowsPred 328 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil320) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil336 : CriticalFifthIdentity.Read treeRowsPred 336 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil328) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil344 : CriticalFifthIdentity.Read treeRowsPred 344 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil336) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil352 : CriticalFifthIdentity.Read treeRowsPred 352 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil344) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil360 : CriticalFifthIdentity.Read treeRowsPred 360 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil352) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil368 : CriticalFifthIdentity.Read treeRowsPred 368 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil360) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil376 : CriticalFifthIdentity.Read treeRowsPred 376 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil368) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil384 : CriticalFifthIdentity.Read treeRowsPred 384 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil376) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil392 : CriticalFifthIdentity.Read treeRowsPred 392 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil384) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil400 : CriticalFifthIdentity.Read treeRowsPred 400 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil392) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil408 : CriticalFifthIdentity.Read treeRowsPred 408 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil400) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil416 : CriticalFifthIdentity.Read treeRowsPred 416 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil408) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil424 : CriticalFifthIdentity.Read treeRowsPred 424 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil416) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil432 : CriticalFifthIdentity.Read treeRowsPred 432 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil424) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil440 : CriticalFifthIdentity.Read treeRowsPred 440 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil432) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil448 : CriticalFifthIdentity.Read treeRowsPred 448 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil440) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil456 : CriticalFifthIdentity.Read treeRowsPred 456 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil448) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil464 : CriticalFifthIdentity.Read treeRowsPred 464 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil456) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil472 : CriticalFifthIdentity.Read treeRowsPred 472 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil464) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil480 : CriticalFifthIdentity.Read treeRowsPred 480 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil472) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil488 : CriticalFifthIdentity.Read treeRowsPred 488 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil480) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil496 : CriticalFifthIdentity.Read treeRowsPred 496 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil488) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil504 : CriticalFifthIdentity.Read treeRowsPred 504 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil496) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeRowsUntil506 : CriticalFifthIdentity.Read treeRowsPred 506 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil504) 2 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 506) : treeRowsPred t := treeRowsUntil506.holds t t.isLt
private abbrev chordRowsPred (c : Fin 22) : Prop :=
  ∀ j : Fin 22, cycles (ch c) j=if c=j then 1 else 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordRowsUntil12 : CriticalFifthIdentity.Read chordRowsPred 12 :=
  CriticalFifthIdentity.extend chordRowsPred (CriticalFifthIdentity.start chordRowsPred) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordRowsUntil22 : CriticalFifthIdentity.Read chordRowsPred 22 :=
  CriticalFifthIdentity.extend chordRowsPred (chordRowsUntil12) 10 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordRows (c : Fin 22) : chordRowsPred c := chordRowsUntil22.holds c c.isLt
private abbrev oppositeOkPred (d : Fin 528) : Prop :=
  opposite d=pos (.inl (colour (pos (.inr d))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil60 : CriticalFifthIdentity.Read oppositeOkPred 60 :=
  CriticalFifthIdentity.extend oppositeOkPred (CriticalFifthIdentity.start oppositeOkPred) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil120 : CriticalFifthIdentity.Read oppositeOkPred 120 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil60) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil180 : CriticalFifthIdentity.Read oppositeOkPred 180 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil120) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil240 : CriticalFifthIdentity.Read oppositeOkPred 240 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil180) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil300 : CriticalFifthIdentity.Read oppositeOkPred 300 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil240) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil360 : CriticalFifthIdentity.Read oppositeOkPred 360 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil300) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil420 : CriticalFifthIdentity.Read oppositeOkPred 420 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil360) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil480 : CriticalFifthIdentity.Read oppositeOkPred 480 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil420) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def oppositeOkUntil528 : CriticalFifthIdentity.Read oppositeOkPred 528 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil480) 48 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 528) : oppositeOkPred d := oppositeOkUntil528.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 528 → ZMod 13627)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 13627)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 528) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 507 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 507 => Fin.ofNat 506 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 22, arm i c=CriticalFifthIdentity.fold 528 (fun k =>
    let d := Fin.ofNat 528 k
    ((if (freeCell d).1=i then 1 else 0)-(if (opposite d).1=i then 1 else 0))*cycles d c)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil1 : CriticalFifthIdentity.Read armNumeralsPred 1 :=
  CriticalFifthIdentity.extend armNumeralsPred (CriticalFifthIdentity.start armNumeralsPred) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil2 : CriticalFifthIdentity.Read armNumeralsPred 2 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil1) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil3 : CriticalFifthIdentity.Read armNumeralsPred 3 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil2) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil4 : CriticalFifthIdentity.Read armNumeralsPred 4 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil3) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil5 : CriticalFifthIdentity.Read armNumeralsPred 5 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil4) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil6 : CriticalFifthIdentity.Read armNumeralsPred 6 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil5) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil7 : CriticalFifthIdentity.Read armNumeralsPred 7 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil6) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil8 : CriticalFifthIdentity.Read armNumeralsPred 8 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil7) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil9 : CriticalFifthIdentity.Read armNumeralsPred 9 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil8) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armNumeralsUntil10 : CriticalFifthIdentity.Read armNumeralsPred 10 :=
  CriticalFifthIdentity.extend armNumeralsPred (armNumeralsUntil9) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem armNumerals (i : Fin 10) : armNumeralsPred i := armNumeralsUntil10.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readArms (i : Fin 10) (c : Fin 22) : arm i c=
    ∑ d,((if (pos (.inr d)).1=i then 1 else 0)-(if (pos (.inl (colour (pos (.inr d))))).1=i then 1 else 0))*cycles d c := by
  rw [CriticalFifthIdentity.sum_as_fold]
  simpa only [oppositeOk,show ∀ e, freeCell e=pos (.inr e) from fun _ => rfl] using armNumerals i c
private abbrev chordNumeralsPred (c : Fin 22) : Prop :=
  ∀ j : Fin 22, (if c=j then (1:ZMod 13627) else 0)=
    CriticalFifthIdentity.fold 10 (fun k => recov c (Fin.ofNat 10 k)*arm (Fin.ofNat 10 k) j)+
    CriticalFifthIdentity.fold 13 (fun k => norm (ch c) (Fin.ofNat 13 k)*cycles (probe (Fin.ofNat 13 k)) j)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil3 : CriticalFifthIdentity.Read chordNumeralsPred 3 :=
  CriticalFifthIdentity.extend chordNumeralsPred (CriticalFifthIdentity.start chordNumeralsPred) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil6 : CriticalFifthIdentity.Read chordNumeralsPred 6 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil3) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil9 : CriticalFifthIdentity.Read chordNumeralsPred 9 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil6) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil12 : CriticalFifthIdentity.Read chordNumeralsPred 12 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil9) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil15 : CriticalFifthIdentity.Read chordNumeralsPred 15 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil12) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil18 : CriticalFifthIdentity.Read chordNumeralsPred 18 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil15) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil21 : CriticalFifthIdentity.Read chordNumeralsPred 21 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil18) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordNumeralsUntil22 : CriticalFifthIdentity.Read chordNumeralsPred 22 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil21) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordNumerals (c : Fin 22) : chordNumeralsPred c := chordNumeralsUntil22.holds c c.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem chordEq (c j : Fin 22) : (if c=j then (1:ZMod 13627) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j
private abbrev normNumeralsPred (d : Fin 528) : Prop :=
  ∀ l : Fin 13, norm d l=CriticalFifthIdentity.fold 22
    (fun k => cycles d (Fin.ofNat 22 k)*norm (ch (Fin.ofNat 22 k)) l)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil12 : CriticalFifthIdentity.Read normNumeralsPred 12 :=
  CriticalFifthIdentity.extend normNumeralsPred (CriticalFifthIdentity.start normNumeralsPred) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil24 : CriticalFifthIdentity.Read normNumeralsPred 24 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil12) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil36 : CriticalFifthIdentity.Read normNumeralsPred 36 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil24) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil48 : CriticalFifthIdentity.Read normNumeralsPred 48 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil36) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil60 : CriticalFifthIdentity.Read normNumeralsPred 60 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil48) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil72 : CriticalFifthIdentity.Read normNumeralsPred 72 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil60) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil84 : CriticalFifthIdentity.Read normNumeralsPred 84 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil72) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil96 : CriticalFifthIdentity.Read normNumeralsPred 96 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil84) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil108 : CriticalFifthIdentity.Read normNumeralsPred 108 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil96) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil120 : CriticalFifthIdentity.Read normNumeralsPred 120 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil108) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil132 : CriticalFifthIdentity.Read normNumeralsPred 132 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil120) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil144 : CriticalFifthIdentity.Read normNumeralsPred 144 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil132) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil156 : CriticalFifthIdentity.Read normNumeralsPred 156 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil144) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil168 : CriticalFifthIdentity.Read normNumeralsPred 168 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil156) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil180 : CriticalFifthIdentity.Read normNumeralsPred 180 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil168) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil192 : CriticalFifthIdentity.Read normNumeralsPred 192 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil180) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil204 : CriticalFifthIdentity.Read normNumeralsPred 204 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil192) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil216 : CriticalFifthIdentity.Read normNumeralsPred 216 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil204) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil228 : CriticalFifthIdentity.Read normNumeralsPred 228 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil216) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil240 : CriticalFifthIdentity.Read normNumeralsPred 240 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil228) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil252 : CriticalFifthIdentity.Read normNumeralsPred 252 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil240) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil264 : CriticalFifthIdentity.Read normNumeralsPred 264 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil252) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil276 : CriticalFifthIdentity.Read normNumeralsPred 276 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil264) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil288 : CriticalFifthIdentity.Read normNumeralsPred 288 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil276) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil300 : CriticalFifthIdentity.Read normNumeralsPred 300 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil288) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil312 : CriticalFifthIdentity.Read normNumeralsPred 312 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil300) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil324 : CriticalFifthIdentity.Read normNumeralsPred 324 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil312) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil336 : CriticalFifthIdentity.Read normNumeralsPred 336 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil324) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil348 : CriticalFifthIdentity.Read normNumeralsPred 348 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil336) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil360 : CriticalFifthIdentity.Read normNumeralsPred 360 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil348) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil372 : CriticalFifthIdentity.Read normNumeralsPred 372 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil360) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil384 : CriticalFifthIdentity.Read normNumeralsPred 384 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil372) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil396 : CriticalFifthIdentity.Read normNumeralsPred 396 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil384) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil408 : CriticalFifthIdentity.Read normNumeralsPred 408 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil396) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil420 : CriticalFifthIdentity.Read normNumeralsPred 420 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil408) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil432 : CriticalFifthIdentity.Read normNumeralsPred 432 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil420) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil444 : CriticalFifthIdentity.Read normNumeralsPred 444 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil432) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil456 : CriticalFifthIdentity.Read normNumeralsPred 456 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil444) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil468 : CriticalFifthIdentity.Read normNumeralsPred 468 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil456) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil480 : CriticalFifthIdentity.Read normNumeralsPred 480 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil468) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil492 : CriticalFifthIdentity.Read normNumeralsPred 492 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil480) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil504 : CriticalFifthIdentity.Read normNumeralsPred 504 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil492) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil516 : CriticalFifthIdentity.Read normNumeralsPred 516 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil504) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normNumeralsUntil528 : CriticalFifthIdentity.Read normNumeralsPred 528 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil516) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 528) : normNumeralsPred d := normNumeralsUntil528.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 528) (l : Fin 13) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 507 → ZMod 13627)
    (zero : ∀ g : Fin 4542,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 507) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 13627) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e
end B507Physical
namespace B507Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 507 → ZMod 13627)
    (zero : ∀ g : Fin 4542,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 13 → ZMod 13627,∀ d : Fin 528,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 13627) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col
end B507Physical

end

section

namespace B507Physical
open CriticalOrbitVerifier
def chart : Chart 13627 10 507 4542 13 528 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity
end B507Physical
namespace Friedland507
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
local instance : Fact (Nat.Prime 13627) := ⟨by norm_num⟩
private abbrev projectedColor (d : Fin 528) : Prop :=
  B507Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=4542) B507Physical.chart.α B507Physical.chart.β (B507Physical.chart.pos (.inr d))).val
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough32 : CriticalFifthIdentity.Read projectedColor 32 :=
  CriticalFifthIdentity.extend projectedColor (CriticalFifthIdentity.start projectedColor) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough64 : CriticalFifthIdentity.Read projectedColor 64 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough32) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough96 : CriticalFifthIdentity.Read projectedColor 96 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough64) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough128 : CriticalFifthIdentity.Read projectedColor 128 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough96) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough160 : CriticalFifthIdentity.Read projectedColor 160 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough128) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough192 : CriticalFifthIdentity.Read projectedColor 192 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough160) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough224 : CriticalFifthIdentity.Read projectedColor 224 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough192) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough256 : CriticalFifthIdentity.Read projectedColor 256 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough224) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough288 : CriticalFifthIdentity.Read projectedColor 288 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough256) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough320 : CriticalFifthIdentity.Read projectedColor 320 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough288) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough352 : CriticalFifthIdentity.Read projectedColor 352 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough320) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough384 : CriticalFifthIdentity.Read projectedColor 384 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough352) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough416 : CriticalFifthIdentity.Read projectedColor 416 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough384) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough448 : CriticalFifthIdentity.Read projectedColor 448 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough416) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough480 : CriticalFifthIdentity.Read projectedColor 480 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough448) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough512 : CriticalFifthIdentity.Read projectedColor 512 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough480) 32 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private def colorThrough528 : CriticalFifthIdentity.Read projectedColor 528 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough512) 16 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private theorem colors (d : Fin 528) : projectedColor d := colorThrough528.holds d d.isLt
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,507,4430] 4542 :=
  B507Numbers.rank_from_chart B507Physical.chart colors (fun _ _ => rfl)
end Friedland507

end

end CaseTop507

namespace Friedland507

theorem rank : Arxiv.«0805.3777».IsGenericRank [10,507,4430] 4542 :=
  CaseTop507.Friedland507.rank

end Friedland507
