import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Complex generic rank of 10 by 475 by 4161 tensors

The first two factors use a cyclic orbit over the field of order 8513.
A spanning forest reduces the physical equations in 494 free matrix
cells to 11 independent normals. Leading-coefficient extraction proves
ordinary tangent injectivity for 44 successive marks. The explicit
short-packet inverse certificates give the necessary marked tangents,
and common specialization assembles them into a spanning witness at
the dimension-count ceiling 4256.
-/

namespace CaseTop475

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

namespace B475Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (oneAt flat flat_lt)
local instance : Fact (Nat.Prime 8513) := ⟨by norm_num⟩
private def normalWordsPage0 : Array ℕ := #[
  0x40000006140000000100040000000000,
  0x200080010000000000614084fc0000008001,
  0x0,
  0x21400004000000000000000000000000,
  0x214084fe1408500001850000000040000000000,
  0x100040010000000000000000000000000000,
  0x40000006140000000000040010000000,
  0x213f0002140000a13f0000001000c00184fe13f]
private def normalWordsPage1 : Array ℕ := #[
  0x85000008500001000000100000000000000,
  0x2140000614085000000000000,
  0x214085000000000000850000100080008502140,
  0x100040010000000000000085000000004001,
  0x850000100000000000000,
  0x85000000000001000000000000000000000,
  0x1000000084fc001000214084fe1400004001,
  0x85000008500001000214085000000000001]
private def normalWordsPage2 : Array ℕ := #[
  0x213f84fe1408500000000214000000008502140,
  0x100040010000000000000085021400000000,
  0x40000004000000400000000000000000,
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001]
private def normalWordsPage3 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000]
private def normalWordsPage4 : Array ℕ := #[
  0x100040010000000000614084fc0000004001,
  0x85000008500001850000000000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000]
private def normalWordsPage5 : Array ℕ := #[
  0x214085021400000000000000000040008500000,
  0x100040010000000000000085021400004000,
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x10000000,
  0x850000100040000000000,
  0x400000000000000000]
private def normalWordsPage6 : Array ℕ := #[
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage7 : Array ℕ := #[
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x850000084fc001000214084fe1400004001]
private def normalWordsPage8 : Array ℕ := #[
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x100000000000001850000100040000000000]
private def normalWordsPage9 : Array ℕ := #[
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x1,
  0x100080010006140000400085000000004000,
  0x85000008500001850000000000000000000,
  0x214085021400000000000000000040008500000,
  0x4000]
private def normalWordsPage10 : Array ℕ := #[
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x100040000000000000614085000000004001,
  0x214085000000000000850000100061408502140,
  0x10000000,
  0x40000000000]
private def normalWordsPage11 : Array ℕ := #[
  0x85021400000000,
  0x40000006140000000100040010000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000]
private def normalWordsPage12 : Array ℕ := #[
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000]
private def normalWordsPage13 : Array ℕ := #[
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x850000084fc001000214084fe1400004001,
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001]
private def normalWordsPage14 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x1]
private def normalWordsPage15 : Array ℕ := #[
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000]
private def normalWordsPage16 : Array ℕ := #[
  0x40000000000,
  0x85021400000000,
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x40000006140000000100040010000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000]
private def normalWordsPage17 : Array ℕ := #[
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage18 : Array ℕ := #[
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x850000084fc001000214084fe1400004001]
private def normalWordsPage19 : Array ℕ := #[
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140]
private def normalWordsPage20 : Array ℕ := #[
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x1,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000]
private def normalWordsPage21 : Array ℕ := #[
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x100040010000000000000085021400004000,
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x10000000,
  0x40000000000]
private def normalWordsPage22 : Array ℕ := #[
  0x40000006140000000000000000000000,
  0x100000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x40000006140000000000000000000000]
private def normalWordsPage23 : Array ℕ := #[
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage24 : Array ℕ := #[
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001]
private def normalWordsPage25 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001,
  0x85000008500001850000000000000000000,
  0x214085021400000000000000000040008500000]
private def normalWordsPage26 : Array ℕ := #[
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x100040000000000000614085000000004001,
  0x214085000000000000850000100061408502140,
  0x10000000]
private def normalWordsPage27 : Array ℕ := #[
  0x40000000000,
  0x85021400000000,
  0x40000006140000000100040010000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000]
private def normalWordsPage28 : Array ℕ := #[
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage29 : Array ℕ := #[
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x850000084fc001000214084fe1400004001,
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140]
private def normalWordsPage30 : Array ℕ := #[
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x100000000000001850000100040000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140]
private def normalWordsPage31 : Array ℕ := #[
  0x1,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000]
private def normalWordsPage32 : Array ℕ := #[
  0x100040010000000000000085000000000000,
  0x100040000000000000614085000000004001,
  0x214085000000000000850000100061408502140,
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x40000006140000000100040010000000,
  0x85000008500001850000000000000000000]
private def normalWordsPage33 : Array ℕ := #[
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000]
private def normalWordsPage34 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage35 : Array ℕ := #[
  0x850000084fc001000214084fe1400004001,
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001]
private def normalWordsPage36 : Array ℕ := #[
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x1,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000]
private def normalWordsPage37 : Array ℕ := #[
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x40000000000,
  0x85021400000000,
  0x10000000]
private def normalWordsPage38 : Array ℕ := #[
  0x40000000000,
  0x40000006140000000000000000000000,
  0x100000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000]
private def normalWordsPage39 : Array ℕ := #[
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage40 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140]
private def normalWordsPage41 : Array ℕ := #[
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140]
private def normalWordsPage42 : Array ℕ := #[
  0x1,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x100040010000000000000085021400004000]
private def normalWordsPage43 : Array ℕ := #[
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x10000000,
  0x40000000000,
  0x100000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000]
private def normalWordsPage44 : Array ℕ := #[
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000]
private def normalWordsPage45 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage46 : Array ℕ := #[
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x100000000000001850000100040000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001]
private def normalWordsPage47 : Array ℕ := #[
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001,
  0x85000008500001850000000000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000]
private def normalWordsPage48 : Array ℕ := #[
  0x4000,
  0x100040010000000000000085000000000000,
  0x100040000000000000614085000000004001,
  0x214085000000000000850000100061408502140,
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x40000006140000000100040010000000]
private def normalWordsPage49 : Array ℕ := #[
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000]
private def normalWordsPage50 : Array ℕ := #[
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage51 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x850000084fc001000214084fe1400004001,
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140]
private def normalWordsPage52 : Array ℕ := #[
  0x100040010000000000614084fc0000004001,
  0x100000000000001850000100040000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x1,
  0x4000,
  0x100040010000000000000085000000000000]
private def normalWordsPage53 : Array ℕ := #[
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x40000000000,
  0x85021400000000]
private def normalWordsPage54 : Array ℕ := #[
  0x10000000,
  0x40000000000,
  0x85021400000000,
  0x40000006140000000100040010000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000]
private def normalWordsPage55 : Array ℕ := #[
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000,
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage56 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x214085000000000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x850000084fc001000214084fe1400004001,
  0x21400004000000a140000000100080018502140,
  0x100000000000000000000000000000000000]
private def normalWordsPage57 : Array ℕ := #[
  0x213f85021400002140000000000040008502140,
  0x100040010000001000000085000000004001,
  0x100000000000000000000000000000000000,
  0x213f85021400002140000000000040008502140,
  0x100040010000000000614084fc0000004001,
  0x214084fe1408500001850000000040008502140,
  0x40000006140000000100040000000000,
  0x100040010000000000614084fc0000004001]
private def normalWordsPage58 : Array ℕ := #[
  0x214084fe1408500001850000000040008502140,
  0x1,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000,
  0x4000,
  0x100040010000000000000085000000000000,
  0x214085021400000000000000000040008500000]
private def normalWordsPage59 : Array ℕ := #[
  0x4000,
  0x100040010000000000000085000000000000,
  0x40000000000,
  0x85021400000000,
  0x10000000,
  0x40000000000,
  0x40000006140000000000000000000000,
  0x100000000000000]
private def normalWordsPage60 : Array ℕ := #[
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x85000008500001850000000000000000000,
  0x400000000000000000,
  0x40000006140000000000000000000000,
  0x1000000000000000000000,
  0x85000008500000000000000000000000000]
private def normalWordsPage61 : Array ℕ := #[
  0x4000000000000000000000000,
  0x40000000000000000000000000000000,
  0x85021400000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55,normalWordsPage56,normalWordsPage57,normalWordsPage58,normalWordsPage59,normalWordsPage60,normalWordsPage61]
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def annWordsPage0 : Array ℕ := #[
  0x10000000,
  0x60005b78d1a574ded90758c1c45001b27e41dde3c90c9544c9799726131f25ec3c64555fd57cf44387f35dec01fd1924bc8fd004758733d003036b6c5e83591bfe1a3d92d6decf1c4b6d2b44fb47c85e751225d3d3987fd478150780cf5961230669138e4b089f945e8921179d539086d41978f487b8485c7e1084d90030db508269d1d20200093bf0032472c5c363248686e7486d5a5d9c17b18dc517ccc53741d5247c89d85470dbc32f2853f4195aa344b871212dd8e81f097ba1979a510db489b082cdfe6ef56b37e09de77e393d32381b325475d8c048d1c60c5c8292bd1c56641cc8006c966b00f0aa536fdabd6f5059775159527ef1e877e08e167a548831484b8766cd2806729aa829e062107254fb7e49282267111637f46773dc4a1d0cf5f257e9c4b047c0eb64c2853d470c9e80829efa0744c935a54ece4878b5e488cc366e761044c8c92d77412c234b86da6c59ac14da4cfe7b71808505de245bd08be3654b9f3de54077f10c056b45e9b42f0dd172c487666cd0625369eea3b0942c26d103763e4f4f70382aa57993532ec4217135a05322a9bf45d9d4866d8d997529c24308a55d5017de3e6b19b4f3ac02ba0b79e2064b8a0b42c9d273c70d1c1d11d3043216941db939511fc94a73c49c96c3050b12f85d8045c3b45455b2a5bb583f0cd100d7c54f545b4c2c007c8f9e11891207f3887a5084dba49b49fc7061c891bb0b3621c0143265db1b11f50af24dd77077eceb329401cc4d9899f1eb203831006d975f48dd55306d22da4d70072c29902dcb36605413d56a1d4f46c867e83a4e6940e89933c587707b51b74217957e03ac2f71cf8a5982cce3b76a8d8a0b7900d14f19ec30c42b23becda86f9c9d054e1b0c01a16ec3efde7510e4e7d4100b5617e04951c74de54b3406c3f7dc92775c40c3ff8e2d355447e13304b240957731d00ebc1ec908e813c38b1ad5f1c2e59f04728d45d44ac8cb74fcf46372981a771c3ed1f686b00eedf8b0321fae6c2d57b0c4180567f5b726964363520440376d8f3014312bd61b16ce6bb5c284a748184ffde5069856c23870bc4549ca162ad0aac0c3c9115e908704a1c88f24d96b75f210792dcde0a733d5414f94a362629d7c14b8fa5575c95a4b59ccf37589b339c88a031d02ff5af44bf7aa55f802f896a54f1a66334000082bcf42,
  0x10001ad443304fb7d3890912099fe38b98317190d158479d7b5a694a215656d6501530f5cf04407529cc77ed83631220926739d4bd30b1bbd05482017029d0b59020020b20f2b6b59ecc6d95acf2bc843725512207ee4fc420d08bc724c9ce2e410f55decf645b298d809dc32d4b610047ad9c9b147dfb2120043802e1c1025f9cb703384b73f1509812598c966e9ac66e2d49b259004e6d0119b41890ba672d55d053014f523c8281b1d3c93e05bff0df1bbd16fcbce774037d38a8c6052e9e7007c47d30899ad4446caba3bf00a35239d9d293d0dd721caa047302bc6e0dac854c14c604c4804504410b2e405937d4c6580f954424fec2a9583088159120bb46a10bf04ccbf311550cc2c987c36d10c8e31f20395015c69418def676d94f200e47363fcd70370211f17c28b13355880b06d8bf43af0ad72cb87e02f280d36091fb7476891427fc19d5518840788482728cc925626022772fd6966345594539965e5e29efd0784e107884d5000b512a4df87c651c998a4b802ca5a0d1091a9d6071ced490699412c68341b4656d2ff388cb503b487a0667042e296c60757710ef3d09de0563d4094a7c1ec146050f61e9e641e3de9456703652c911d1602988d762486e09b007d58e166d342d81876fdb731c8a0c64f04c766904df804e0e2a4198e04783d6c878a008e4a046410bf59234ee47540c6ccfb37a200c0fbc17f24b1d65315c1184e9449b5ca83b00c440c603a12685cfc7f56fa9cdc1d9c86245bd6483d40ad111b533d5c6dc803820c2b749906f77254d621c5b7a537168e84987734e796d918c60b97ca97a54c4cb5a4c053d35690d3906cd84f687408d12e18db286c2b202f8ab66a8cdce4a244aa7aad33833720de822d1c46d9019e78699b145eda7d752cc230b756ed11cd8418419f866855cef49bdd0d7dd955466b8b9c342c7ea5fd57552b951273f1da6919115fd54dd5a448b84ac0b74a95832d39a42ecd6d70cc0e217098855becf554e160a1733ddc0125c6918329c7f77908464eddb0d5ad590e830043b79bd75d4e3814f224dd3539948c50ef4cf246b8b0e6ba85bf64940f16ec4b8d02ddac409f096f7cb92e15125fb63099b9b41ad3ad46d45877f984bf238505f38104102485dae4db114818740c524e457e51e0be06ce092d834da3f4ff5014553c42a15280000e6a0a6,
  0x40000000b4b06256a42c94267305402f5c3c8e4057c69d2fd03a65025a7d6411db869591561c3c4ee09d05f325b886a6dc1c4128a97f82c618557a9d7de25081667b0172d30a4c10396d4490d9c36273f929f72f918a2dec87539dcbd81c3860314e5a24149c92e47edfa9338c67314f03e58420a5f43c032445f495181aa0a1162e111055c40480a500c4b39c12534880203a51022abe0c43178e3b349d6aa42613782170ae155f5cd40f786124654f2047100795e28ad8230813525405ee74e1bf55c51dcb61bc46354392ab26817c67c5806f4fd5883358864015acfc704591743348e9709085023ff0f945200d4443b046c2d1c05544c4c6623e57d1306c9e06c3853d1fd00b019b57d6086934d4c2c4f03a6dd2b7d991cb4aea0b56decd6406e9e8624a9b2c70d17b86ff46dc84b088900192655eedcce7304a62798cc530b0c7712600b9b84a4e8425295d140e1d940a80b6731d40c46fd1bd30a9c03330794be34907a059891bd458167a3f1cbda6f818d32a287c01d6d10a582d15623a87fb570d7ac664505c1a053b8300089b0691a575e6943e2ca9c3468802860fa10a34cfa12367c50e813e8da44fbdd564adc2cd5e6d18a38dc285804a05311192801fc8b7408f88d13e15c49546904e3e5c23d6ea88190a5d6b94db46ff51c47b37808e69543dbd6443c9d36471337413ce0e3f6846c68ec10a3b620e3807c01a6c50f0c6bb84292829d307a6dc613a513c60d44a0e55a02a70bc4c117af50710c75c3269d13da69c189d027d8b51da91c605802465f9ca3654e0ae5423d37305ed321786c4cf71682ee69b9e374375f507f29dec23cc51448bc89c846da105c2198f5bc05f4045847c2c417bf7258d3b4c61bb48204df94798b7a65196aa7c94b340918c446add12967444e31b1c297389d7ba62d4bfd05f5eea5b482475c5c8631e54d5860bd5ff375539f1a80b730031e7b14b0c541e8d2a46c81c3781a0c9037dd99e3600412001537a520d61832f9bd17e907a65f3493b4ddc7781818e9c2f997763e6db418258f0951d9c9455bdc9000490981a7d59818dcb857f9c4f406f0e286bf564d55ec3c566596f1579914440c058d68289970d2dbbe33e608456c821c72ecacf4d44f030bc97145f9879c7c05dec2764cb0269434450100ab1eb01050518e335cd61277c7d58032380000a855ec,
  0x10000000000138b1bcc1880c2dc0312083fa3f81abe82c1c45040d38b16acd5147592b37034ad603a94a656edbc827d1229636583281e46016eec371317832f641db641f8204e7c39e0051fc55321f077834fda9d0a20ccc55015e63fbc30e263137070fdc911b74f690a3dba8010cde67b116ff6651f9635d93a7777c68c4e2c7bb4124e4a7b582a55f1c42220ce0565374b95205524d0e54746108c5e82494b7e7d515983dc12342a21b247484c15132cf4f1184a0667503cb33050fb77bc20a2e3962b25a89e83ba0416527171f34ad76852c04b82c31a973405f2b42199123f048fc41c1f6c08d4b2c0a187fc0e2d4436f547d57d7c477445cc0d30597168229ae95d6546575291b92f4c6bd69f89b571699124259d0e1f758ff450424e78a11436f34fb845f14d828b54817f4d623479544e226072f13e0141717178a02d045a25d5fc229cc9dc03a110b1af8e2169904546949d817cc55c61ec5b8c7255d5a0da433b552dd476e798e723304912ac519d57a4fdf2c5131b4ce445e6b6c2f525821140e1588f40d433b1eb0fa70809f5a48ae0111001ca526c91b033a9ef882f019572f930157ed0bb24684d550007552cb20ff76183e92a3e00c783d6d04065e274449afb22dcd706dd967681ada117d5960f4f4cf3723c17e20320b0d394dbd57b3c05144f1ba26090ed274b842b6ab00755dc5cc5393deb97dbc9092f19f6e19cd3840aa1c726594bf809b0e7731959fd69c851753559072d2596d2610a38605974a6eac4bf5da0dad0b109264bf4f6463255286140e837e3cc3e4e0c7bc00d95988225a804734eab75bc0ea128202a2814bdc3c043e146989ef197176676e9c8c51a446c322901318d0ff21f49e7432de0fb203db5940d01ef726cdbd5685d441c9859d7c296b9608445c73257e565b0cee5cf47685f9d68f250c741849c50a30cc9ab124ce3d4839c2029e412b641d7cc24351da0af53974575fad72fdaf704c9fa1121cc5a66319a754641c46f0dfcd61c554d2b3d0d15a2dab8681cb804e45d296285dc0562dc7429285ef19390761d8854e6e20b7d333110e3189e1b4059d730cd51c954548cc7949101228192929c1f0f3ec986f5f307a12dc9dc018046f02eb5ba95074c094d019a747f9b07402162845a60b10f65717228012065f931254aca435025e3e39a4d69584400019ec0a9,
  0x400000000000001f78712d7e6305072614581593da8b4f6bb891d1191a3f5a89b3a7e4e11e44cd1fb15148d24eb530a3da0735061c8af62e0be87bedd0141fc0cd30bd36867a830957b936d6628f8b124cf9b7a587eb54c148c2e4483317bc6c74ffd4d95f546082e3520d4879c382ef0db27cacf36485930b391d3f729bd7fc2dc60b10821b9a127422e46b8474577902a45e5727720cc307fedebe3d99417031862d3fddd67160148e36c45e74b589c12cac8f52eb553363c1a5e0208acd39dccb2573918e3aa58b326b570f425484f0efd139565508f72b20050a88ca50ed972c01ac2337b8d96b64bcbe175f9da242617c837e47bd13a95e63c8cbe14fbddb71e01f076e24c6b313db6760f9005768462a77c98ca7fe1dcb64e20ff1ef1556440d38b151428a45410a97779ded4561552845593b5fac3368339622497911344751055f0ca2647dc06d356992a67101371a1c27b11550cd6ca41177f9d61a7790b5008f1b147fbc9b5183c77e5148d175e10b754701d026da53ef46fc28c391d3a31421092503983d179418009640805d748aa82fd7e0538d1983ab99a52af15156945ddf7a95b4e1eece6d3174360736cfc241657e735b92861f183411649a9d80e885d6781f782aacb74148e0f4588800770244b6813574a3250e6e59e092177bc95b036cfaf5d3181552d1e065b0562e15bc23211681c862cc7c7475598a1d283db0f910dc2bf52b0807da4324a1ad8561df9063ac22347409695c44fe634c4c282f95f103de01113a3cb5752c08360e0dedf3e8820225c5efe1c10d3b106c63a3629db9284cf5c26c4ca6281cb491d20499775d6802069633298dfea05bd0980778c5f3cbdbba02d8b2a1a00f1a62a9f8173d5d962909e0c4924c1f0250c561d6df4f5359a72182e109190d86e1b48aaa14d610b7eb939467759b23d386d17039239039886759c1eb251402ec788c69f20e4593467c7e183d133e5608e497659f9b82bde8d07982776f698cc7144a6b7219bce5c181c1205505f6ae44617f78f2c3c90f3136c57812489ed77c184b4374dc03710915670c9ef274360a573b57eb051872003acab9133503560a96f3795953b1181d6f0b2946e39f4b762264b315121152082d5673191e0b5c81a3575dca60291d68d45e9608512495f56e51be1bb5ceb4fd035508edd7e36bcdd66130000655caff,
  0x10000000000000000017b86e8da0a74415737e3d49b4e8545e0269c7c5bfe13e4409aff3a4111406717478109b6a739e12a7a29f9a27d5e1d03bc11e0f90286361ca98271d90c12685e52274e7738a06ee0a14afa50044841835df25935b282229fa35fd0a631eb8aa724f154c57e0e555cfd7717b0c3bb8385bfc7a2d5e603884a60bc1c7a70a9f7b4e898c57f9c0a04aa5233242d0c860d5783789da5e36015e14615f9a2cb8aeb499090801f8924651954a5381e3b0d4418c4ef4396277c143754066630f435d1c807410f342145e25a262cf09064c19f1e168551173887c610b14d1107829d73c592680d1a104a88f9b381cb501c3914b76c026a0d7c0725a6def62ae5981203202f258daae0f445b235ec2ad13581a10b2d74569417e509b159904f965c5c11de01dd4ace5c6c1694989d88557960e80ec7c55d04d2b25395ae2ee986b0f143f17a2cc9c634df353fd8c9b0d69e880d096ac0abc4973141631214ccb037fd24a0b3141c79290c17135ad318501c178340fd075c0be52c97a35fa5af48079c255ce938d31c179c651e0935438acc8190dd92f44ddc6f41a6718d570371920983304528456807d536e01f51b51774ef499d4af181009e4ddd7b791ce0b0432d0089a1650acf164be4f67476075b22951f11f1412c2cfc184741199420798e37e7c74d46edd5b66c5a8c0b742432a98648743153444290287d0497107414425954a407ac162e612d2d36f6159318b417a35253d16dc160d27ec1e555a4cdd0aa026b2ed0bc8639ce387e40ab61289eb954304e84b09b1c051d5264574f9a655052b837df157e088d66480d660001a834e550f06e2c37661b05441ec01c675f9b4848891db391087c0d4076b820d9df4e98f4861c4d11047903a0498192381942d3170f1b35d82fb44a1b105f941727249d3c75c87fb120dee07be55ca35958c52b086536ca07b218d05d8088546c38b1e8f42acf273af4f5319486e40e9962c690902917183b9694589f5d652b819347c40acc4483b6558761007873404efa54e58ad681931905b837a164888255c45c329f83eb419d25b66c06ad54e99362834507616cb2e7ec54f0672c78d4154a2114f5ae30d4c0817039b4064f8c7a761200b5d81b9257b026b7e6d1092c2433180bc1520e74af74a391b6227c248446982458482a183e612d18a159835500005ed0e2e,
  0x400000000000000000000138d40f594459bd9a22174c0454dcd08732421b0d10b1b0e7dfea3acc2fa5880cfd45b4ca67c84d0c142cfa46254e722d547133ad533112fc3cf3c58a375e2a00b23389a539f41aa2db155941e09e471b5bca30e5683325c80d4edd86b84a8f0054b853c404cd1649306f46c144632bd07e66581cf47660c290294add84957ca459ca7d70f400260849d7074d3eb22fd5ff7fb0d47822158d5d4c63f16f59b2414c6dc52adae25dac7934d0496b2b3005902ec840294049744099804f90f5617e982845b15791be97886e5cd52326daf2079ced6283197c2fc5f694f8818d6bf821f3e4867e2c688a82858fd83ad4b3807a90e17d20ebe401604d65f830907404c02b78543405df6a2c0020163d4d9055143080da4b741e8de4f12dc514371212f7e24e9637d961e64ed935277598348013e1654d10d3f2daf748b44164ba5b5e600de92638e0875da005e68d07297230f213f38bd05a893e983b84bf6acd66c5f3807a7b0df6e62f4dc72c1c44738ed1991b7805381bc8b94879f07304953d826cd5427f9c4513c8d6f0bb968a4f145e616040f86b1909922f9e5602942201a2125c0aa85dd099052829ec3db1060ad9701c86d52356267ded52b83add77244c8a067dc8fa6d45fd9540c9ea0b61c533b59e0e016e08865094694dd8a4c174cee4823134608e937d44d124b218ce0c4eadd826b8597115699936eca04a5de147d406425e7e497e200f569e091c7c86e4ca6c42297eb6094a1e2a9d81d2c1c29e04dd38374f0d2415dd84465e10ea078c44d5d780e95cfc2fd778c41a6a9dcc116dde08124874a32c100765206ad56891a223c49585219b7e0f6850a728c14d78d4e0322ba04465d938a5f4126c299c15d08e091506115493d20c46430c9b22630c131cb1052139cf5a215d679484021a70bc97533954da14ec0b12798ead55647bf0d409db2b98ce619c90243f28e377a4c4e4153136264d5ec038b5ed54e24c6f2e793a61e113224a65ecd1274dfe39ccc0435a556f07a59eb105893b5330cad4c65fd1086052024e53977b8cd75797083d80add6b444d832220ccce4f903e16bc1c557294a4f2ba851338020e14799f3c1ca00fc072cf6738ca09d58a4a4f7fcd059391c9d24e8455479b8832692165d4688ee4053592a3414bc57d2123d4659a1b2b2d8006c95ca776d400038791c0]
private def annWordsPage1 : Array ℕ := #[
  0x100000000000000000000000001a37c497871fb89307179697656da184c04bbf8219e9301940cd6375f4a50216ef0ed97a356e15692530d1916c8fc75e7d405563d6e148a9e175b1904263513ca6754b7903ec3da1231ff540150f13e25a863e0cf0c766c9661b10dd2461963430d9a046644acc31602b0506c6f22b5de9b697c2b65b4cb2f03a52c50649d0c79305f95174ce26d1c3960739c5a08c141636e912e6f590223a256d042093e209e99bc79f100f29b8277398c3143dd0cdf459599e5dc54ec3410c043f9dcd913ad99e7538b8d6fa9b6306c601c17c0edd0adc3810afc2d4056dde0186df3e4f603053850889255204a5fae11a0291aa901a48e455a187505a06df22ec91c27617bb3235987414de5010580700cf4b546258466464100037e1f346f78a3621893290aed47566b4be41fe59212c21fb61b08a8a81651977a24b9d2a353a37990d071c792234711740477869900e5f88468816126840d3247129c7cb0ea86678d1d3a5c5fd43c4ffd7d154cb1a8dae23a391161710a502171d785260a8d6d7920504b17870ab038f3a04e687c6540c2e1031847246f206f4a9f522c6046bcd954817ce0a5b6598e7ee557a249088b340c2e66b0d7c214f50f400c2077658c6fa3b6d9124b34d7e609dd1571a15fc2ad5c8d4a543bb7270ba111c525a1281e1764007ed649ce644c5154322f8a55004c0c734bdacf6a6c65d3dc99840bc889823ed51c4204a535be5e6e1c9d9c036b933083d18b902114ee6c51e06035528269313c2301c53271c1f912e797643538f4a3504dbf646c87678091bb448c9ed1d9cc0b6c8494170e13a93d240955059cf758dd2ae35b0d031694463145121081d10a6654c2314ff8fd8716d65c04301a85341d3a796a0062b3d70545ce13b45357af45099c15485a9459314686b780db66c580728947ef32100601a3203b7e0c05d5fed97e31b55ef3825c4651d43aa5929c692f70fcb747d80e6e0d07912c608645046c0258882d61060010a797e60a6c51c6a7d9d468ae12581b5f9b1020acf291dce27e1d8dd26fd53d29401a8421cfab4fc55921f1847464499e76d799c20a0982011a4b5301918685f5deef4c4593f115d4eb4f5133e2f58acf229058f727049a29e0b697b5965326c4d89533c73d625e10f20fd54e5190ce2672d027737609b5c644f16808fa80648a1328100004134b5e,
  0x400000000000000000000000000002e884c962d7cec52e5ca50c181159e9147c8a43fed32d68810216be8ff41c1039935c5a954f3cf994c19b645e4091827f48c513a5a8e6e11a127759a387410f4d402c24879be0883c310b3070c26b5c6540337d19fa503876f23e5d3e2f6948a5045fd10629d7c30ac11a67705277a2116d2ce490b41acdbc7b7082857fcbd65cc039968ec1ff73b1a9314e99620cb9b262601c4921795f8060d05c705cdb7739ca28145549000fc7aa16d91103aa9fc053448bd70c19d634d51e384e13cf0ad4be613b591c06595a837bd3363880cb9265138b3174efe34e9a6182d025458d17a3462c4e759dc1686785ad91880fc76725d352c153e0584cabd42620f94ec1bfd792c63e6b80ed65cfd9fa6bc032945a568e1f41ccc5a5c301606d9747fecfb821bcded133c8b61a4213a4dad7ce5fc08a82540645701c6731db200651b87d07701a707b21760373880c327460b116995c5b3c54717ce0ae7655b081e4909d135524e5284209377e01777f1b2e2cf035050bd2230f19459060c8ff57587a8684011b4899f074301cec0ca5d6c6a88f2a7c7cf5079a20e56b88c381219f931c41a3c46ece376ef0d6803391d50db03614f7538919b9ce7209c704343911a6e6163b4dac70058ccb3c42845d252111c1033931a10417ca723178b1cfdf63774d9ca05dd3a41df873b6ac81c10c843bd22dc6067610ffc0a7832d474196106aca82201d4d1355877220016e15f559c43acc79e3ba13e33e1c13c2a5002f4e8da1062153f41e643be0ba0f4f2810fb240756c31a3478d26b81c23c8871d35b134c54ec50c2da8b9d1ebc70649802d58269ddc2500dd62e613d06e04f2a24a985c3ed5b3a01f08140d5938e6f8535160e05812c2c4ea3400aab6e8903e1989cb01579b913f552c955941a5235979403e4eaa7219e7013f0b0232ad1946d5829938c515d27bd9561770b323cfc16826ad5b310a567c81605cc2b8493d3311f0e4be414657697142e7182649a12737adcf4b68312e669f459b79b987c308dd3a2714c4925c4d5272fd30d23f20800e6d7e95ca9c59077813b51c07c9011854c703824384e0ba81d794496c49feb2f308e82884ab668c583a031611429291b06d384066f5c6a820aca7172c0b3b69592f4353448125b1fa8597d2494554b504ff08aa6b48b59407c9647d25a2b3b6c00008bca25]
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0,annWordsPage1]
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def nodeAt (i : ℕ) : ℕ := CriticalCyclicPacked.digitB 14 0x10dc8eb1420f2d4428b466f7197a3094f202c513ae785442b2bc88cc4a542bc3b042082fa564b6489b0352498d18188cbc3a392f66fa867c4b5801115c45c04560eb90d8835615749213225f7c06d8923734c8b05d4169b2e78cfe5021f8124b92a7414891b78b401d0da81fc37c1d0784a1d2a4bb9d447caa03132cc7c35725e783188d222ccc621251467450c18bf4b312624ea9ec242080ff3c753be6d8555145f50c937c43eb57086b666a84090041e8d449868b1ff5c9d04bc70112b8dc1301c39151581b347d5dc456a8ac484c8ad912d44428000caa03e189c841924870ec11d6ab0a544b757d365a8ed97cecad1183dcf0306994c0d2876433951ee18096d26d111e73e042d948ac4046765509769c6207fe0e0466984b6319d49a5ddc7b482881ec4290be16a7552d5e49c1560a5b8380cdcfd48e0a222abdc6e45c0aab746ddc702e022b7bc195d22ecd2478f5eaa524088757b586304582ea5e709c427c0281842497619f5afb57b103e31f195e43801be1f244257258aae5125cd6847d65f5705fd20f3da7d6a556873bfc82f0e29dd53bec8dc3f853e27325b011120e5c2b220857f0cea87cc9ed75519ba9249dc2676680024128a755668d78403044e77e48e67b445a9762cadb53fceb75165a224411cea76f9b2e13f803d7d0c3076c18bc05f81f8883c055f65ad6fe4f54f2e64be12115a203650ad1472521ee372d163d2b7d4520981e4c4f44fdb111572e2ee401e2e3d7d762f42821fb5f51452807677c92652b60d2a3265cc84b70fae0e3c40c61fdd9c4131abf803c1d1761145a041859e19d833907cc7257f68275073cd3a3178dcf6928a42151dd797a19aa54f4e0253ae8b8764c502a3f7548f01880123659663545137b370942c65b1f2321bd9fb7fac7e61e3de92627900f72f5d0820311c476ec2bf17bc1172c3cc3652450ac2a1c1ef70fc070395544732316aa03148493f1a0c277151af63dc9562f959f0235804457117000b799a33620d5855d0343438dfa470d52c17238c082ed88f032018b11224bb105e02fc0fc441e13517f62cc0ef328d8d982a9055927398e0562480729314373d00584267c7e064ce074694944f2cc9f3d52adce835d10b942954063cddffa79382da69419df0d95bc511b084782f564d20ad3757575e001b288e25df54a25d15b24837de8261ac890582ccf027f9efb52e09ac i
private def packPowers (node : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packPowers node n (x*node%8513)) <<< 14)
def data : Basis 8513 4256 11 494 44 10 where
  bits := 14
  lane := 51
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x7a60fdb27c8b0a7c24e8b179c43a3b35ddb4f4461d6b64665065915b4d44e136759e4c4a04212502576a4399f4554d1a1f0980c1176fdbcb6edce69775de7524cd45272fca7666c5cf679b21242a8c5bf2b7cc687c5ca8e716ca720c5200c5f9563d4e0ce155211cc114918263e6533f72d06784635353230584b43bc7547b8cfde07dd95a6e78e688200e9a82089487bddd2c4f298bc3e7c349604e0e3451c6037605a742429da029fc1c0159142b82ed7ec0e79ebd44c5f4834e472e80d8bee5c5c4ea30adb171ef14430890568261dda579cce8557748db568de21848529e62c0e4a322c47e00b8aa67c1592f23f5ef40f9857a709cfc227c4db33cb8499707867201097f43e5d89178fd3d572e97c333b0c7d21ecafb11b897d5bf84e93b50b3c7c2c939117181e0e8196b3e991eb08302be702d7bc7e2c143157c0374fd87733bb88942bf01c565620f03fccc9c671c3b135cd32952e17717e2093e61403a25064e1b12398207e3d7e009246be7b75fd41a620306f91bb82f00c711c9943d4868a094175deb2a09b064ed10c0826114437f8f31777c92d0c1c01f45319f724149ac7bed28842d1f436a19baa3ef573e03b9ff63fa45f500f44000b488182139eed5a15b81642c4fe65e4ba91c788446119e3c6f40e6a6cb8d0f4c95f5c6a1d9017e621302fe1dbe79d0bdc11dd2cd82b5be939ad88573a9d17249584f192c43e10a5ac5696110447e5f5064c8102300c07b155d57f6889ba66985a546ea150f6324e4b278945928815b073346793b901ed4acc2143add5df0e2541843115f438b948568614ff035daa3441c9fe317d5c7037c55b2b6d70c03b040745d13522da88701bf5d8b846c153754552033451ce32bc87d16a42e37584bd101e4aa95c2863e1649ed179fcfda326dc70545c381207d6f023999a114109831c200481ff8af646eddf91a1503967b0507062155878787db1139c1b39b53336d7cfba7ce53df088100c327571e4e3176578cd28012ec42e35e05dc00f06a950e1f677a161251fe959a5345772737d9190404eac4785ca629d5c5a346d47a5868cdb61d44f820b904a37d088a115497c669d64f13880320009bef7ed93e45851cd17458bce21d1d9a69d466130e9471332832c05d4561709926b6d5c3c110906d1364c08b75249274bf44c06089a3d595562d7349a6d6ea52661d8d83d53b122162adb97841d5462df95be6341ced547177553906287b5ce892ce45c570a87c76104a483c2df3214f582733c01d915951823d5409d3aa1c857ef03ee45cd5fb7341fbf74d1fc34a41cad645c65340ddf3e1a48ee5821414d30199c14e9d21467fd4fe0e00ac81c560353a5c73c70e4121753da723971f2b5f70ced275185653b4f781d144482b4130e6825ba57428a7946d8a056c061010fed01f725191623f005c5531cc944751fa729c7cc2bd170d7e113e26d99e5c24c96fb33900843a9df2e3f85b3d19a583339159d863e90f657d88dc4be8cbb2749da859e1cd549c88b83bec7404655f4c0a5441815f16d538dddd50a18abe01b86ab3b99ddc44a15f80e2916f827dfe664e124d1d89ae6144482f3685dcf49f0f5f1d106f170d891c3bfdddd39fc49235f1c79799cd307c7d68758bd7806388e4c1ce42f3504a0ba6a55504532c62700fdfef051dbfc7989a7d496860e00f81574ab520a4d61cb50f3c02775153cb584df7a34ec1dc7aadfd22fa807a20005a440c109c7264bc957050d527f11b15d48e3c4220f4b6cdd65f735151b687850975dd3cd4305def847d7f068edba75ee08ee11660195a45cd63f2589363b524a3d74c9621f0852512536f031c2b1757d123081180603d8aae26f5303582d3814d9d60f237505172593c41dc5440287d85933c9dc80f6842510a1d6e29f47121bbc0472a9dc5c1f252ef22f41ae50140cd4ff18be29341be2ad95b6335c1d820381a7158d6d44380dfa67560f50a9996123fd9a2096d95e43e8b5217199815e880f25548cd331f0b247185bbd7ed19365e7c8ed1c0903e327d1cc4804a084c18e100240ffc57b02356ac4d0a81c9297283831025bdafb3ed889c5bd5cda149557d7dd1d3119f4440806193a33ec5d73625b250efc9762171af02ee0078354872f7635bc98424ff427cc861368d87d43c42027560281602d4ea5dcda361eccaf366d8fa927c105c8251be844508aa4be120d2d749c401900045a75e2b1a1cae761858eb5e710e867cd3a933098741e8599419602ea2b0970b0e5556d1e088483689b26045995149384b92600f034ce4b692c658634e656110e2cec63ce48970c0501557b60cd252d6fc28ed05f62648f736a48873141c6d74496722e297133e38f415241e16748ca7a3c359e00ec8aca070deaa04e9d505f25e371f701a52ad585f78f592779143df60650ed329a06e74ecd247729fc90a6980c490460d0b9d2bd22ec7005640e2a7ca5d2e39e1731090995d4e8dcb87454e7767693a83dac8997bc0e8a22415a0136d2d158258d353c822b50294c183047f680f97e743ad1f802e095761440f90acd80d3e615e83365dc71a0d58b6ddd26432d59c80421d4e746dfc254e4cd23c95c8a49bd0b302acaab46e04b365d93a4683cbaf61a43a345c1df63a001e9755c52a20c0af831a5c6e69a450c55f00dc3559dcc69dc10f2abc7140675ffd7a2d12f0d64ec4522ca224179b4269743b77af8e88378972b48e1dfe69e5cfe2491af85ec5b8d6981cfd2f34b1d36fd0837260e7217986e380cd3e9231c855313807e7a7428e5addb834ee4373307007c0ab84190b4c56f60a479e01399491954ae576cda760ee1c15798d7d403d10002d2206084e17f15e48a4101a53f80884d6371e21107a5952d2df586723d52fb28499ad19640416a760fd3a7d3355834e2f47708b27bc4be161adf923f950990d4deba64b10f84290751167418e158997d04144083b2c1ec557137a1314ad5170458d2b751ba82897eb191cee21cfd43e3dc59e4693c7b42128850666d4fa3890dde023954e5ddcf92127517a0d706c906686b740ed49a0df156c28ad9ae0ec101c0d38ac6319c07f6fd126982a454c46051fe480c4b645ec0b35a90b8c4704e03079096366998f8592178158e5e2744acdfd4768e0481f193e095c2c150404cb70801207fe0a9711a94216851fa30fb541c18812de52d5f6c44e0ca961cca4a26e5da76484cfa2201eef44cd9f62eb9b12542477e4bb10b8527d77003c1aa439799d959460d17fa13e64309b463ee40a1101196f1408ed5224cda54cacf66579922b7d493e082e1fe75a3c0e745504af0b656ba4e200c80020bf96c54d0e5738f814254df7023d2a518459843e9cf42479ccb01751584335472a2664f044241b44542c22c458435b25c930078185315b496323e145f12b847167631e7244b860280a8a99816529632dd47682f8ff147b9b5244398a05e658e32e8d7143395f1c7a087df6bad90553d1e1a49fc7645650386704c274657ce516cb4fb80d2956a3df5b394435b491ef8ef1026594c7e6d9356921a5379445343b5c34130685ce10e517638009df7151d11646dcf0348448445e460560bd8e973b9273183ded644c9c9f745112027fc9b61184ad141948a311586d321060413fb1f3b3a340950abc1704ab8f6107c85663b65f302a3d9b26934d0627555ad0e1d96a493c210656d8f5790c9316691e4a5f4c39d0094156555822f25991ab181d2dd5d78f911d1819f6aadd000f4996d295106057c18d25e6d39128609b706e1aac695d3ad087955e38a033a7ae5bd504746b276207d551120bc550d3791db9c3b7441bc4345432f6aed3b162ed24852bce21576537f62e579a58e9b7e84197ef7390bcc3719f251a4518e42a989c03f1bf91470c2d57146311b9983803e055c20c85a62b78f113cf009c4544caa5729a254eac7705ba5b85399c1e880016907dfe12f3a84de352080d21abc4426b197af837dbeb24656fa3e351ea12d54244864cb202093f982e5d3e14a4ad971782774591ca15f08f95778dfca84c86a670cd11702bc0073a88b3a0c70ac446e420a2041d960f6097716cc98a56a8b822c695ba08ce0033a54c8e7710e7e1cedee24a1d35d3da109442811f522cdc486ef011c256cdad7c9093a06cc6b8364833435ba0761fcc6f8265d456486c76080e069c56318ce03f96a70e460112a601c10aec2c525b01b50598c075c6024170183c84b1920b42bcb4f3704b316c341156fe82737021fb744ec4ae16086df26596ff0901eaf54b88d41c052e778147da1bdcc4011ec829765c12f6548fa55251372683510167d110072741254aad75c538c8d13bf049700bc7fd367c1e0501dcbc49c4b618185e8f1a2c043552df7205088084674a0476a91266d285157b30a8b0c55d6319fe02f7a34bdd073816725785b230cc5cf06400105fc94e96870a5b7c0a12a6fb811e1024c22471df4e7a1028d6580ba8271d9aa39513327822120551c8d511601811ad92e412fdacb2988c632c8df0a2f895c238b19d76e8c11b3011f1354c9f710fad96e1eae03b7f8829b558c0db3ffcdf14215746339d9ca73ddbc33ef949543248a76bcc3bd3b209e71c316e513a117d72895197dc0694264defa54c40d95544f7c7788132455ddf544a534f4d95b6129a1dae1a098342e7087206adc004ef976763850f5627da4224201b13028f1d424589b0e94c1e71ac1235ff58e703fd3fe4db08c2568a0ca45188ac36990827d05fd874d5d1a04a855e0b8041b7b083e42b31db2747d51e488d35968313aa286470e464c35d108117542a5b4549892076d4ce651ce804a0ab096b11792cc0854c0e11e4d7b7c88e8c0cf941562fc7a446654a88300a9f418cdf517854304db8370505d36d186443c25edc5019d1c3159a423a35919cf3ea874780dc94516c4edc5cd58df591da2a197943518850350d3c81d7108a7116f503137ccb3356ee0cb3a758875e61b8c7424d22076c0133fdc1f85ac4a386168a493188dcc3cbc1f02ae10642d315bc7889e7804e01616550a534c246153b80c915725cce0f41ebf2f7ddbd8475d426f187c30690d5e221144b387607d5a5523232cdf1a0a4c96a1c1c2f165901041ac603164eca5256c977b13b81876004e437ca9a85794e123353172503b415e0039d4459d06385620231105102067ac7b04bb8b664c50a135c1163428cc4667b15d2a6471a4773f0e76720c3cd15e5ed084a21400aa51665d3d63708e12b66d69d0749d036635c1b2419a1adc7eacfe637c132e1dac2f53b01f2f34e09d7416c1fc30347227b855300e0857616292d80da82cc6038cef12096cb1e4044b0b5401d5a79b8259894d908a96b313996cf78b41352570b0436f932c32f4480707491b46a0e021235ac93ed0dee62008f641499ed09791637d287e7168d2d903052a702fd7f9092841535dc8854689df824b805e3fe9b3e0f006cd60dc3a15b09f816f74d160218955768c28440401f95021a13042d55328a9c57545862a6614cfe7c75bd95ee839c0b392bc2d918662e783200080ea322452f752d9cc3844d69b08f0812611024d756dbc7146917f5d4138e484dca8148dacf83fc94d46a88b00c08d6c121c97e51554c46319646734d7c4290dc5849b560508d9808739492376847d6466cf567cd5e8314d898506d9ffe6f8a10a352d9ce494d8ad5915f7c1fa405145394a51de9d904f38e1832249d006e580323c5d9f34a132672cc92106c89617be1a83099016d6aa4111157458956054d0686cd043c9d73843903565afc63b363508102a4ffd4d0d2100d8981478ea1223fd474a60f17950918eb942341fe1aec5974610a03814c14b4561b4c8411d4179bd92963cc2542af05c020d9c431f21598688d8fd23ec30515c52d7184d43238701e51ae884006a401155243830b355657328e7402505584b588bc115c42a60708f26bd9d03746067c1ba503d3d201f1203e03f54fa0c66fa8bc21c7c59b1b806ed1664c3221e12f65d7cce85c84b9111d1ac84975f543a39f2d4a28b6276e0d2941f4b4d4c4ccbc1ca4c4281a869e40e97435388b7a8189be65998a358155d3a3f34def575d8d169103b60099fee0fc0c2151c0f7352498c46e61e5e0f81570832169828ddb036ebc2700b0916752984d130a9dc06488a51616c7a070f57be68e60f9650d64b3e183486af11081d55c3a7ee4be90c8d96673cc5264b50e0e17891870820d627c851355290a2336d49dc0c38ec17219d134f25b658415a9834241da0af001c651cba731c09cf118882881012953d8049b5b304e75098cc72c9d4662331c49644d0f74d358b773b17c51e68af2717e10f84fc552062cd5d2cb447010ad57363343a71b31ae0541ccd051dde157f31be0146ced617a9d807475a704eba0b60fe181a3911c81247c7042bb0b1411bc6d41660edb67789043154f2022585aa00e8bfb570cb8321c445430949cc3175b1909a92b85821b7c145d97a24016f948d820f701091a5145f686f70fbf47b20a44a644bc0615d533f38b4611c4182103417e3ac449420a9aee44282036abd25c02f1ff454ec7803668f2d1d08c43770567968b010c4aa9a0514220200fc86cf4b9421625954545db48eb31511c967f1cf959c4e331ce059c10dd6c83e2d73c1900040751912212b482b61160e52fd44784090f4712699755934a3406f4d5f176c2e5603ca4651760bd4a6821345806046b6090e4bf0769211d04b2d2d865391d4865dbc3992b2446c3b3d8894919a013eb01f57ab1d296f14a6c4c2836c7aed683834da96496c3654064b4976dcfd2028815b2024ef4677c65b70c19124e803723b151e267f5a50142d82549083644b09caf4f144c80b694110888aba2c489c1217d2f56821e4e34bc0871ab0c3d31d9b1a84081527fe85450b7c6c43b9db33840dfea3a50f3737a448c75ca11a0ff0d762cb81c75019f650a5816f555e0c76505b9d44450a512a15782e0106c5d14f9027bd30542e51f61828ae211b4c261c8dc380f28d74420035200889511c1859a262585373a01282ac046b45e08ae2150ef747914ab63158ef33e0dd281e9e900f8901e7cf493b812d6935e10e3e2cd8dc03768b3261910f012acd7d6740d015c888e8513c379759dd1c74643d35b11a2f694a0fa5a684e565e0e526211f9334f207435148835bd1f835a2cb8b51a9f6964cdf9a6f78a6d41853471db004c7a6c7e0610879f7b987e3411d5ef6dec7c0267e04f2fbd46e531561d1380584063480b268985468fd1035288f753d0173938ed33182c51452d55f0c1a41437033ceaa5ccde315f48646462d8a529304677070bc407344106b11d0104a48075119b6a4ee061c76097cb639465156260c94fbda120ed057800e114d5d398e04e788c44141f3f0fa5ec024d8c57273870b663964e1e2d1985d450e502b455940b58973924f34579177d837613d2a903166ae965a238085626950591d38d9851fc8cd66807ad6ba5e5759fca3676b0bd466fd8f94e7c61b80ac7f03bcdc885f0523e38215d858a08de36a0b3076d927b48218aa790112c2d500745fd8a455c190e222a184a4e618ba53c44d410bcacf56dca2e46cd20032c432b10796c748d0761763d6777df8297801c3f125e030a6595f9c5a308e20c1081a0bf1d6224a1054526c0d3101941d0ddc1787a9c9353c01b347968e846219a412ec531708604134b24a107bfc7e4367848910b12ca1d9cd9947598a809452b762c4ba17198e702ce086e313df1634dcc80020194b040c95a4158f4982257ea23c20487a3893446a4b5951a037a6af8bb61728edd523077980e43f3109817f302146f48704b73b4908e82596963e25c8e1f2cd9d1cc95922361d9e3f4434b4b05f580fa9c17644564953604d31b61c352f160654fac3751b2a0325a49a2d7e901440ad901277a127d32d971f438c5ff1b91d8a0a0d2b94d7ca163c243431b20443607464926405b41b8444455d16244e090be12a52cf6d6da5e0438d5861e98ec53ce0c30a91eb32a285be3621dce54960c57a4dd2879b9bd224619a383cc7f86bb165c0e386cb762452c0b7896d813514157e40e1002495026bd7008360d497c813de13240310aacc1457108da6130e465cbc7946ba21001a900444a88e0c2cd13123d9588f094156023581af45710a877b8287205504942759f06e91fb36f7c7c480f1d3949d9f552f94dc771f166c6e01bb45990f87027c9566be925f6808d03474075d1bc998d63dd8f11e98c474c7536382ccbf327291af7290fc77795a787e9da8a4418ca77714bd55c58793764512577cd67b536a0c21534ed80261bf53f00f433cf9c8b3f1a08e2a755b53e0133e7d757de1e6c8492be49c02c2031a40593443d9d33d03148037ba9e8034c5c76148602105256aa735cd201cb419e7550d256c84e6332301d5402549823396f75e2039a20814476304252403874b564c62f30e19c3395508932889d1814469d4b8c7682bc00700564d5b41fc5fb46220a074f47d270fd26c62b939c38591db2d6cf1607bcd61022415a2aca05a3fb5c9279a0a8736e607984e554818b14332dcd1c042b134a82c8e9c6cc07bd46691ff3d694916db4bbd51b1a175ea123d42c45fd30d9f153f81de65f3ce410cedc1029bcb0f46f1b505981a2b0ed42cf404db3f045d6a803a0eab5228ccb020d1503d4c5ef40cc8a126a085e5678a2d51702250afd962195883c31343273b099dd2eb5dbb14b9ecd1f892f0185118977dcbd7471060840d05f8660d25082a07f5069880c1be46ee0bc1c0d49a9e00549db737420fcb4d0576213b443020984515081cbd3f21b3c2448858114cece6cc826b403c4a210b50215d0978b7381670437189e73ada6e640010045542064ad20ac7a49fd13a4d1e07d3dbdb49a02115ac878f1bd143b5db0b9476e87d73bc9f311f9884c0bf98101e742f725b9da48471feb2fadf125f6cf966ce8e64278d1b067edfa21a5844175bc7d45bb50e12d4486f2698db05ca578a7e246951ba8d947c8cbe34c65e070a2056c8091a8f0ee596c33f40852ff8dc8674c50610c457d50b1e121a18d902218ef932493202da0dc222209a72c1c5c300ec95211755754dec21c6ac0fb3425c8a5811454870955142df1b10696c9098125be5643db9b598d23048160a53fc14972ddc71c36599d129605bc4b69f590504ab107080124a8135e32fe06f6a49cff19ec992018855660a0a4746d0f577230d1d3ca148f82fcd4802204037061668138deca3f744a025fd1ac0d78177003da9b143902a824a13a4a7d607789567d3e21f3764c43ab75a57ca6e397b72e5d5bf589cb877c3813e4ab14b30df52c3681825f3ae8de447650ad4284f4c62384f916160255f9939408758077e39a894ebde0d4f4c0cb6539a495ea8ceb3c999e10425aa52ed4873810ca9a76c01305aa5f807a19e7c5f55f8c7f6d53a28a5f0014edd7939ecf3642495f24e0161018d202c151dece14e418a4019c936efda625eaca427c04292304d86d6900e5a0cf1967692950173199180eaa0121fbd19c32b4dcf1cd10401d35041129201c3a589e531798704915caa84499444e89f6134e84853b415e003802b26ada0fe2fd81cf7ffd9393e9173d0e5d01b17ddc2c09d56b678b03de6b081120ad15647dcdfda5f8db8f5439b727ec6131253cc581c956e608fc017154e02374e151f3de81f30af5eb41f855995de87974bb4e0f0ce40212fe986c73a5fc06a2ce5d72086765b7d4de5878237557cb7f4c5476a167a02654f422e303c1d075587d36658106057dea62f7a066450935042f09fb5168777112857e460ccac41e189a1939d8449e575a68d4a5c7164fc4127cc280745aad5eb824730420682fc11c50d7e00f3fa834c4060df237705e05b643936afc90d56958cf7e58541360c9da218104c22886ff60e5f9054dd22442c08a67671523135a01e251085a8108d43375587f2e7c0773fed8954e6d0bf08001691030427805dbe37985d2609fdd5d59d438f1088c233c78de81cd4d975ca1a333eb9de47484fcc42605fc3b7cf3a17b92dc681e0f77a557d6738ce757cb153373213c6087d2b5780cd2c220999d3ea0c9902056a2437934c6d80d11374ddd134a8dd46ca1d055f184f16b345102b61f074f74772465d9fa04297fc6e4126528308622be87176b8cd0c6c8110c77c992413fd6d06e111104d3960e2e180764a908ba26a45b510e141f7d9a12e4529f492a41709239d6f8537d3754849f515a250dd57d4b850c7c2c98025fe01fb56ee38e1b2c49854b02de047375c4282558838400903ff15ed97e7e753e362f4cf64c900c42ab0f0f52382277ab97d768e9e501f7603d6a4011020196ef2e3c9c6714dfba25012fe085c6bc0bb801e4fd4a1c8151fe384cc3fd2b35b092ee5f1074b51211d59991394d5db38b572e28f4b0d5c39cdb09f041720946fa11152cb12f9d746f202710064001
  colors := CriticalCyclicPacked.digitB 14 0x2a34a8429eca7229a4a60295ca4e2914a3c28d0a2b2888a192840a0727f89f527b09e327689d227249c026dc9ae269499c264c98a260497825bc9662574954252c94224e4930249c91e245490c240c8fa23c48e8237c8d623348c422ec8b222a48a0225c88e221487c21cc86a2184858213c84620f483420ac8222064810201c7fe1fd47ec1f907db1f487c91f007b71eb87a51e707931e287811de076f1d9875d1d5074b1d087391cc07271c787151c307031be86f11ba06df1b586cd1b106bb1ac86a91a806971a3868519f467419ac6621964650191c63e18d462c188c61a184860918005f717b85e517705d317285c216e45b0169c59e165458c160c57b15c85691580557153854514f053314a8521146050f141c4fe13d44ec138c4da13444c812fc4b612b44a4126c492122448011dc46e119445c114c44a110443810bc4261074414102c4020fe43f00f9c3de0f543cc0f0c3ba0ec43a80e7c3960e343840dec3720da43600d5c34e0d1433c0ccc32a0c843180c3c3060bf42f40bac2e20b642d00b1c2be0ad42ac0a8c29a0a4428809fc27609b4264096c252092824108e022f089821d085020b08081f907c01e707781d507301c306e81b106a019f065818d061017b05c81690580157053814504f013304a8121046010f04180fd03d00eb03880d903400c702f80b502b00a30268091022007f01d806d019005b0148049010403800bc0260074014002c0024265090421d07e41d506c418d05a414504840fd03640b5024406d01340290013fe0fef3f98fdd3f50fcb3f08fb93ec0fa73e78f953e30f833de8f713da0f5f3d58f4d3d10f3b3cccf2a3c84f183c3cf063bf4ef43bacee23b64ed03b1cebe3ad4eac3a8ce9a3a44e893a00e7739b8e653970e533928e4138e0e2f3898e1d3850e0b3808df937c0de73778dd53730dc336e8db136a0d9f3658d8d3614d7c35ccd6a3584d58353cd4634f4d3434acd223464d10341ccfe33d4cec338ccda3344cc832fccb632b4ca4326cc933228c8131e0c6f3198c5d3150c4b3108c3930c0c273078c153030c032fe8bf12fa0be02f5cbce2f14bbc2eccbaa2e84b982e3cb862dfcb762db4b642d6cb532d28b412ce0b2f2c98b1d2c50b0b2c08af92bc0ae72b78ad52b30ac32ae8ab12aa0a9f2a590463f90df6323cc242f50b8d2c6485c194c58512943fb0bdc20505480f103140f0
  normals := normalWords
  ordinaryPhases := fun i => packPowers (nodeAt i) 44 1
  ordinaryLeft := fun _ => 0
  annihilator := annWords
private def prepAt (index : ℕ) : Prop := data.ordinaryWide index=encode data.radix 484 (data.scalarRow 0 index)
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
private theorem prepFrom492 : RowRange prepAt 492 2 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prep (i : Fin 494) : data.ordinaryWide i.val=encode data.radix 484 (data.scalarRow 0 i.val) := by
  simpa only [prepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom0 prepFrom12) (rowRange_append prepFrom24 prepFrom36)) (rowRange_append (rowRange_append prepFrom48 prepFrom60) (rowRange_append prepFrom72 prepFrom84))) (rowRange_append (rowRange_append (rowRange_append prepFrom96 prepFrom108) (rowRange_append prepFrom120 prepFrom132)) (rowRange_append (rowRange_append prepFrom144 prepFrom156) (rowRange_append prepFrom168 prepFrom180)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom192 prepFrom204) (rowRange_append prepFrom216 prepFrom228)) (rowRange_append (rowRange_append prepFrom240 prepFrom252) (rowRange_append prepFrom264 prepFrom276))) (rowRange_append (rowRange_append (rowRange_append prepFrom288 prepFrom300) (rowRange_append prepFrom312 prepFrom324)) (rowRange_append (rowRange_append prepFrom336 prepFrom348) (rowRange_append prepFrom360 prepFrom372))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom384 prepFrom396) (rowRange_append prepFrom408 prepFrom420)) (rowRange_append (rowRange_append prepFrom432 prepFrom444) (rowRange_append prepFrom456 prepFrom468))) (rowRange_append prepFrom480 prepFrom492))) i)
private def annAt (index : ℕ) : Prop := rowOK data.radix 8513 494 484 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true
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
private theorem annFrom8 : RowRange annAt 8 2 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem ann (i : Fin 10) : rowOK data.radix 8513 494 484 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [annAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append annFrom0 annFrom2) (rowRange_append annFrom4 annFrom6)) annFrom8) i)
private theorem light : data.Light := ⟨by decide +kernel,prep,ann⟩
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 8513)=(data.digit data.powers index : ZMod 8513)*25 ∧ (data.digit data.powers (index+1) : ZMod 8513)≠1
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
private theorem successiveFrom4224 : RowRange successiveAt 4224 31 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successive (i : Fin 4255) : (data.digit data.powers (i.val+1) : ZMod 8513)=(data.digit data.powers i.val : ZMod 8513)*25 ∧ (data.digit data.powers (i.val+1) : ZMod 8513)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom192) (rowRange_append successiveFrom384 successiveFrom576)) (rowRange_append (rowRange_append successiveFrom768 successiveFrom960) (rowRange_append successiveFrom1152 successiveFrom1344))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1728) (rowRange_append successiveFrom1920 successiveFrom2112)) (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2496) (rowRange_append successiveFrom2688 successiveFrom2880)))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3264) (rowRange_append successiveFrom3456 successiveFrom3648)) (rowRange_append (rowRange_append successiveFrom3840 successiveFrom4032) successiveFrom4224))) i)
private theorem rootChecks :
    (∀ i : Fin 4256,(data.digit data.powers i.val : ZMod 8513)=(25 : ZMod 8513)^i.val) ∧
      IsPrimitiveRoot (25 : ZMod 8513) 4256 :=
  CriticalSixthNumeric.Power.of_steps (25 : ZMod 8513) (by decide : 0<4256)
    (fun i => (data.digit data.powers i : ZMod 8513)) (by decide +kernel) (by decide +kernel) successive
private def topCoeffPage0 : Array ℕ := #[
  0x171d38980565ae936a2de1e1e0d193825248a257675ef44e5ce757cd193811f984b0d5c2b716a850828d5120104548654c922261c83724bf4261484938239fc5b85ed113e2b309871c50bc1468926b02744527eecd785eeddc65eb153d5fc509522c427745293417f88733133a08f32c5a2a438053d11ad6080f2d8e718797f70744b13621139e1c4de69696d42c5d6908d3cec36c4959d2784306b70a997734f8db3643987d436486c254255e01674f9121880728438051779c4e883b402b6c3c2b9798db6b1b9d0d31ff01672635bc47af58330ca8f933d30262530ddc55d1130d108d6c562902ef68514051118c425df536a69e95fa435c1f80235e360fc9cf454210ae43c0fd71e216c91e01d4c5fb8f5883203723c6cb251d84aeb7219cca4e699bc4299358816070e805143d5bc84c843bc7f217688a177d1b1f3c4da0e79d98bc198211a1ef53e439488cc02e1a7513250643554291453479d00284392785d2352384117b6d45f5e847934c2c8350d2861e4eb598e555db1d65243cf5cac61e19cdd9f7b08f56592ccb9397c9d742e905445ddf98281d85470399eb6f79135714529b0c78abd805a060209df7a3008ba226444ab2ce0029757dc0b302139d78c101945054ca0e5c7052f99dba834029431794d15c61772653857e44a57376ad9585342581a74095672d50cef6909d3e5381393267a00266292dd4d48b564ad4c191479fb963957c264185702ab600f0fb0022125dec66ec5d4e6adc3c750302351a357010071a1c71e8bd42d3ca153cdcc3b19141b255dcf50205604b4b6c91847c8b6c1ef944824c109e19545f16390e343260db2710879a6d006b126c0bd04fb4ffb0be0bbf118d8a74a69b368385263266dc037a90cec22290f8108c6f2018dfa250308c9242dcf8602d5b8484d0083d8a038849d619742e0520aaa0f431b4e284355fa6585cc5a6a70c1b000d54c192cf352fe5f5b54208370ddcb79262513220b950e65dc4526f45c703841edd5f509db5568d504adc6d057710b680495421add7ee5bb8a8e29f12ab2de610602995a234dd4601294a6f66ed0f758603d40764ef1680104423ed35937a95a74f090096bf15997c60cb17d04e6c5d1d3333e40a4d0cc0a6a30f065430a492e6abde2a7aac0f3228147d3cac2c861c94e9072dbcf0ac828a61d000016a823f,
  0x4044d746848020011212cd4e73a4cd03948c774528f3636b583631848934b72008303c1fe05746e264dd10843c9602089dc4f5bc5edb7d8975f30701660755ed870a9e8103a9c7f38897b21bb5aa91058b5d34cdbbe314d51d72f00666c8833b61490ef1790006775d6a60f94bad7d69132317960739016620a7ce892ef113181960350decef607e190c1f954086bf07747ae473e77c19bd70f0f1e45010a124b050873d40c12884e4e4d11cea643464a42457cb3ac421a72b0a5f7650ad16cf42cc22f06d547dcb753c0de546b5db6e6955ba576c5032687dc84754066b09b092408d8edc08b4f5872e402850212e00df53926c4db3c0e856c2068580a4c50f9743dd87242c49f260d088152817e23e69b476125a863599d7d349879f6989a4322107f22551bd579d21182d147b64a0421116543b10e2149784193d243d48fc7df0a3120ed3c453b0c542c257df1f7487305e847407e077872f1b1d3ca41040274f41215de8b0a818a262ed9256615fff255426f35e1daf6665b53558d9de00a0e7e44c5cdf43dd9210a3901b2b3045c01755dc37ac38b826de0d3de505a63955056e2dc492bd0faf7529f5a2958e70016c59c8421943507e08e84455a14fa937b21f14730fa53a92aa983a370d5f73d703700bc97b15ad193670c90150c2023f73796ea554cfff32360801ab0de737c98464810cf31ab0c52364d1297720ea214841ec4c9402982f5bfd77402616bb0cf20c9c3d753c53fa1d30d2707a82f84995bb56389c4a0acdfea490882346d804047e464e12f844753d9e5d3f1070538c90f676400ab7b2dd0a09a1f924114f4f257484b3770fbc52e4c530785b380d75a734188c11320de2a3e606df43c837d2dcc51a45b187c7215dfc6f2902e37a9bce17309a03480c60047487304e9558249909209cc5b405c00f944b15a67aa9ae7350601b11d462828dc4f92e79f19333d2788224ff5072581c82e5ea94f251f879398e8360812842fc9825524c2f5e3590480ccca64cd5c5e05ddc7e51fc18e443e131610c89848d84633e84bb37b249e973dd6a37a717c404c9f0f65d17334a1515a546953e34692840bc89483e312445d1df8c20706ee4be00373f552275290b357a79a8b62e525e649c46f41452cc2be477020b15ab3f0415f068d2fe3d1954e32bcf740f8d31f27d4000590cc3b,
  0x13446f54340320039752d5b0f64cdd863c990af316ca7e33406d26b7cf0642e070363ad3f972bc9682c558896f85a39599468b647d3472249db13e993182c98dd52299bf31a804064c620553084fe781a14805fc5fab44c562b4808640838ca5a1d54ea262dd20007612fc7474a100e1c411539cf592f6c9436d14dbe6945dde370c71b7980f2a73f013c46509577db8125118cbc73ccc33c604818a75a14b14078bab3e1da8c52d132234958e834bdf357cec77a42bc42a3bc9bbe260447c483573875d5f8268ed5fa0ae90232248daa3e6c018011433b6c6dce31da86940fa9b904ac507a84a0dbf32d5cfa0371dc64645b5e31e886f5d7822884c518e83ec01406a55ab2caa0aa4d70d354a596fa14f5b378100463574c8de03d5dd7392993718d599b456117341ec70270eda993ba9a5113dc83742145e9464dcd735612fe2f8d8132fa1a5f4acc9666ea847d0d98a3337c84090ca162e6ac928c1748a6b7a597b482c16578120b135ae5c81618c2063cc01e740b90fa66d8f6544a5fc9758843a476a0b7650172660108b57e2e07023b4cd621b832e33b0e792ce9b391778ab748f13ec73c858547e5504523593d382949f0f9c91907147a11938f416c193024494894085815b2194ef155d92d270c575d187d6c722a0aab04943b8138d8d9457e0c91eb836761f97846d0df0311b9fa240584e43cdc42047f975813b60ff8051001593598d287462d24a44933abd9433ebd44e2830f7764d892379fd9960aacaf175c46290cf039b34cd94b052daf078301573d14d3d1ce462e7bf59442fa08206e405c35db41eb61597fe03e513034e0615524cba960b833680b18736b153bf4ab5ea0424c0774acdb0303894a8789417430fd00f8068e461a302a136548a972b432b43307a95aa1fba25596de61c4d0a7490b8a30ec9b06420187159d91d74f1bbb0c314dd1dc47e165a97c221ec2a82d49c6e26c5ac36441a0335f50c67e1d7c483508e33cc5aa74584f897c2c7a918fcea37d5ca222e3d5251d593117344af768b990c8215c2152d862b263896245dcdfe37d432830e1fea7fc08690db9bf48009daa84318072bd8f4d22fd32c6075df36da05c721f1b8a35e49c346b1e6b2a64d1d778e0ab370211581b45f403b57b73fd173729780e700d965f23adc6a777501e802c4c169b40008115ac6,
  0xb9931e8b4b382e0771c8411f4178ac71030ba655dcb885e304e831160451eccbda4c6cdf34d1c6370edc7db643147d45a05af5570f2439cce9403610ee7998d0417f212c57a529623a08493608b645d515bf1b354fb782896e83bc09665ec9b247c81d352fdae7063dc637e880e97038b7a4321a4028ac0d92fecec34deca1f79b89e06d640977c517a362ca1176155b8735120055f54b8336812b670d1b8433d4b7e26d848b81514e56195c5e813995769fc83a3a8447341dcbc01c34a1e7a0117813045ae40f930520d142225fa104634127c2a5cb262ab1cdf7decc16405208b18c42884d09d375198cb668395a84b201fd4b6170318557051dde10c30a9bf37efdd8b82088897d68af684f4502301da443b74ad34f29c602bb15b67bf5a6460bc62f44d0c9f67f89d91630a8f55e0d1669885771e20ece4e2c48a09d5f2512997c009440783d71a814bac4915b5cc205cb576042f13e902296a659a470935a09465fbd1f84701ac82fe420104e89d70fd0b262ef5b3a12aca8507282152e2c3e5111836f0cb1cb1051180b0120d05035d1337aa5bed37f9d2c4eec27f69849375f01d0c12a00f4273465968d1f5e09d041d39b91b819a20532c253fb36e074377b4c7102786c42580b6b25dce56496c4bc47649cd26f8acd6e51b182b8c4173c959c419f1a282480d806378a17717dab64c4d51d6e4c73f61886c8728caa3007dd2e3551fea0e9d71538c07e804800ea2d015ad622082a7ca0c0218c88ec2d207e05f4cf911431ef07019a2a51f177d3e4df2b80957b979c957a1b3c0e069a049758d0c585aec70e5a758bd79943e50f097b818b8e052a1042e0c208ae7fc5e4d7d2df9d63c948761f510b12d8c831e5c1aa3f9405f14798375fce090017c2c74a616971fd0c425854b460fe5a0b5750ba4762964c50e49784b98bd5565cb2b31489216ab56a51fdce4623e47191bb57221ddde365c349274b78d323a85bb77891b59134a0860a95ab86e0443c6ff032716e51473de54f00340bf37ce5f31527152f15604081479ca46e4dfe102792fe10f1701777973f7c118b072850d24b8deee056837742c53ca38f9ce17b791cb3ae856755e15f530c83594fd08857de4fd06221f38012cbd11fa1ee70bc8a38471dbee27345a52ba08f203b484f64ddb3b7efd1f8724d41030880005018464,
  0x17d927f5d82780d1ab5b6c7385d0c5ff43146b628ec9ef4480b712461bc74a7ddbc3acc8216eec7447cbdc6c4a907cc02c524c07445dd4f88dce3bc20a22cb48b156cd9a3136cb254329b0135e95b76b8053d03d9e4901f03173dbda233188eff41f50414bc13c65ae15284b7143f31f9acc57184f2290532242ac58a4d7c38656519c36fdccd155a1dd86dd8aeb763deb83d1c5e83e0c0ee4195a2a20a5fe869518375095d1364658a53c6c170433101b0241e1f3105cdd2ee5caf4ed10694bc8eeb83796e56715b0a25cd40a84f922c8048fa635c04ea79f09ed114d8a8829d74b71fceae2ee1a68709065c442535a03d8eeb1fe5ad5324d4722a1816d4a0d072274d9fc20fc1c525c177b445977035687852c29dcc09c928204a505d65806b0839068682e4694020c2d578095457e3db752b94e897e0523f6d89e9407cdb3d1448dcc13dd06d71dc922000cf3051097111454fa117216d1414521c1128b796f5da8e63edcb85e407aa19e59322fe4e232055aa7122d7be3674827683c8643fa45d654c89aa4a353606fdd1f97d65acb7a65a875f895667a1cf1c5d94ca2098e1376b7cb2a2dd980f4965b3074e45b017f9efb38961034020cec6ca9f0c0fe19d77235612469858630a9d9e67218c26a3c434746c7522d5c16e1e24de04ab81d42fdded72a1562e065970315c93fa40e55ae3761c9c0e751ce32c9a2a605c48b00300355161bd60d7581083be1122c7809c74258b85e10a3f83c9af716286d04c89db906106b41eeda6264c5c8c6dcdf0b31b05445a653b72e3888b4461284455879b4018c1f24c1eef7004de17a003b773688a6195c7ac675476e237dc8f0a3d93d2d71fa617b039845f60dd2ee4d326a31dd0258c4e114fc69818705805c8dfa831f5bc5266433e7d7c6f2643d0ff4d1924054e04de705d7d85cecdca2de082101a4dd443912cc7fed8768145e8a235c57873d96876e2124a84417ea3f994cc768903c6fa602e1e056ee7348cc45368eca242913e2f850d75ab9027213c20b498a12613b10554d9203f1d517ba6234de73bc19bd7175c5043dca0f4348c9812c91c043994982718ec067512fa4d002586a48d6f75884d23679e865f3490374708a480014d6604d5968474e76530613b408a01d530082b01a524902b435972e0d451b0559d34a081b1e38000636002f,
  0x151c3b785617d8d3db0c5145e66d42347b860a463eccd1242daf3638dd5206c070175fc94f845956c72ae13d7bf40495e3090e69ca089090511b22c5e546dd9a9d4154c667f2103b4f191db3530c3c7c20ddd495e05e3aed43733e0980305d54e28b16b7589884267c9f1159b8da770842203a78b1e4130f9141c4a3f1aecafb732cfd080d51727001ab557d82d627e61053014f61377d561522e08f6edd5b93ea97df576821c5e2923f4468c847c58e5e63e524f2c6922e6d5ce1a1f24aa0101dd0f1c64ef831ea08f3411fc36f8c56613a4c576804d2c2e7de1001882b006220420ab163e5b1125c47581685158cac6bb517174047602b14cf361f44392b61e8d572cd2308407f27041e984d002f0082cafb70380e2750c7866aad6f82b3193c21413943059c7f4418aa94feda9a42f61036579401148184957c0071260487d634803948bc34f18702996e11bd14d4977641cc9170ef43f35c09a634630192803497714020a00a20d5764a0475629186d67319f18000f86165474815d17fa0929e71437cf9d3b64eb4416485175f10091d49f495aa8a0136386415d55f4581448840c64f045e7c125072c12d12d59f43e6206112b1959173109a7868c3d5744bad2e881b329f1b6c5b588bf2b783b85d080af46d828645e1a964e3d8b226096ef7af85a82e589628468d0b7ef845c7cc4978078dcf526553b711d1df6146d14256b8f6c4cc4e0b3b3dbb22b08be049f85e36fc8ad162b9e970a2c70119d4ed41a34f721150a940a19b2f4acdd312ec910e43f4f064441fe15578fac5fc84502015b9f83288a862c97d052f17ce5c155a3252572d5f2d6454dc52ed6ce93dc1ae8515744010970806ab574cc062aac67329051c13f859966a28b5a6be18311ded7c5164dbf18075489649d859299502d4b95d0e7a20d31304459b179cad625720193af56385d09e7a06c14600e582900e7845533e045f7c799d67dc1a613359bba1bcc3855144c0326b81a35cc078028543202cec60912908a25f0830e5fed679422021a2a09280396430a7c886a34c956dc8145f0e3cc821042cdf4e225c44f37fd386734854809140e0810429a203c6d256f93e283e19e30e9cb4463e9da97398c76651022879e020946320c6104dfb403516ff152cd9e5a9ce132ef876a37ec69a425077f4314fd817300007c3c47d,
  0xb6f648d12a5bb5652688593043c866641b54f375296b77d29d6c68a97083da117a34259a00df18040dd1c392d1103108e0310139ce4f637cac11984f9a768968b3388f3f28c06b1618139c1a7c19e10040d81aa87927474bae47d59692299a0e70b90ab14f4a8f520168e24f14225e655da7d7088115c49265e186464921c1250202355ba85be7cf524101d5b23574494442c52da80fd12375798bc1b8479e83609a72889ad268b99482e642a54ef1ac84851d69161968423f85d4063cee47d4d47330f13f982817763f0d2606325d851579409611d61878b995506c9e407ac8ede08816463cdd77a2b417ca0a698ac1dc105c422051e80d9b7d69a5df93b8032023a474952a07a4836c0371e1d5cb75f1d7a266132a800c1131fd0ab557a80d66c206af2d04b7b047d2451bb5ca855c43ad110c7731595756004d296024976444a534427f86513cd4fed54ad5b9434c1b079e110a6a1cccc78b0f117038a1f5538b0f147d6352db1691733414079b1cea4695771049807a32f1b4c5ce5336510c61e0bb87d75e81c6d19b55a45760cd115f00b3137422651a5896416800448d4abc1d0c7df399c05a49d1e3832f02724299ff480a45db5ce54a05ce116760403fa381c30c16247204451eb35cf17843af1d3064615ea5165da03f80153445cb9e1d31e6175502a461f87f902283ba735d75b5a747e550acd712aa91ff83c13551f5cef901956d64fc211362d1154836212a2c54ce403c98dc79700040f91c4a365066948055625539400725036e6ac8e7a52d97cc7b15a0917f9a8371506112c395d7593d4a62624f235939bcb06cdf6684e9bea7a14aec1365046634481d183d35029ec11510ecc2c0101c2947a20da1400e2a1dde0bd449563b2b607667b99aa53a0147431d18ef4ffdce13d753bd0910e1e46311e2336da553cacacc348cfd461ed701480def0307d8fe30e597f25d094f353d53636e20a54ecdd013d411b602aa0ee80a5abd788dfca279569f0a31bf71594a5c616d16a77bd3dd70d8d465b25ba65ccdd6460f1ab5400841a55ac81c48356bf2fe5b5807e8ad830cdcd37b9498e00d8916752cf1538f41df0e7ca5e1d6c19010f95d38410229464920133340a12fc9512794cde464c0c2168eda2e071935380d8ebe4dc8f02828905755e596b34b171b0b2ca1110740007ced47b,
  0x5f50d6d2bf5d11dd87ca19c03f204b96b49c1a657133e11d81511c0c2a44cc175179c18cd44e57155e90b5e0bb8b7b1f007f4110594815988517c955b378e17ac16d16a005b55042159aa65d3d36d275590c84bd46c2c1cf591c0d06154f4dbf53b8ee65c01a9836b5b5133355ed141162e7f6447468acaf03a0103567d4def5e1d6e33e25b390cfc82083402315c756e14e6debd3eddef90a6d1cb1c40f125294cb05729e741aa20fe63fc71330c8d487f59fff59e58e10579d835cace8b35f5c936e501742bcdf635301c7d6ed96b47d7deb14d1dc303071a8e67716865a7957d74ba0431cf199c472c073194c24846291af52edf9a1efc4ca4015dbe6e9c8924e8096a6310bcb19f4b6738ada8c650df9410981a0700d5657a90e528028515513c1eb237d0f24f989b82c3cd031ea0c115cdc2d314f80d715a80dc73402d5062d2f95d2d44b7bc8a0b72a56675f2c5df3eb07f26e0de3a6824b787d240c016c450166d9a1307f5b694c9ccb55ab16082251d285dadf9a30c156a4e2992e594088155dd55e765c3fb23ac11163ccced6cf8ffd6bb552b65d5376124c891095056f42c91a333917981218cc35f61b8c45391a327d154e70853913334d4c7389e8f037daec3701f2d20dc6675f707997d30e7e3b640c442dd56748d4fc146111f5635c1a66f6a0076b15cf0775d58c4fcd4c41f69e256ef4a4a8375a0044608435f498607f8c54a144876e0da8f52166dba784b1d4c03899530e9458c82a005c0baccb05b9c59f3175b34383dc9e6871c10705826f2408f20845512f3dc06d65f55cd60dd97db335d6712b34a98535402a45b02442be51db19c60d31328cd32fe8daf58351681c1d88541f1b67059a03a25d41af800106c461a121433208571352132dd10f275b9118847ca32031da4d7029e453cc1ee3837d6311cbd7fc32d87ac53d1f6600c442e0091a5f52aa0263544e844eddaf866b0042348c73855bda9856a15356ee5e912b0906237588b82bd53eb301c8a903f185b3a103bf22a57e45f4e0c684bc32727c00d706ea13768a19dd2bdd1a71b9c73c3591dea7c495895d785334099fd74d090ba7db444850f1e6a4b50f457d792f452220fa094d4181ab900b0b9ce994b2c9f152d175b766c1e17770736817855d4169371535d9742319a7f800841709e477d0ea800052e8f62]
private def topCoeffPage1 : Array ℕ := #[
  0x5407c10c06137c64c160c3a91705aa674583472a89498832a08543a8277137c02222bc0125d0deaa07fc7fd67b5a9f78e46be2c30de462b5dd34d3ca832b6502d19c11d5291c5ce4bac92b6ba816062f5e88515d8df44de1071fe94e961f889456a567b427d67c0185c5e0f15f5f402c94660b0d9b76f5252652da467f88e9149888b22e08b72001e0302b3921c27809170d01ff9093907860d1ae046e177e7dc180211f962321f114d112d3592e1d14a19ac83518c17944f852ab39b5f1c80582a133b598b7f4cc5461b578b19d98ed6b460031e5503945ccdc44a753dc68756b27788a762d481697d599043051f5e6728c1c6b156f6369d7740b508564e344f73875fa915e052c4724fde5ee1dc37b34d9a0cc14ad51714bd2f35fd0052536b476d47e5d4c3b0776dd8e7e3478619588d912f9fca818504e3e284a3312c2293a05dee50b90a522398ce53edd0d30515d166d9bd13c556038021bee36e94772564cd6032d0aa36f59646c9557b3c246b32d596d377e1d16749d12f600c11e128cd7e113c7e222307cd34343b50e54fc32745dbe07cc78603fdc9630bcaef4a1e0d2769169e24a429277e57af3dd929d0fd0bb56445a1a1984586071c1ed17a0173105c8ea5c59ac54ec02f742f17291408a67009d0616f5db28135811048655c76d89f063f955d37d189e431c4f1f6db430a0e6d42f38edb1120305b451551d32c8e080213ca680e5474613d178a2cedc9a77853e02bda0651325cfd83796b94b4d51e1274ed43e0e04a61193b00a859c16ba4ed10a6024c3f1040538c0e3e35a8cf183a91526459fe47605e2c1ca8d5b3f3ce3062a0d803eed8fa4ffdc692c84e94314cd144bec6fb7c71cff70e0caf2b703985931a9711e8c1f2bac93965a993b11c1ad63aaa011423a0370a7930018120dd8330c4573a04f02dd06558211df814847a77a6c4e67af9b065f587af31dced337fd0f957fde048291c1e84a0564310d5f71b1010073542720311b2f4f71b8e5bc8f83235856758500d0406d33e3661ea357250f812517370b5c76e2fec9e61da44ac5cd48c064e823919d51e824d515d5e9c44408096d96b0439c47102ce47f1877158544852721212971a286ba1e2369f188f3e4988d435c4225bb41432fa94920965f1a6e11a823359d2775883284b249066bec59b2c040002d25998,
  0x1dd0635ce825bec9bf0aecef06e006f32b840912c45699442c5f926881fa0e3145936ac3023ee92cd089ce245a85b555fad04283bcee93ee014481a9dd75d25a5749dcf181180a0c4c88e3276ec6a036b60be65d152225ac94905495743268f7b40c8ad83fc40d13bd9f9645c0c297dac6607c79b640d3cd25699ce3209615715ce46215ddce05572cf4e14c586045dd4e26bf5b7c8388145774cea134998540f96033807dafa6de1e381565397481855677e8c25390d59f6e8e003306830805ed8192b140902b3dfaf7e784f27fa146c56b202214cd20a1c3a0ff1eddc4c43f51575935b62508855e4f58a0b2a195360274991704490a13b18cc40ad87010dd83a071483029951d81a005af552806e3a80d2504ec36a7c080d903483ab318c38630f00b66dac27e3b4c33773ae0887fd50dd23cde4b17307f7462d32e23b8917045cc736e1c1bb4d9611314b954c410612b6ba104b157d27953312bd1da58ce3c114065d6dadf5954932505018420fca374fc837953a9e00730dcc4010a0c37ab956354320297c8443c5a920a1744011d803836511e41af5e80d43446875c45b9430300cd6a50d4bbe510608860e56c0635513e32c03a17f44cb23824cb229c8fcc24f9bcb34c5537052118609b9ba26cbc19047c4a9e11594a41104dd87f45fff2c40dda09b01284a0441c4b050631519dac77fd9174238d3457fcb582fa97041c7e0290ab507513fc9551ee9ccc2ffc27d82d06f428d95f14a64af464d87936a15ee252fde7f16fc18e0bf00fa1dc008d50fc10507f0bad1c5405d765900a275939012ad4c04070abf36d92fe0a6cfdb4c5d0b880b10d16c0868d16498eb315c3f447915a25b24dc610041e40110cd02a75cc51ddc1853f988615901602464212a61bc2f960102368471a762eb0aa06d1df564e253e12014ebe054d9a21e659aa14be0e7667c47f5f0818f7fadcdb4390b091a5952333093385f6208d23f18af3acce1d447c4ae2e361221d2514930357846569c36358089e1199fb065c877323e00d824e45494a4cbc83c003fd390539769d947e6070b0f6afd64965192a44e59ca07490ab03d7d1dc18e5d3444c960a18110a14ab912b3aed1672db0fa878e9c3d7ffd89a83f5b7173d5c4410f01345be9d9842d436f7eeddbd0b654e445ec0de17b4fa646017ec45680005e84125,
  0x20e80b593841ca88873e18e2709549c4427da2214a4fb03964f1c4914412044075757a1ac0164c9834944552266d02f0ea129a45f859d55d13fe44858f87f5c2f87ae03e9753c9053d19e136db403f356e0fc392c3df5dc1de7176942e51320004fe089254d8da061d126e7e611571da8b593730d2f0264fef5ddc72d43b8cc50b552fb3a44ac434493ea2b0dc697c4526a14d11780855bca69794f26d2cdeb32bd028549db5c1c24e94622ca5958b0f4b0f8808d7b655e53de5eb469a00a80368c45096c0de2c097ea84d146226edd5e74a96f678e8e3f60cc64560a9ac823156c90ffdcf23e14b013f2451d55c10da57bdd24171946614283d265f46b38254b606c387738348ceb01a929f816c4364c91a3d2ff1dac7a350aa22c99a958e047b2c0959e2c193d45c15dff318867a47d5aa503306887875c4318208573f94d5d090ccd137c83d5754d37a45fc29c0d44bcc0d14d9115b031a2fad23a4d45e6a15ad37940cc16477f9ed81c05a473e88fcd71b0be400d010227ac1c90800fc434d183744114483a28054776567d2e9d04659c44a15f58152195c0ee21acf2d389c1f905d4cb40c413924ac4ada1af5c420d3150a1ac98fe40909156ad8d1f16a490b47e105718692744d69a5d193c3f603f08e4784062314aca5936ecbe7674581441a5a44164139a1f11345375000e27f001745e0ec334e04437d9209f66581ba423d4857a5d23d39c5fe07891a05027849b7bb0ce00e0468a64a8cb111d859c3921f402318fbe3900d2b26e1adf7f521110abda6e2eac51136b5996516135609a943866f9125264c3ad0895b202bc07bb5c4cfc05b940e757a9c7a149e08e4005780185812a19fdc3b10bdbcc4564cdc4a0401e25f5a321615ff707ed68a7d8c5af68405e50cfc9b549d04b9727997401e1b6e3ece064083cf43280deec4b60aea1f5126138508fb84c04b35445464036992c7e187d41169ee10f886b473fc84e4b15c3507344d5726138011519f9156cebe0360e9061260d035c8c2578a46a4715de5834a5a5c7c84d6e3f94f500c28eec67054ff81ac38a29391b729802b6600de8d0b502dd0862071178d8420345f3467bd7dc04b911d6215bda65f15b37a8c50a6e8c4524e99a745c2c3a3076e0556e117de4c7db877d79c95253496d65005234e4212a13d20e011b0000022c5d9]
private def topCoeffPages : Array (Array ℕ) := #[topCoeffPage0,topCoeffPage1]
private def topCoeff (i : ℕ) : ℕ := ((topCoeffPages[i/8]?).getD #[])[i%8]?.getD 0
private def leadingRowsAt (index : ℕ) : Prop := rowOK data.radix 8513 494 484 (data.digit (topCoeff index)) data.ordinaryWide (oneAt (473+index))=true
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
private theorem leadingRowsFrom10 : RowRange leadingRowsAt 10 1 := by
  unfold RowRange leadingRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem leadingRows (i : Fin 11) : rowOK data.radix 8513 494 484 (data.digit (topCoeff i.val)) data.ordinaryWide (oneAt (473+i.val))=true := by
  simpa only [leadingRowsAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append leadingRowsFrom0 leadingRowsFrom2) (rowRange_append leadingRowsFrom4 leadingRowsFrom6)) (rowRange_append leadingRowsFrom8 leadingRowsFrom10)) i)
private def coefficientRows : Matrix (Fin 11) (Fin 494) (ZMod 8513) :=
  fun i d => data.digit (topCoeff i.val) d.val
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ordinaryInjective :
    Function.Injective (ordinary (25 : ZMod 8513) data.color data.normal 44).mulVec := by
  let x := fun d : Fin 494 => ((25 : ZMod 8513)^data.color d)⁻¹
  have phases (i j : ℕ) : (((25 : ZMod 8513)^(i*j))⁻¹)=(((25 : ZMod 8513)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (25 : ZMod 8513) data.color data.normal 44=
      Friedland430Leading.samples x data.normal 44 := by
    ext d tl
    change ((25 : ZMod 8513)^(tl.1.val*data.color d))⁻¹ * _ = ((25 ^ data.color d : ZMod 8513)⁻¹)^tl.1.val * _
    rw [phases]
  rw [shape]
  apply Friedland430Leading.from_last x data.normal 44 coefficientRows
  intro i t j
  let u : Fin 44 × Fin 11 := (t,j)
  have eq := row_sound light.room (data.digit (topCoeff i.val)) _ _ (data.scalarRow 0)
    (fun d => data.digit_le _ d.val) (fun d v => data.row_le _ d.val v.val)
    prep (leadingRows i) ⟨flat u,flat_lt u⟩
  have slot : 473+i.val=flat u ↔ t.val+1=44 ∧ i=j := by
    change 473+i.val=t.val*11+j.val ↔ _
    constructor
    · intro ht
      exact ⟨by omega, Fin.ext (by omega)⟩
    · rintro ⟨ht,rfl⟩
      omega
  change (∑ d,coefficientRows i d * Friedland430Leading.samples x data.normal 44 d u)=_
  simpa only [coefficientRows,Friedland430Leading.samples,Matrix.of_apply,x,
    data.row_cast 25 rootChecks.2 rootChecks.1,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq
private def packet5x4CoeffsPage0 : Array ℕ := #[
  0x0,
  0x80ec71a62499402289e521229c5545b04d61258b8e046db15451d1a91f445710638ac47f7859235a11665ec044c70c9c8002b8536687991b3b61c513b76093014cc4e84f57997da04d63a45712,
  0x3d55d8a71f9e551f682c226812514c3cf656f1591943e4bbd60a9404160c1da1eb955a227c1a200c0a1053bc8be0249a6505b8859532d2b63d884d339110040bbce8e1e31f892eb1e066bf1daf,
  0x4fd13ba34c07e47e858d25fa9f9d36555207e400654e409d51db82130bcd1a13dd09c07da9cc125b072d14a9eba82046bd0a902097da9d350ae559c7650f3946d171f83302945f8155609205c1,
  0x63b475049909da0c6906e72e08390104de3058d8fc452d09c82ea09e0238d424be9d9b7f116de1e2006473e86c85f500a26f80a421c784b53d91979366852502e8ae9554590c5134e094858acd,
  0x15e1a0748bc7665a8d21b483142d1fdcafb72f0341057899d2e7e09b49f874b1990e010825d2a4258335071490c6a9987a7190a2533f4a756f1576a49e8c9004660cb31245483da85da398078f,
  0x2f60a231364fa05f95d8b1730af06a58b04456c85b5688160052908c1a456437ef5f768469a931d7416b3e9d44114158d878b83915ae989038f513d04ecd736e2c9f08048f966b845dc3681bca,
  0x6078829668dee77c0000167711fa6140a1f28982f366d610723683b76a38e970611dd36e10b337f18f26709deb809ad9925f01a1a7b398681a58b2c7ca89354e85f8777c503802c9c898475aea]
private def packet5x4CoeffsPage1 : Array ℕ := #[
  0x3c1941c01c932e73d0eb2164596c69446c740c4af358e90182c5c34c2f1dd7b4e7d66a1e1ce2411cd0ab5050cbe0e7535a49c496c4c088ad6a18a74197126c628457666d5b4e043535c02e194f,
  0x577e079568875760a9a9b1f012f070d80e712de0cd65c00c2324424764d8a930ea9ee466e4e5b7864f635566058840d62a717c6636818c31334d68a3f102a055a455429a9986493c52b2d59f55,
  0x0,
  0x519ddd0179d75c3d385ce01f8dc32689d9b3218ee964d036e58e82184c9c27f29713eb3d9c76d0b91ff45c6d850553550a62ec18b2aecc106fcd9bc7394dc05bfc98d6ac0f78793112c7790e52,
  0x717c97575d57c5054482e747916d051905a3f0411582895cd30b060142e9d5764b61187fa210347b8d657f25d9533a8dec7c21b5b40d93904774f8f21183cd27112c676860f47ae1465149dcec,
  0x2d9c0e2411d1594754d472d81cc017c46920ac422945bca7b3f08cb31f94ba580fc9480d01a22694014f7f69cb0188547a220c6ed0f89e377de58a92a752f63248cee4eb5dea47550dd60c4bdd,
  0x6face3a56b560c3da06d345305b97b6c3ef729418684015d44488d876448494284187a01905df6d443b72119ee03e1592a824df607e94d9a71bdaf760dd5316368c8b7c8c07c82504fd1860f0e,
  0x51113b2377d6074749a29259d4618061f4013b0b076b905f44ecc4547a48c522bb043c74e012e638812953ad6401d4caaf3784e331fa86450e05e808279c4115f126c563c12c1bd0f3364f5fb9]
private def packet5x4CoeffsPage2 : Array ℕ := #[
  0x324a09f08ddeb2453425d0e9d6053d9817b0678185758d7772cdc6327ed957b0e6854d684dd24334cd31353dc153578ee0464c9c87d4d55b059460782dd924160dc433b2968680600a729856fc,
  0x8bdb5c0e0cb1041dc1ba4d6ca1f7ce5fd830317de66a4fe97d38d8504689ca0a783b12870fa3309937882c178a379138d55f4ad71209cf7810c04e564c75b09a07566368550483c5fb0ab1ddc,
  0x2a309c77e1170105208c45d757ac69f9101414d5cc208d1c9043cc336f49d54105168056b50bd0190c1c648a03d67a91b52de41e50585d2371245a60bb9bfc482856524603b55c3de504bfd874,
  0x82e194a771d8451dac7e00909c37816474503852a147d557b34d5816230d64a76adeea22b0ab60e7cbd917b437b7c811b01734d3f64e17f31be12b743ad1f1073c4fc6118a1e40c55d036a1d04,
  0x0,
  0x80c912342651864f286374570feb3fa163841619de4da8aa736c1b337db4aeb40086e010801b141b149b37519792f6437641bd91f21d4a632171f4512e168175fc47d7868d953728f6f3efc2ee,
  0x60855ea6d540fd08aca403a709b30ef52424430ad84bf57d02b0e09a3d8d3a6348c5a7428d21a08960135f481c42af8ef958e09fc5801fe15678e2a3d79cc042148e482a1dcb838452f7309cd8,
  0x5bd46b9663c2827cdcb434eac41506c041f81c94947a9cccc46dc97b20d011476cd87300f1d7b16bd3d8347533984382ff3c79a4a49e1a6f019958a7a914412a111b046610b22639d47401c8bf]
private def packet5x4CoeffsPage3 : Array ℕ := #[
  0x38a40127e3999d7a99b120028593128d26b12c5093207850b734814e29395fa2b021315ca41b36f1d79256058366825386053de4b1b8d39514f1bcd27f88673cf49d12850eab83095636448e81,
  0x2c2c095679cfd82c043ea3c18197553093230bd4852ac00a975957703c7ce3a57f20ff6e101f35e2010e63d12f97a5de89511def3712828a5f412a750d5eac25181c90c58a7618e4d50160c980,
  0x6f5862482b169e205cafc4b35d3a68d169a12893016c6153e03cdf572310c7e1b503c6387985b52516834bcc5a61a4807769b5ec91a19d2104617aa6f9d1dd6440bd74fb08d07268644384099e,
  0x3a9467d61f994019c4a5b74c5c7040e0fad238165f4f850b122b9efb142e03d45018466c2405b1fd9b1e6c21e345d30aa934a9b89246d13a17bc0282218d5b27e07620de94be820991b50b8b94,
  0x9b428007653335db0acf7aacab76235e97364e073330ccb92a91d28489c8081854349049034f0add1fd8501597383d051788deea0abdede07586ac329814d4ffd6562571044575ceb631c16f1,
  0x486a1305f790eb4789046719e0a5632158d6fa460340156bc3f7d6f32111de72ce5e27341ce587eb88370488fb143f060802ae01d41a862247393b067d4ed77f7cb362cb17b4199debb57152e5,
  0x0,
  0x5cc80746ba018a04389b75f382614b854a30701045449d75667a060d20ad2285261cf6776175a05b0a6d68d440e52e556e65a5e26628d45b2bb8e0d489c0535e5de0106cd51c398c4b9128c0da]
private def packet5x4CoeffsPage4 : Array ℕ := #[
  0x324441e29e13c110f433450699af4fa51ce5fe4a0e80e1b232c45ecb70a98614a412f472fdeae76719df21d941b6088afb3e7cf745b78c4b61245b1342466f30620f810e5f2c6690c421cb9574,
  0x5d9c4e748788ca73c165223b1a9772500f44fec33b424980e26fd6ba84c17807479add6efdb900e720db72182500fd5600497073d06c12ed5c94b0f1ca5a553cd570d30619360e90b6a790036c,
  0x667833b1e906d7772e0171e100cd2930590671d7a667cc1b722f449d0365dcf2e2c7524e81e3961a981e5af4cef6509214079407a2625d5946617de806d4573f81bdb6e6927405898435768d2b,
  0x7870b1d483cb7f1388ebc0528efe486c8e00cd03c149e0f555060c74839973d01ed8c9662cd465af8c04001177d6b2d06861e0a3416401b56bf0db73a54837247c40663b94232d0c1244bb4717,
  0x45bddb07581b0b78105443310d3a1368e3b38d08346280ee451d08f70d5dada57a4810185401828fd9570d1dc390431c4f22acdda1888f4261b10045044fdb1d44c8013c1c2265b1e113ac1d40,
  0x2c28c534245c385088c3e58647624bb8eeb0f48afd38685d00f7dfbb6e7167a6a7535666585a74de5f1e4b72136798d84d3bac7ee0011d66332d4c84214f305bf4c091bad3db0c6511d3f85e18,
  0x1d485682bcd52c4a4052c409911253cd63520307cf7af0bab38bd0da2ff033a5eb8d913eccc7e7ea974f21bc3153839c3d2145a1a54f83d0417d55c68d50342581cda250020955a5b7f5354a41,
  0x6cf01f95ed96ec59b606d53bd0ad50c12e484fc9115071dbe32714381b2811e03589c543dd59c77b9fbf2964d0346fcf726600f3681109686678cc03454c5b4fb04a808b43c7215d9f854f405b]
private def packet5x4CoeffsPage5 : Array ℕ := #[
  0x0,
  0x5ec57614771d40014081d413135527850d97db213a68385116fb517575d491c195582602094c132755bd27e8d184404bf81fade1615a83430dd5c1251b0f121321ddd411dd6127547d74d45258,
  0x29f50182301fe654305fa6dd4d23056c9597dc13255415a8d104cdbb273e05910a00a00a6cf9008c9fc460ec9fd3b78c621ae5acb00a60b02cf444a6cc94143919e695f50d32754c39a5f60a63,
  0x6ccfd927d8c7680d515f4cd11116468e8a55b09be70f961b462c8ea1414d88220a10f4a3ce113a9d7fd00f00a56ca612d426cf90548d6d95f19ea93509f6302b0ab665bcd7764d179536e4792,
  0x497579c32150a424f01790f0d8233e2da5278295c053a96ae46f15c17ae195b72d54d27915fde65ad30d672195b752088d0e55fa25b0d9a43fc4ba220ace5f279d8e6122012e536985a3ca9903,
  0x7ce9181637d246828163029897de49910c3588062028e80fe0bad62d48c45073d10dae448c5524aa42ad60917a7516548857f45b9160db0e265c4912d088763751b332fbd8b21460fcd7e653fa,
  0x5acdcd619583965cdd8dc2bbd83412fd96d1d0933e708dc8371f1ae540d101883b40506bec95a67e1c617d1dfd73a492013d4cb3e81f4a2d58b98e84de96a357b9b534ee0c4d20bcf9c46987ce,
  0x76513260d248e618390a87d885d67759d25299c0cf006c3ed2de005c03f42338314cd267bca163755ab6600527a56b4b8f1bc5878507ca3725bcb5f82400e147f8faf28edec52025f807e68d6e]
private def packet5x4CoeffsPage6 : Array ℕ := #[
  0x382c8070ce5f5e52a4de820d52251324472511d1cc17ae0d662d4925571d09a56910f65270f8806c49d5448dc2d7105a551e8cdd2701cb1a0fa56757bbd4970a2ddff490d96b705148c0525dea,
  0x2a716c7741cf675c8d50a7dfd16a31e51121cd09be1d656917ff546969181216bb02f10e192052fcdb1e04f9a9264d4e8d712d51c022e0e31f3830c786caa072892ce49c11e581dd5f73c6d70d]
private def packet5x4CoeffsPages : Array (Array ℕ) := #[packet5x4CoeffsPage0,packet5x4CoeffsPage1,packet5x4CoeffsPage2,packet5x4CoeffsPage3,packet5x4CoeffsPage4,packet5x4CoeffsPage5,packet5x4CoeffsPage6]
private def packet5x4Coeffs (i : ℕ) : ℕ := ((packet5x4CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x4InvPage0 : Array ℕ := #[
  0x11ca41941265badc4b12e020c72800004af961a19712656ebd7d92949db225e40004b0cfb67f48cac323c50d678854d29140007db42994b34c706c70cff81fd3ff43fc000625cc0524544eb5e59dc87985d914078000,
  0x15ab73647c9149403c0dd920d52d40004309c512c5ca1154e4bbd25054d605640007a01c3001996893d64ee24898e4304cc000842455072c85fa75b59072a9881749c000039b116c517831b70d557b5b041584968000,
  0x1c2f3e881b243e89fe571548b62ac00068989bd0715e7053fda383be5a1d506800058f95d00cc0ed205dcbd93ded46969d80001605f2c244cdff7580d8d062cde87b080007dd187a2ad9e7f2641e4476920d00cd8000,
  0x1bcf1cdd97a7d48da0407cd09594800036900ad6d0c2f745003125f098b44dac000095c22b6e3c0b837782b14cecac6161800041a0cd656340bc6268a3077186571eb000011b92a859e20957fedab206b14af0b0c000,
  0x1f842a582f82b29cbd67e984520500002ab0e962224d095fe43b38275ea7086c000424c3936988c8b7bc9df683313ef0ec000084d4c283e58fc01cb0741749891a689400034e0c6d60bc2ef1085af37d0cb774648000,
  0x1f282f2ca380610e5a83f92a70d980000c687f2172086e2fc805002e4821260400013f09fd53b826a6540c9464f86df496000081d1e956d5884a1de0df33858b332a800005b801bc0af1c607f08604775c1f77b44000,
  0x98f7808b5e0e30c2d7d1181e20bc000211ddb41cb023e0afcc9903e0399485c000059462e3f643844c012d61a001487ee40005e40eb2832cc057d456120a21a883c300003b388a91a94891036cf0647a094065a0000,
  0xe5c67905856fbc21d16e1cda1690000532989c821965a60bdb7d0551c35146c00001690542e5095e6ef46c01b7dd5584e800047f560910350305fed9b62c5d92c5cc80003614b0303547b715b1434033500478f0000]
private def packet5x4InvPage1 : Array ℕ := #[
  0x8ae55896ce000caea23298e048f0000589909b0d012392994a04594c7734df800007a02ef831130e504404e47141c73e180002aa986d69f13ac6df5f3f5da10ca33100004c19aca54c853e54055e77d4c5352c48000,
  0xfd80609bc75bb07ac76b90cf13a000014bc08e68ca0fe109d8e477593b94e980000e20fd80e4d62a0b8da1b3bd855a6e9c0007314add17f5c496805b17233598532f800051b93292b040892afc79b7c582cc44e0000,
  0xb9b1b3403f40d502039d4b752c00000119e0224facb817c69f34025827232e800010849a653d8dbd717cc357c0d4a81a100002571e586275ecd5d88d3f5f702ff091c0006751cd62180d3c795d86b7c98a463440000,
  0xd501048d784845fb80cc12e06a140008341cc860ed8540a64d0a621063e25a40007dc441a44ac5f16700f91233d060652400071a5c877b9da3165451a7749ccb82e4c0005e61a1303ddfd25fd1c427fd94e543e0000,
  0x1e791cc96d8516dfec0e89ff00260000663107777281b470017347074bb960b80005dfc378541105a6c2c3f14061e5f66b400036c80fa0be4ab7441476277a93165658000439c751120887658e0c556fbcd557d98000,
  0xf2103385777de151d6d34d36311c000423d40e7ad8c945d020fb64ed133611400007988f984e5dc44c51cdd2a4cb7f73f00004d7dd7423040ed745a00701cd99412c80007e48fed24c532664f96fd4d844104768000,
  0xefd343d4ee178ca0c11cd73811a8000353d93536c80563eda0712c95f7162400005df17eb1ca592683d499b6c60acc1b240006cc997a0b3cd780d84ebe5ec18ed842000004e0bd01aa19f71cd4588452d70b1940000,
  0x14c6ca1eb00ed18dc126d3eb53540006a64b216ded6ea4a15a3c39f94563cdc0005afcb6b75154fc12a0a2152b9cd44570000479cdf265dd8f22a4d1f963bc03769b00007a31d983219fd030f95cc7bac39f13a0000]
private def packet5x4InvPage2 : Array ℕ := #[
  0xe704d1c45d67aa0946225d9f0be000081c482d0189a69192002a39e8a8b4f100002434e34139c2082791d1d0c2421a636000076ade364d71785352dd461751f69132c0004e184828031d1b19386ff2fc060212f8000,
  0x194f6e340e96efd919496822a37b400013e5db71631f45176dc584e45495806c00084a0b097510d4e13c1af63c4211e71600003dcdfca20596198025e21604811733e40004de5a6a1ccd7120db9f6240edad24a00000,
  0x11a14c08da43b800e07609b395b180007eecc5f1b458ef68a1bbf7de0b6d2f6c0002fd93400f84b89490c38714bd2a80eb00007fb8580194172021b1d3140005a04a5c000473151734f978a0dad1a60891eb90790000,
  0x1e5c648d82f285c1481962057039000070a16e764f15d7171930c4e5196c6c480005b898c97a45ebb376d15121300c33a480005609b606679010643d4cd30b8ab808800003e60a9b80018015f38a1c1fb92fd640c000,
  0x11a1454c14a02250766301a4f3b7c00021c05c3414839237e572a0dd019b01fc00046714ce38e4aa706b1e743468dba1e8c0005c4def91f7c8571ce0d5205a9f5d33740007118223632464a32280296f6a0b42d2c000,
  0x3b45be42f26ab994e05fc1607ea00007e6081953f8e5814e54e1277960352140004840f9525957db53a1fd9060d5c9339000070081a4840c8533d2c2a74778b021dd400017f0db17bd884e58d4b761720f3a0040000,
  0x1d105de4f12541065a596405e15480006edcc0e83411f27b38f3e23e540e095000069c194239a20b93044bd03ffe12f0e040007e38d541f945802af0ffa6634361613000011cc8d309a483c487d434328d1b81ea0000,
  0x1cd03590c293dc0b110c5c05833f400019493566f91fc52f45d5c69441a958c40000ae9957796dd7a18f05d20520ba33c2000036851285b9df9b7f71a0e63b8dd501c8000503db237c014d67e802d061397f079e0000]
private def packet5x4InvPage3 : Array ℕ := #[
  0x13671eb44208055e115cdcfde45f80001128f3155a98bb002522b26d111a69ec00005c41b77ae07470dfd60f83e910d7b8800077eda8f22d856701c5f257d8d96c1cc0000561012b6c96128622592f176d5714fd4000,
  0x194b83f4b704a2830d3ce85f930d40000e6911839ec737172d7b3323842635700005e95a1d7d18bf4712dd7a2ad850927cc000526875e094537256920c1321d5513fa8000462db4b600958a338508c54582c302cc000,
  0x19744c54e5b6b90a9b2ce094e16880003589ca708e48c354f1edf66759cb03040005cb96fa4a5969d531c6b760b94fe634c0001d949fb1d1a12a61bdd3b12a93a432940006b80bdf26604301224ea15f2898d0cc4000,
  0xc243234eeb028537272d0ee60a8c0004e560d33fc974f6a58d011e51e3a7dd800020da1280d647f448d04ad0de98d0846400054653066fc17cc12c17ba3aa4d9b5b340004f40afe626850e5f2ca5e2110aa46488000,
  0xb6b19d8b66685843b6484cd858dc00017ecc9c696c66457f11712ad0a3d09100003310aeb029daa64880d96372419d1b4c0002efa1102d3835984f9a2279a0b9b2df000064792a45f89c102f9ccd11ab9a781f74000,
  0x1a4208b1b22742182a2ba198979800007358e9c2efd7b42f91c6b357dc5e13540001d1dc9376d9ee10d4042850357467a800002f49d0d82fde8c5215cef3aa4e03146c0007ab1cf15390ee74551e7c3c250516038000,
  0xf225d04fee800891574e59b84ca4000291903b765c08228e42b20b75d91061c0005ff4a9768c58d23868c883efdd1933a0000579d18457fce553610dd532d60d5096c00064a561826ccf51156dce66a051481a4c000,
  0x134781085ae11e8c1e6eddce00910000302c3d70b31187374cd763f05ffa5a34000597958c4315ea7029120d4329101656c00039e0faa18108fe2130ce84de5fe3621c0006a6209e018cebe707a0110deda366530000]
private def packet5x4InvPage4 : Array ℕ := #[
  0xc3050297df4cfc29c250cf242bac0007cc0dfe46253ca048514453001691c4800045b07c051d05ef58ecc0b64818632dec00014e453a574064e00c55340aa007e44bc0007c880db73500ba2b34e5e1c50f9d2914000,
  0x833fe90e01f2c5446f644e23d30000253db9b51508280c75a1f2c5d31677100006e3c70c3f15281784d8af7515d740be400015d84e838e0ee76ea5d951f347ea770c0005a043cb1eacd7a37c207a6b082336d70000,
  0x52039d4edc15894694c013137bfc0005445d1721498136c41f1700b1c005a1400062cc09d0c809a41a4418e3d60a81145800023997c0560db4f6341b7e1c154040d5000053704f81af424c14c50ab01ddf171240000,
  0x2c40f55c2c5bb54508138b2d49080005d61f162da086b2a55042147c8764e9c0006914979242c1204ab8a8c6a9c4a100900000b60a0f0b50d00324cfe04775ce750d400084f08bc6a2d7c85c5842484b20e252f0000,
  0x16a56e25e404144d45844500e5b28000059c4870259a9270759901bcc5e36b600003c4004748096e61cf594d778da2129e00001901f3b51dd0463805f0a770de602ab00002e785f30d19bbd0cd9bc984b560250d4000,
  0x13607b184f90e6842075e4e9a83e800079f40e121d887e0f39d5883d88c409b000064c84296f7c63055d1c525b31bfd4e1400003e9e1c738909554081463bc93345a340005c9cfa709510aa1829254599dd980234000,
  0x17c72991cf4499181c1ae0be404a00005dcca5432b9e2c7a245db0230c2f43380003ec595900f98fa84cc72e049809d26440007408260006818a0135e7d3c29771848000060b9e406f847753aa9bd55fed3041464000,
  0x10123f09d7170fc6ce71b466273e00003744554266918b22a16b958d48eb30500007b7588904b55a049fd43983adcec78940007b80db952d1485825ddec65e802e7590000373d7f82f4c4a23ced8dc7c41d03276c000]
private def packet5x4InvPage5 : Array ℕ := #[
  0x85a0af8b9f0154d3200dc7be58b4000233c8a5100cb1d742190676e5c8e549c00047883745809ad97039567104915464d00001a250420acc5ac5d08a1435c46d73a20000289d5f35a980d48365edb2aa15f209b8000,
  0x19dd7441fcc7d860984e992f2313400032b557067d0bc4361527955a9faa763c00004a071e369dd741094dda6d41be747440004979c4e51c159410d06151204591169800010753c562807331c3514c5a85580622c000,
  0xaa43bb1e886bdc28427edc13102c00006ed92301707590239f4a622e06133400006c89c413d4504e2a086bc67002b681e400059c4f895668296010590b39802f646380002c20d6f310866634b81e00924a5669a0000,
  0x1ea42739da4509ccce5845297456c000505ca526fe5397639019c7a197ef47900002a48bcc3ce8e9e674505b3adc182204c0007699b7657c07895c0807e59018226ad000022b186822c8da375114a2396d7961898000]
private def packet5x4InvPages : Array (Array ℕ) := #[packet5x4InvPage0,packet5x4InvPage1,packet5x4InvPage2,packet5x4InvPage3,packet5x4InvPage4,packet5x4InvPage5]
private def packet5x4Inv (i : ℕ) : ℕ := ((packet5x4InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x4 : Packet data 5 4 where
  shareDepth := 2
  quotientDepth := 6
  phases := fun i => packPowers (nodeAt i) 4 (data.inversePower (220*data.colors i))
  weights := fun _ => 0x40010004001
  rawRows := packet5x4Coeffs
  quotientRows := packet5x4Coeffs
  leftRows := packet5x4Inv
private def packet5x4SAt (index : ℕ) : Prop := packet5x4.sharedWide index=encode data.radix 44 (data.scalarRow 220 index)
private theorem packet5x4SFrom0 : RowRange packet5x4SAt 0 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom24 : RowRange packet5x4SAt 24 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom48 : RowRange packet5x4SAt 48 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom72 : RowRange packet5x4SAt 72 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom96 : RowRange packet5x4SAt 96 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom120 : RowRange packet5x4SAt 120 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom144 : RowRange packet5x4SAt 144 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom168 : RowRange packet5x4SAt 168 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom192 : RowRange packet5x4SAt 192 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom216 : RowRange packet5x4SAt 216 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom240 : RowRange packet5x4SAt 240 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom264 : RowRange packet5x4SAt 264 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom288 : RowRange packet5x4SAt 288 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom312 : RowRange packet5x4SAt 312 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom336 : RowRange packet5x4SAt 336 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom360 : RowRange packet5x4SAt 360 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom384 : RowRange packet5x4SAt 384 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom408 : RowRange packet5x4SAt 408 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom432 : RowRange packet5x4SAt 432 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom456 : RowRange packet5x4SAt 456 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom480 : RowRange packet5x4SAt 480 14 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4S (i : Fin 494) : packet5x4.sharedWide i.val=encode data.radix 44 (data.scalarRow 220 i.val) := by
  simpa only [packet5x4SAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4SFrom0 packet5x4SFrom24) (rowRange_append packet5x4SFrom48 packet5x4SFrom72)) (rowRange_append (rowRange_append packet5x4SFrom96 packet5x4SFrom120) (rowRange_append packet5x4SFrom144 packet5x4SFrom168))) (rowRange_append (rowRange_append (rowRange_append packet5x4SFrom192 packet5x4SFrom216) (rowRange_append packet5x4SFrom240 packet5x4SFrom264)) (rowRange_append (rowRange_append packet5x4SFrom288 packet5x4SFrom312) (rowRange_append packet5x4SFrom336 packet5x4SFrom360)))) (rowRange_append (rowRange_append (rowRange_append packet5x4SFrom384 packet5x4SFrom408) (rowRange_append packet5x4SFrom432 packet5x4SFrom456)) packet5x4SFrom480)) i)
private def packet5x4QAt (index : ℕ) : Prop := packet5x4.quotientWide index=encode data.radix 44 (packet5x4.quotientAt index)
private theorem packet5x4QFrom0 : RowRange packet5x4QAt 0 12 := by
  unfold RowRange packet5x4QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4QFrom12 : RowRange packet5x4QAt 12 12 := by
  unfold RowRange packet5x4QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4QFrom24 : RowRange packet5x4QAt 24 12 := by
  unfold RowRange packet5x4QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4QFrom36 : RowRange packet5x4QAt 36 12 := by
  unfold RowRange packet5x4QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4QFrom48 : RowRange packet5x4QAt 48 2 := by
  unfold RowRange packet5x4QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4Q (i : Fin 50) : packet5x4.quotientWide i.val=encode data.radix 44 (packet5x4.quotientAt i.val) := by
  simpa only [packet5x4QAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet5x4QFrom0 packet5x4QFrom12) (rowRange_append packet5x4QFrom24 packet5x4QFrom36)) packet5x4QFrom48) i)
private def packet5x4RAt (index : ℕ) : Prop := rowOK data.radix 8513 494 44 (Packet.scaledAt data index) packet5x4.sharedWide (data.digit (packet5x4.rawRows index))=true
private theorem packet5x4RFrom0 : RowRange packet5x4RAt 0 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom6 : RowRange packet5x4RAt 6 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom12 : RowRange packet5x4RAt 12 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom18 : RowRange packet5x4RAt 18 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom24 : RowRange packet5x4RAt 24 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom30 : RowRange packet5x4RAt 30 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom36 : RowRange packet5x4RAt 36 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom42 : RowRange packet5x4RAt 42 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom48 : RowRange packet5x4RAt 48 2 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4R (i : Fin 50) : rowOK data.radix 8513 494 44 (Packet.scaledAt data i.val) packet5x4.sharedWide (data.digit (packet5x4.rawRows i.val))=true := by
  simpa only [packet5x4RAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4RFrom0 packet5x4RFrom6) (rowRange_append packet5x4RFrom12 packet5x4RFrom18)) (rowRange_append (rowRange_append packet5x4RFrom24 packet5x4RFrom30) (rowRange_append packet5x4RFrom36 packet5x4RFrom42))) packet5x4RFrom48) i)
private def packet5x4IAt (index : ℕ) : Prop := rowOK data.radix 8513 50 44 (data.digit (packet5x4.leftRows index)) packet5x4.quotientWide (oneAt index)=true
private theorem packet5x4IFrom0 : RowRange packet5x4IAt 0 12 := by
  unfold RowRange packet5x4IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4IFrom12 : RowRange packet5x4IAt 12 12 := by
  unfold RowRange packet5x4IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4IFrom24 : RowRange packet5x4IAt 24 12 := by
  unfold RowRange packet5x4IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4IFrom36 : RowRange packet5x4IAt 36 8 := by
  unfold RowRange packet5x4IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4I (i : Fin 44) : rowOK data.radix 8513 50 44 (data.digit (packet5x4.leftRows i.val)) packet5x4.quotientWide (oneAt i.val)=true := by
  simpa only [packet5x4IAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet5x4IFrom0 packet5x4IFrom12) (rowRange_append packet5x4IFrom24 packet5x4IFrom36)) i)
private theorem packet5x4Good : packet5x4.Good := ⟨by decide +kernel,packet5x4S,packet5x4Q,packet5x4R,packet5x4I⟩
theorem rank_from_chart (chart : Chart 8513 10 475 4256 11 494)
    (colors : ∀ d,data.color d=(colour (r:=4256) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,475,4161] 4256 := by
  have W5x4 := chart.marked_light data packet5x4 colors normals (25 : ZMod 8513) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x4Good (by decide)
  let mark (_ : Fin 19) := 224
  let width (_ : Fin 19) := 219
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  exact W5x4
end B475Numbers

end

section

namespace B475Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 8513) := ⟨by norm_num⟩
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xa96008007006005004003002001000
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x425e11d08583e41ce0d506182c413e08d03e81ac0b204701a808c021ffeff67f6bf91fb8fd37e53f05f70faf7d33e75f28f8b7c13de5ee0f677af3d55e98f4379d3cc5e50f1f78b3c35e08efb7793ba5dc0ed77673b15d78eb37553a85d30e8f74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b9bcaddc6e9b729b82db86d7b699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a62d2868fb459a1ad0467db3c99d2ce066bb33998acbc659b2a9942c98647b21d8fcc75636318d8b4c5162430fd86cc2d6123071826c0a600afe17debe65eeaf51798bc35dd2ec5750b9f5cb2e3570ab7c5b9ada96c2b585a7ad1967ab34595ac89632b115842bfd5ecaed5722b6d5a4ac95602add55caa554e2a4d514a8153c29bd4cca5d52a292d484a39518289d43ca15506280d3f49f14f4277d3ac9cd4e226ed3649a94d0265d31c9854be25cd2d49614ac253d28c93d49a24ad244919488241d1fc8f5476238d1b48d146422fd16c8ad452226d12488944021dd0dc86542e215109684241ca0c104e81e40aa0310067fa3f89fa0fbe7d63e69f10f767b23d49e80f2e78e3c29df0ee676a3b09d60e9e74639e9cd0e5672238c9c40e0e6fe37a9bb0dc66da3689b20d7e6b63569a90d366923449a00cee66e3329970ca664b32118e4c6062730f1854c186032fd17c4bd05df2eb1734b885bb2d916a4b405972c71614afa5742b59588ab25502a394f8a6a52c2919468a2250827f93d89da4e426d93489924c025b92b894a49d24a122c904479238119c8bc455226110c874431214107c82c40d2020fec7e63ea1f08f6079e3c61de8ed07563a21cc8e4070e37e1ba8db06c635a1a88d2067e3361968c906363121848c005ee2ef1730b745a82cb1610ae45602a714f0a5451828313d09c44d025f12b093448823b11908a444021710708143fa1f40f587883b21d00e386f836a1ac0d186683221880bf85d82da1640ad854829414109c04bc24c11d08a042c2040f907803a41c00d7067031417a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x8593b5d9f8b214a31dacb203b50ed42c5daccfb5902514ed458f1da0766160ed567d2c7d2887692c70ecc3b10af76a33e563c9433b416347641d78573b4d9f0b1d4a11d9cb183b10eb42b5da4cf758e2504ecc58b1d80756158ed167b2c6d2807652c50ebc3a90ab76833d563493f3b2162475c1d38553b3d9e8b1949f1d8cb103ad0e942a5d9ccf358c24f4ec45871d60745d9acf258ba4f0ec25861d5874214eecc678ac592767602c28ea839f0a6765b3c162a93a3af96107521ce852bb299deb1449c9d78b063a80e6c291d92cee589a4e0eba5821d38732146ec8676ac4926e75c2c08e983970a2763b3b16229363ad960074a1ca850bb199d6b1049a9d68afe3a40e4c281d8acea587a4d0eb257e1d1872213eec4674ac392667582be8e8838f09e761b3a161a9323ab95f07421c6761339d6189313ab15ec7401c584e3b059ccb0b4981d54af439f0e2426dd80ce558524bcea85791cf070e134ebf6722c2525c7532bc0e7438509975f338d61092d3a915dc7381c184c3af59c4b074961d44aec39b0e0425dd78ce158324acea05751cd06fe12cebb6702c1525474f2ba0e6437d09575d337d6089293a715cc7301bd84a3ae59bcb034941d34ae43970de424dd70cdd581249ce985711cb06ee124eb766e2c0524c74b2b80e5437509175b336d6009253a515bc7281b98483ad59b4aff4921d24adc3930dc423dd68cd957f248ce9056d1c906de11ceb366c2bf52447472b60e4436d08d759335d5f89213a315ac7201b58463ac59acafb4901d14ad438f0da422dd60cd557d247ce885691c706ce114eaf66a2be523c7432b40e34365089757334d5f091d3a1159c7181b18443ab59a4af748e1d04acc38b0d8421dd58cd157b246ce805651c506be10ceab6682bd523473f2b20e2435d085755333d5e891939f158c7101ad8423aa599caf348c1cf4ac43870d6420dd50ccd579245ce785611c306ae104ea76662bc522c73b2b00e14355081753332d5e091539d157c7081a98403a95994aef48a1ce4abc3830d441fdd48cc9577244ce7055d1c1069e0fcea36642bb52247372ae0e0434d07d751331d5d891139b156c7001a583e3a8598caeb4881cd4ab437f0d241edd40cc5575243ce685591bf068e0f4e9f6622ba521c7332ac0df434507974f330d5d090d399155c6f81a183c3a75984ae74861cc4aac37b0d041ddd38cc1573242ce605551bd067e0ece9b6602b9521472f2aa0de433d07574d32fd5c8909397154c6f019d83a3a6597cae34841cb4aa43770ce41cdd30cbd571241ce585511bb066e0e4e9765e2b8520c72b2a80dd433507174b32ed5c0905395153c6e81998383a55974adf4821ca4a9c3730cc41bdd28cb956f240ce5054d1b9065e0dce9365c2b752047272a60dc432d06d74932dd5b8901393152c6e01958363a4596cadb4801c94a9436f0ca41add20cb556d23fce485491b7064e0d4e8f65a2b651fc7232a40db432506974732cd5b08fd391151c6d81918343a35964ad747e1c84a8c36b0c8419dd18cb156b23ece405451b5063dd16cb056aa3e8e3e5441b4863a0cae8a657ab511f271e2a18da031b064744b2b95a68f838e95086ce18c831ba2195aad247b9c70a823660c5c189d0ecac568a3d8e365401b2862a0c2e86655ab411ea71a29f8d90313060742b2a959e8f438c94f86c618882fba11952ace4799c60a7a3620c3c179d06ca8566a3c8e2e53c1b0861a0bae82653ab311e271629d8d8030b05c740b2995968f038a94e86be18482dba0194aaca4779c50a7235e0c1c169cfeca4564a3b8e265381ae860a0b2e7e651ab211da71229b8d7030305873eb28958e8ec38894d86b618082bb9f1942ac64759c40a6a35a0bfc159cf6ca0562a3a8e1e5341ac85fa0aae7a64fab111d270e2998d602fb05473cb2795868e838694c86ae17c829b9e193aac24739c30a623560bdc149ceec9c560a398e165301aa85ea0a2e7664dab011ca70a2978d502f305073ab26957e8e438494b86a6178827b9d1932abe4719c20a5a3520bbc139ce6c9855ea388e0e52c1a885da09ae7264baaf11c27062958d402eb04c738b2595768e038294a869e174825b9c192aaba46f9c10a5234e0b9c129cdec9455ca378e065281a685ca092e6e649aae11ba7022938d302e3048736b24956e8dc3809498696170823b9b1922ab646d9c00a4a34a0b7c119cd6c9055aa368dfe5241a485ba08ae6a647aad11b26fe2918d202db044734b2395668d837e948868e16c821b9a191aab246b9bf0a423460b5c109ccec8c558a358df65201a285aa082e66645aac11aa6fa28f8d102d3040732b22955e8d437c947868616881fb991912aae4699be0a3a3420b3b98d910aad4691bdca383410b340f5cc4c875562344dec51b1a00596078e616432aad1a06f528d0cfc2c903b73032155548cf37a146467c16381d397d908aa94671bcca3033d0b140e5cbcc835542334de451719e0586070e5d6412a9d1986f128b0cec2c103772e320554c8cb378145467415f81b396d900aa54651bbca283390af40d5cb4c7f5522324ddc51319c0576068e5963f2a8d1906ed2890cdc2b903372c31f55448c7376144466c15b72bb1f15428c6375944066a15a818b9598f6aa04629ba8a1e3340acc0c1caac7a54fa310dd250e199856205ee5463caa791866e82868cc82af02e729b1e153a8c23739430662156816b9498eea9c4609b98a163300aac0b1ca2c7654da300dca50a1978552056e5063aaa6917e6e42848cb82a702a727b1d15328be371942065a15272731cd5308bd371141c65815181439358e4a9745e1b84a0c32b0a8409dc98c7154b22ecdc0505195053e04ce4b6382a551746df2820ca429d02572531bd5288b936f140c65014d81239258dca9345c1b74a043270a6408dc90c6d54922dcdb8501193052e044e476362a4516c6db2800c94294e46635aa4116a6da27f8c90293020722b1a951e8b436c93f864614880fb9118d2a8e4599b609fa3220a3c079c86c68546a2c8dae4fc190851a03ae42633aa311626d627d8c8028b01c720b1995168b036a93e863e14480db9018caa8a4579b509f231e0a1c069c7ec64544a2b8da64f818e850a032e3e631aa2115a6d227b8c7028301871eb18950e8ac36893d863614080bb8f18c2a864559b409ea31a09fc059c76c60542a2a8d9e4f418c84fa02ae3a62faa111526ce2798c6027ae3962f2a0d1506cd2790c5c27901371c31755048a736613c462c13b80938dd8b8a814531b2c9e031509d4045c6cc5b5402294d944ef18a04e6020e3562d29fd1486c92770c4c27100f71a31654fc8a336413b462413780738cd8b0a7d4511b1c9d831109b4035c64c5753e2284d8c4eb18804d6018e3162b29ed1406c52750c3c26900b71831554f489f36213a461c13380538bd8a8a7944f1b0c9d030d0994025c5cc5353c2274d844e718604c6010e2d62929dd1386c12730c2c26100771631454ec89b360139461412f80338ad8a0a7544d1afc9c83090974015c54c4f53a2264d7c4e318404b6008e2962729cd1306bd2710c1c25900371431354e489735e138460c12b801389d898a7144b1aec9c03050954005c4cc4b5382254d744df18204a6000e2562529bd1286b926f0c0c250fff71231254dc89335c13746041277ff388d890a6d4491adc9b83010933ff5c44c475362244d6c4db1800495ff8e2162329ad1206b526d0bfc248ffb71031154d488f35a13645fc1237fd387d888a694471acc9b02fd0913fe5c3cc435342234d644d717e0485ff0e1d621299d1186b126b0bec240ff770e31054cc88b35813545f411f7fb386d880a654451abc9a82f908f3fd5c34c3f5322224d5c4d317c0475fe8e1961f298d1106ad2690bdc238ff370c30f54c488735613445ec11b7f9385d878a614431aac9a02f508d3fc5c2cc3b5302214d544cf17a0465fe0e1561d297d1086a92670bcc230fef70a30e54bc88335413345e41177f7384d870a5d4411a9c9982f108b3fb5c24c3752e2204d4c4cb1780455fd8e1161b296d1006a52650bbc228feb70830d54b487f35213245dc1137f5383d868a5943f1a8c9902ed0893fa5c1cc3352c21f4d444c71760445fd0e0d619295d0f86a12630bac220fe770630c54ac87b35013145d410f7f3382d860a5543d1a7c9882e90873f95c14c2f52a21e4d3c4c31740435fc8e09617294d0f069d2610b9c218fe370430b54a487734e13045cc10b7f1381d858a5143b1a6c9802e50853f85c0cc2b52821d4d344bf1720425fc0e05615293d0e869925f0b8c210fdf70230a549c87334c12f45c41077ef380d850a4d4391a5c9782e10833f75c04c2752621c4d2c4bb1700415fb8e01613292d0e069525d0b7c208fdb700309549486f34a12e45bc1037ed37fd848a494371a4c9702dd0813f65bfcc2352421b4d244b716e0405fb0dfd611291d0d869125b0b6c200fd76fe308548c86b34812d45b40ff7eb37ed840a454351a3c9682d907f3f55bf4c1f52221a4d1c4b316c03f5fa8df960f290d0d068d2590b5c1f8fd36fc307548486734612c45ac0fb7e937dd838a414331a2c9602d507d3f45becc1b5202194d144af16a03e5fa0df560d28fd0c86892570b4c1f0fcf6fa306547c86334412b45a40f77e737cd830a3d4311a1c9582d107b3f35be4c1751e2184d0c4ab16803d5f98df160b28ed0c06852550b3c1e8fcb6f8305547485f34212a459c0f37e537bd828a3942f1a0c9502cd0793f25bdcc1351c2174d044a716603c5f90ded60928dd0b86812530b2c1e0fc76f6304546c85b34012945940ef6f5b04146a85a33f92905920ee7e2b7a981ea3442c99f89462c8076bf11bd2c0e519a160cfa4a216383b1f86de8606a8c90ae67c2508b181d6fc26f3b03146285633d928058a0ea7e0b799816a3042a99e893e2c4074bf01bcac0a517a150cf249e16183a1f7ede4604a8b90a667824e8b081cefbe6f1b02145a85233b92705820e67deb78980ea2c42899d89362c0072bef1bc2c06515a140cea49a15f8391f76de0602a8a909e67424c8af81c6fba6efb01145284e339926057a0e27dcb779806a2842699c892e2bc070bee1bbac02513a130ce249615d8381f6eddc600a89909667024a8ae81befb66edb00144a84a33792505720de7dab7697fea2442499b89262b806ebed1bb2bfe511a120cda49215b8371f66dd85fea88908e66c2488ad81b6fb26ebaff1442846335924056a0da7d8b7597f6a2042299a891e2b406cbec1baabfa50fa110cd248e1598361f5edd45fca8790866682468ac81aefae6e9afe143a84233392305620d67d6b7497eea1c42099989162b006abeb1ba2bf650da100cca48a1578351f56dd05faa86907e6642448ab81a6faa6e7afd143283e331922055a0d27d4b7397e6a1841e998890e2ac068bea1b9abf250ba0f0cc24861558341f4edcc5f8a8590766602428aa819efa66e5afc142a83a32f92105520ce7d2b7297dea1441c99789062a8066be91b92bee509a0e0cba4821538331f46dc85f6a84906e65c2408a98196fa26e3afb142283632d920054a0ca7d0b7197d6a1041a99688fe2a4064be81b8abea507a0d0cb247e1518321f3edc45f4a83906665823e8a8818ef9e6e1afa141a83232b91f05420c67ceb7097cea0c41899588f62a0062be71b82be6505a0c0caa47a14f8311f36dc05f2a82905e65423c8a78186f9a6dfaf9141282e32991e053a0c27ccb6f97c6a0841699488ee29c060be61b7abe2503a0b0ca247614d8301f2edbc5f0a81905665023a8a6817ef966ddaf8140a82a32791d05320be7cab6e97bea0441499388e629805ebe51b72bde501a0a0c9a47214b82f1f26db85eea80904e64c2388a58176f926dbaf7140282632591c052a0ba7c8b6d97b6a0041299288de29405cbe41b6abda4ffa090c9246e14982e1f1edb45eca7f90466482368a4816ef8e6d9af613fa82232391b05220b67c6b6c97ae9fc41099188d629005ab6c57ac9fb41019148d428f05a3e2db60bd54fd207cc8846914702cdf14daf5ea27e503c6432340a34164f896d72f4d3f081d321119c5180b17c436b57a49f740e19048cc28b0583e1db58bd14fb206cc8046514502bdf0cdab5e827d503463f2320a2415cf856d52f3d3e881931f118c5100ad7c236a579c9f340c18f48c42870563e0db50bcd4f9205cc7846114302adf04da75e627c502c63b2300a14154f816d32f2d3e081531d117c5080a97c036957949ef40a18e48bc2830543dfdb48bc94f7204cc7045d141029defcda35e427b502463722e0a0414cf7d6d12f1d3d881131b116c5000a57be368578c9eb40818d48b427f0523dedb40bc54f5203cc6845913f028def4d9f5e227a501c63322c09f4144f796cf2f0d3d080d319115c4f80a17bc36757849e740618c48ac27b0503dddb38bc14f3202cc6045513d027deecd9b5e0279501462f22a09e413cd9a5dfa79101262e22989e013af746ccaef93c680831691484ee09c7b9b66177a9e240398b08a227604dbdc9b2ebbc4f0a018c5645013a8269ee2d965dda78100a62a22789d0132f706caaee93be80431491384e60987b7b6517729de40198a089a27204bbdb9b26bb84eea008c4e44c1388259edad925dba77100262622589c012af6c6c8aed93b680031291284de0947b5b64176a9da3ff989089226e049bda9b1ebb44ec9ff8c464481368249ed2d8e5d9a760ffa62222389b0122f686c6aec93ae7fc31091184d60907b3b6317629d63fd988088a26a047bd99b16bb04ea9fe8c3e4441348239ecad8a5d7a750ff261e22189a011af646c4aeb93a67f830e91084ce08c7b1b62175a9d23fb9870882266045bd89b0ebac4e89fd8c364401328229ec2d865d5a740fea61a21f8990112f606c2aea939e7f430c90f84c60887afb6117529ce3f9986087a262043bd79b06ba84e69fc8c2e43c1308219ebad825d3a730fe261621d898010ad815d3272cfe061521d097c108f5b6c02e953947ef30a10e44bc0837ad35fd7489c93f7184c87025d0413d65afcba34e41fb4c2443712e0205eb0d7d5d1271cfd861121b096c100f576be2e8538c7eb30810d44b407f7ab35ed7409c53f5183c86825903f3d55af4b9f4e21fa4c1c43312c01f5ea8d795cf270cfd060d219095c0f8f536bc2e753847e730610c44ac07b7a935dd7389c13f3182c86025503d3d45aecb9b4e01f94c1442f12a01e5ea0d755cd26fcfc8609217094c0f0f4f6ba2e6537c7e330410b44a40777a735cd7309bd3f1181c85825103b3d35ae4b974de1f84c0c42b12801d5e98d715cb26ecfc0605215093c0e8f4b6b82e553747df30210a449c0737a535bd7289b93ef180c85024d03935b97269b83ee980884e24c038bd21adab924db9f70c0242612581c1e8ed6c5c8a6d8fb660021289280def466b5ae4136a7da2ff909049206e7a2b5a971e9b43ec97f8846248036bd11ad2b8e4d99f60bfa42212381b1e86d685c6a6c8fae5fc21089180d6f426b3ae313627d62fd908048a06a7a0b5997169b03ea97e883e244034bd01acab8a4d79f50bf241e12181a1e7ed645c4a6b8fa65f820e89080cef3e6b1ae2135a7d22fb907048206679eb58970e9ac3e897d8836240032bcf1ac2b864d59f40bea41a11f8191e76d605c2a6a8f9e5f420c88f80c6f3a6afae113527ce2f9906047a06279cb5797069a83e697c882e23c030bce1abab824d39f30be241611d8181e6ed5c5c0a698f965f020a88e80bef366adae0134a7ca2f7905047205e79ab5696fe9a43e497b882623802ebcd1ab2b7e4d19f20bda41211b8171e66d585bea688f8e5ec20888d80b6f326abadf13427c62f5904046a05a798b5596f69a03e297a881e23402cbcc1aaab7a4cf9f10bd240e1198161e5ed545bca678f865e820688c80aef2e6a9ade133a7c22f39030462056796b5496ee99c3e0979881623002ab5456ec99b3e0179481422f02a3cadaa0b754cd1efcbc8409117014de54d4f5ba2664f7c5e320408b40a4f296a72dcd3307bd2f1101c45805179435356e49973de178480c22b0283c9da98b714cb1eecbc0405115013de4cd4b5b82654f745df20208a409cf256a52dbd3287b92ef100c45004d79235256dc9933dc17748042270263c8da90b6d4c91edcbb8401113012de44d475b62644f6c5db2000894094f216a32dad3207b52ed0ffc44804979035156d498f3da17647fc2230243c7da88b694c71eccbb03fd111011de3cd435b42634f645d71fe088408cf1d6a12d9d3187b12eb0fec44004578e35056cc98b3d817547f421f0223c6da80b654c51ebcba83f910f010de34d3f5b22624f5c5d31fc0874084f1969f2d8d3107ad2e90fdc43804178c34f56c49873d617447ec21b0203c5da78b614c31eacba03f510d00fde2cd3b5b02614f545cf1fa086407cf1569d2d7d3087a92e70fcc43003d78a34e56bc9833d417347e421701e3c4da70b5d4c11e9cb983f110b00ede24d375ae2604f4c5cb1f80854074d365ada600f4a5ca1f78850072f1069aad692fe7a42e48fb8426038787b4d16b297e3d197207da21201bbc39a66b584be9e88b8e3ec10880d9e1ad325aba5f0f425c61f5884006af0c698ad592f67a02e28fa841e034785b4c16aa97a3cf97107d220e019bc29a5eb544bc9e78b863e810680c9e12d2e5a9a5e0f3a5c21f38830062f08696ad492ee79c2e08f98416030783b4b16a29763cd97007ca20a017bc19a56b504ba9e68b7e3e410480b9e0ad2a5a7a5d0f325be1f1882005af04694ad392e67982de8f8840e02c781b4a169a9723cb96f07c2206015bc09a4eb4c4b89e58b763e010280a9e02d265a5a5c0f2a5ba1ef8810052f00692ad292de7942dc8f7840602877fb49169296e3c996e07ba202013bbf9a46b484b69e48b6e3dc1008099a44b474b61e44b6c3db1000095df8d215a325acf205b51ed07fc048efb6902d152d478f2da0f643fc02377d347d6889693c716cc7b01fd0113be5a3cb434b41e34b643d70fe0085df0d1d5a1259cf185b11eb07ec040ef768e2d052cc78b2d80f543f401f77b346d6809653c516bc7a81f900f3bd5a34b3f4b21e24b5c3d30fc0075de8d1959f258cf105ad1e907dc038ef368c2cf52c47872d60f443ec01b59e2584f0c5ab1e807d4034ef168b2ced2c07852d50f3c3e8019778345567495f3c216a479c1f300c3bbda28b394af1e0cb503cd0f9005dddcd1359c2574f045a71e607c402cd1259ba570f025a61e587c002aeec688acd92b67802d28f283de014775b44166a95a3bf96907921ee009bba9a1eb344ac9df8b463c80f68049dd2d0e599a560efa5a21e387b0022ee8686acc92ae77c2d08f183d6010773b4316629563bd968078a1ea007bb99a16b304aa9de8b3e3c40f48039dcad0a597a550ef259e1e187a001aee4684acb92a67782ce8f083ce00c771b42165a9523bb96707821e6005bb89a0eb2c4a89dd8b363c00f28029dc2d06595a540eea59a1df8790012ee0682aca929e7742cc8ef83c600876fb41165294e3b9966077a1e2003bb79a06b284a69dc8b2e3bc0f08019dbad02593a530ee25961dd878000aedc680ac992967702ca8ee83be00476db40164a94a3b796507721de001bb699feb244a49db8b263b80ee8009db2cfe591a520eda5921db8770002ed867eac8928e76c2c88ed83b6000
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x251b28c945ca2a513288943ca1a50b284941ca0a50328093fc9fa4fb27c93dc9ea4f327893bc9da4eb274939c9ca4e3270937c9ba4db26c935c9aa4d3268933c99a4cb264931c98a4c326092fc97a4bb25c92dc96a4b325892bc95a4ab254929c94a4a3250927c93a49b24c925c92a493248923c91a48b244921c90a48324091fc8fa47b23c91dc8ea47323891bc8da46b234919c8ca463230917c8ba45b22c915c8aa453228913c89a44b224911c88a44322090fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f08f7c7ba3db1ec8f5c7aa3d31e88f3c79a3cb1e48f1c78a3c31e08efc77a3bb1dc8edc76a3b31d88ebc75a3ab1d48e9c74a3a31d08e7c73a39b1cc8e5c72a3931c88e3c71a38b1c48e1c70a3831c08dfc6fa37b1bc8ddc6ea3731b88dbc6da36b1b48d9c6ca3631b08d7c6ba35b1ac8d5c6aa3531a88d3c69a34b1a48d1c68a3431a08cfc67a33b19c8cdc66a3331988cbc65a32b1948c9c64a3231908c7c63a31b18c8c5c62a3131888c3c61a30b1848c1c60a3031808bfc5fa2fb17c8bdc5ea2f31788bbc5da2eb1748b9c5ca2e31708b7c5ba2db16c8b5c5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a2bb15c8adc56a2b31588abc55a2ab1548a9c54a2a31508a7c53a29b14c8a5c52a2931488a3c51a28b1448a1c50a28314089fc4fa27b13c89dc4ea27313889bc4da26b134899c4ca263130897c4ba25b12c895c4aa253128893c49a24b124891c48a24312088fc47a23b11c88dc46a23311888bc45a22b114889c44a223110887c43a21b10c885c42a213108883c41a20b104881c40a20310087fc3fa1fb0fc87dc3ea1f30f887bc3da1eb0f4879c3ca1e30f0877c3ba1db0ec875c3aa1d30e8873c39a1cb0e4871c38a1c30e086fc37a1bb0dc86dc36a1b30d886bc35a1ab0d4869c34a1a30d0867c33a19b0cc865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c2a213b06681f40ca05302180a3f19f18f757ae3d25e58f1177ebbc9ddad17
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x251b28c945ca2a513288943ca1a50b284941ca0a50328093fc9fa4fb27c93dc9ea4f327893bc9da4eb274939c9ca4e3270937c9ba4db26c935c9aa4d3268933c99a4cb264931c98a4c326092fc97a4bb25c92dc96a4b325892bc95a4ab254929c94a4a3250927c93a49b24c925c92a493248923c91a48b244921c90a48324091fc8fa47b23c91dc8ea47323891bc8da46b234919c8ca463230917c8ba45b22c915c8aa453228913c89a44b224911c88a44322090fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f08f7c7ba3db1ec8f5c7aa3d31e88f3c79a3cb1e48f1c78a3c31e08efc77a3bb1dc8edc76a3b31d88ebc75a3ab1d48e9c74a3a31d08e7c73a39b1cc8e5c72a3931c88e3c71a38b1c48e1c70a3831c08dfc6fa37b1bc8ddc6ea3731b88dbc6da36b1b48d9c6ca3631b08d7c6ba35b1ac8d5c6aa3531a88d3c69a34b1a48d1c68a3431a08cfc67a33b19c8cdc66a3331988cbc65a32b1948c9c64a3231908c7c63a31b18c8c5c62a3131888c3c61a30b1848c1c60a3031808bfc5fa2fb17c8bdc5ea2f31788bbc5da2eb1748b9c5ca2e31708b7c5ba2db16c8b5c5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a2bb15c8adc56a2b31588abc55a2ab1548a9c54a2a31508a7c53a29b14c8a5c52a2931488a3c51a28b1448a1c50a28314089fc4fa27b13c89dc4ea27313889bc4da26b134899c4ca263130897c4ba25b12c895c4aa253128893c49a24b124891c48a24312088fc47a23b11c88dc46a23311888bc45a22b114889c44a223110887c43a21b10c885c42a213108883c41a20b104881c40a20310087fc3fa1fb0fc87dc3ea1f30f887bc3da1eb0f4879c3ca1e30f0877c3ba1db0ec875c3aa1d30e8873c39a1cb0e4871c38a1c30e086fc37a1bb0dc86dc36a1b30d886bc35a1ab0d4869c34a1a30d0867c33a19b0cc865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c27e12d08d84241ee0e5069830415e09d0b281ec0d205702280cc04200effe7fabfb2162fdb7e93f25f80fb77d73e95f38f937c53e05ef0f6f7b33d75ea8f4b7a13ce5e60f2778f3c55e18f0377d3bc5dd0edf76b3b35d88ebb7593aa5d40e977473a15cf8e737353985cb0e4f72338f5c68e2b7113865c20e076ff42c1bdade46edb749b92dc06dbb6b9b4ad9c6c9b629b02d786b7b599abad546a5b509a72d30693b479a2ad0c681b3e99e2ce866fb35999acc465db2c9952ca064bc2bd90cc7d63a31ad8c4c59628311d87cc3561642b9836c12604b0017eebee5f2af7215abcb5e12ee5760ba75cf2e56158b845bdadc96d2b605abad3968ab3c599aca96430ab5882c1d5fcaf55762b8d5b4ad15642afd56caad5522a6d524a8954029dd4dca6552e294d494a4151c28bd44ca1d50a282d4049f94f8279d3bc9d54e6270d3749b14d4267d32c98d4c225ed2e49694b0255d29c94549e24cd25492148c243d20c8fd47a23ad1c48d9468231d17c8b5456228d13489144421fd0ec86d43242a90a684a420a0e105e82640ea0510168023fc9fc0fce7de3ea9f30f867ba3d89ea0f3e7963c69e10ef67723b49d80eae74e3a29cf0e6672a3909c60e1e70637e9bd0dd66e236c9b40d8e6be35a9ab0d4669a3489a20cfe6763369990cb70a93251904c7062f3131874c2860b30117e4be05e72ef1754b985c32dd16c4b5059f2cb163615057c2b995a8ac25582a79518a7a5342959488a3251028393f89ea4ec27193689a24c825f92d895b0a724e124c91448123c11bc8cc45d22a112c884439218109c83c415206100e14c3f21f48f807ae3ce1e28ef07663aa1d08e6071e3861be8dd06d63621ac8d4068e33e19a8cb064631a1888c205ff0a51770b945b82d31650b045702af1530a7452828b14109e44e026712f095449824311d08c445021f10b08361481fc0f987a83c21d80e7871837a1b40d586883321900c385f82ea16c0b1856a1461490a004dc25c12508e044c21410107c42881d00df06b03361420bc05982a814209804782180fa07403581880b205002380f806a02c011806802200884f425611908383d41c60d105f82b413608b03c819c0aa043018807c019ffaff47f5bf8dfb4fd17e43efdf6cfad7d23e6df24f897c03dddedcf657ae3d4de94f4179c3cbde4cf1d78a3c2de04ef97783b9ddbced57663b0dd74eb17543a7dd2ce8d74239edce4e69730395dc9ce4571e38cdc54e2170c383dc0cdfd6fab7b1bc6dda6e8b721b7edb66d6b691b36d926c4b601aeed6e6b2b571aa6d4a6a0b4e1a5ed2668eb451a16d0267cb3c19cecde66ab331986cba658b2a193ec9664732158f8c7363531858b0c4f62330f5868c2b611b069822c085ffafd97dabe45edaf4d794bc15dc2ebd74cb9d5ca2e31706b7a5b8ada16beb565a6ad11676b32594ac81630b0f5832bf55e8aeb5712b655a0ac755f2ad5558aa354d2a45510a7f53b29b54c8a5b5292925480a375172895438a1350528053f09ef4f327753a89cb4e126e53609a74cf26553189834bd25c52d095f4ab253528893b49924a524091748724151f88f347523851b08cf46322f51688ab451226512088743f21d50d886342da14909284041ba0b904a81c409a0290027f83f79f98fba7d43e59f08f727b03d39e78f2a78c3c19de8ee27683af9d58e9a74439d9cc8e5272038b9c38e0a6fc3799ba8dc26d83679b18d7a6b43559a88d3269034399f8cea66c3319968ca464932018dcc5c62530e184cc146012fc17bcbcc5dd2ea172cb845b92d8169cb3c5952c61610af65722b49580aae54e2a294f0a6652a2909460a1e50627e93d09d64e226c934098e4be25a92b094849b249122490047723711948b8453225110487042f213107482840b2010fe87e23e81ef8f5879a3c41dd8ec87523a01cb8e3870a37c1b98da86c23581a78d1867a3341958c886323101838bf85ec2ed1720b6c5a42c91600adc55c2a514e0a4c51428113c09bc4cc25d12a092c484239118089c43c21510608103f61f20f487803ae1ce0e286f03661aa0d0866031e1860be85d02d61620ac854429013f09b04b424811b08904242000f7850039c1bc0d506603101760b2054828012e08e04281f00e606a030816009e04601e80d005602200c804000f09d84a422e105079838419e0bd0558264112077032814c08202f00e802bff1fe6fea7f13f65fa0fc77df3ed5f58fa37cd3e45f10f7f7bb3db5ec8f5b7a93d25e80f377973c95e38f137853c05df0eef7733b75da8ecb7613ae5d60ea774f3a55d18e8373d39c5cd0e5f72b3935c88e3b71938a5c40e177073815bf8df46f5b789bb2dd06e3b6f9b6adac6d1b669b22d886bfb5d9adad646adb549a92d4069bb4b9a4ad1c689b429a02cf8677b3999bacd4665b309972cb0653b27992ac8d64231ed8e4c69630315d89cc4561e30cd854c2260cb04180ebfe5faafb17c6bda5e92f25780bb75d72e95738b935c5ae096f2b705b3ad796aab4c5a1ace9662b2858fac5d61cb0557e2bcd5d4ae156c2b3d58cabd55a2aad544a995482a1d4fca75536298d4b4a5152428fd46ca2d512286d424a0950027dd3dc9e54ee274d3949c14dc26bd34c99d4ca262d3049794b8259d2bc9554a6250d274931494247d22c90d48223ed1e48e9470235d19c8c545e22cd1548a144c223d10c87d43a21ad0c485a428a12107e836416a091036812404a000fee7ee3f29f70fa67ca3e09ee0f5e7a63ce9e50f167823bc9dc0ece75e3aa9d30e8673a3989ca0e3e7163869c10df66f23749b80dae6ce3629af0d666aa3509a60d1e68633e99d0cd666232c9944c9063f31b18b4c4861b3091824c005f72f71794bb85d32e51704b705af2d31674b2858b2c195e8ae25682af9558a9a54429d94c8a5252028b9438a0a4fc27993a89c24d8267931897a4b4255928c93449124411fc8ec46d232116c8a444922010dc85c42520e104c8144011fc8fc07ce3de1ea8f307863ba1d88ea073e3961c68e106f63721b48d806ae34e1a28cf066632a1908c6061e30617e8bd45d82e316d0b445902bf15b0ab454829b1490a2450027713709944b8253125090447022f113087442820b10187e83e21e80ef875839a1c40dd86c83521a00cb863830a17c0b985a82c21580a8051c27c135096048c23411108403fc1ec0ef07303741a80cb06182e81620a804f825811a08403d81c80d206002b813808a03c01980a8042018007801a13909384542060f106f83341760a904b821c0ea06302880fc05a01b0047fdbfc9fd2fe17ec3f3df8cfbd7da3eadf44f997c83e1defcf757b63d8deb4f517a43cfde6cf2d7923c6de24f097803bddddcee576e3b4dd94ec175c3abdd4ce9d74a3a2dd04e79738399dcbce55726390dc74e31714387dc2ce0d70237edbe6dea6f0b761b9edc66deb6d1b56da26ccb641b0ed7e6bab5b1ac6d5a6a8b521a7ed36696b491a36d12684b4019eecee672b3719a6cca660b2e195eca664eb251918c8363d31c58d0c5f62b3135888c3b61930a5842c18607b0197fabf45f5af897b2bd15e42efd76cbad5d22e6d724b8a5c0ade16deb665aead51696b4259cacc164eb1e58b2c35608afb5792ba55c0ad75672b15578ab35552a85530a8f54329f54e8a6b53129654a0a4751f28d5458a2350d28454109ff4fb27b53c89db4e927253809b74d726953389934c526052f096f4b325752a894b4a124e526092748f245521890347d23c51d08df46b23351888bb45922a514089744722150f887343521850b2850423a0f906a82c411a0690228083ff9fd8fda7e43ed9f48f927c03db9eb8f4a79c3c99e28f027783b79d98eba7543a59d08e727303939c78e2a70c3819be8de26e836f9b58d9a6c435d9ac8d526a034b9a38d0a67c33999a8cc2658328191cc7c635316188cc3461130417fcbec5ed2f2176cba45c92e016dcb5c5a52ce164cb145822bc95c0ace55e2aa9530a8653a29894a0a3e51628694109f64f227493809ae4ce26292f09664aa251126492048723f11d48d846322d114489043f21b10b484841b20910248003f81f78f987ba3d41e58f087723b01d38e7872a38c1c18de86e23681af8d5869a34419d8cc865232018b8c3860a2fc17a0bac5c42d91680b1c57c2b51560a8c53429114409fc4ec26d132096c4a424912008dc45c22510e084c4142020fc87c03ce1de0ea87303861ba0d886a033e1960c686102f61720b485802ae14f0a304f426812b091046422010707f03d41dc0e506e034c1940c205c82c014e09e04a823010607a03881a00be0560268110076032014808002e00e002c26e12508984041de0dd06582e414e09504281cc0c204f01e80ac032006ffa7f8bfa1fc0fd77e73f15f78fb37d53e85f30f8f7c33df5ee8f6b7b13d65ea0f4779f3cd5e58f2378d3c45e10eff77b3bb5dc8edb7693b25d80eb77573a95d38e937453a05cf0e6f7333975ca8e4b72138e5c60e2770f3855c18e036fd37c9bd2de06ebb739b8adbc6d9b6a9b42d986c7b619afad746b5b589ab2d506a3b4f9a6ad2c691b469a22d0867fb3d99dace466db349992cc065bb2b994ac9c649b22d904c79638319d8bcc55626310d874c31614308182ec0e602aff17e6bea5f0af617a0bc75df2ed5758ba35cd2e45712b805bbadb96cab5c5a9ad29682b38597ac9963ab155862c0d5f4af15742b7d5acacd5622aed564aa95502a5d51ca8553e29cd4d4a6152c293d48ca3d51a28ad444a19508281d3fc9f54f6278d3b49d14e426fd36c9ad4d2266d3249894c025dd2dc9654ae254d29494149c24bd24c91d48a242d2048f9478239d1bc8d5466230d1748b1454227d12c88d44221ed0e4869430216109e84641ea0d105682240ca04100e7fe3fa9fb0fc67da3e89f20f7e7b63d69e90f367923c49e00eee76e3b29d70ea674a3a09ce0e5e72638e9c50e1670237c9bc0dce6de36a9b30d866ba3589aa0d3e6963469a10cf66723349980cae64f32318f4c6862b3111864c206072ff17d4bd85e32ed1744b905bf2db16b4b4859b2c91624b025782b79598aba5542a59508a725302939478a2a50c28193e89e24e826f935899a4c425d92c89524a124c123c90c47d23a11ac8c4459228111c87c435216108c8344112040ffc7ee3ee1f28f707a63ca1e08ee075e3a61ce8e507163821bc8dc06ce35e1aa8d3068633a1988ca063e3161868c105f62f31750b845b02cf1630af45682ab1510a6452028713f09d44d826312d094449023f11b08b444821b10908244021f80f787983ba1d40e587083721b00d3867832a18c0c185e82e21680af855829c14509e04cc25412108c043c20c0fd07a03b41c80db06903241820b8057829813a09404582080f207003381780aa04c02180e806202800f805801a00484d424611107f83b41b60c905b8294126083038817c09a03b014805c009ff2ff07f3bf7dfacfcd7e23eedf64fa97d03e5df1cf857be3dcded4f617ac3d3de8cf3d79a3cade44f197883c1ddfcef57763b8ddb4ed17643afdd6cead7523a6dd24e8974039ddcdce6572e394dc94e4171c38bdc4ce1d70a382dc04df96f8b7a1bbedd66e6b711b76db26d4b681b2ed8e6c2b5f1ae6d6a6b0b561a9ed4669eb4d1a56d2268cb441a0ecfe67ab3b19c6cda668b32197ecb6656b291936c9264532058f0c6f63331758a8c4b62130e5860c2760fb05981ac045fdafc97d2be05ebaf3d78cbbd5da2ead744b995c82e216feb765b6ad916b6b525a4ad0166eb2e592ac71628b0b5812be55e0ae756f2b55598ac355d2ac5550a9f54b2a35508a7b53929a54c0a575272915478a335152885430a0f50327f53e89eb4f127653a09c74df26d53589a34cd264531097f4bb25b52c895b4a92525280937497249523891348524051f08ef47323751a88cb46122e51608a744f225511888343d21c50d085f42ba13908a83c419a0a9042818407a018ffa7f43f59f88fb27d03e39ef8f6a7ac3d19e68f227883bf9dd8eda7643ad9d48e9274039b9cb8e4a71c3899c28e026f83779b98dba6d43659b08d726b03539a78d2a68c34199e8ce266832f9958c9c64531e18ccc5462130c183cc0c5fd2fa17acbc45d92e8171cb7c5b52d6168cb345912c41600aee56e2b29570aa654a2a094e0a5e52628e9450a1650227c93c09ce4de26a93309864ba25892a094049724712148f847323511848b044f22310f486842b21110648204071ff0fd87da3e41ed8f487923c01db8eb874a39c1c98e287023781b78d986ba3541a58d086723301938c7862a30c1818be85e42e91700b5c59c2c515e0acc5542a114c0a3c50c27d13a09ac4c4259128091c47c235116088c43421110408003ee1ee0f287703a61ca0e086e035e1a60ce86503161820bc85c02ce15e0aa853428813b09904a424011708704141f80f3076038c1b40d1064030016e0ae052827012608a04081e00de06602e815009604201c80c004e01e00a8030007099848421e0fd075836418e0b5051824410206f02e812c07202700a800bfe1fdefe67ef3f55f98fc37dd3ec5f50f9f7cb3e35f08f7b7b93da5ec0f577a73d15e78f337953c85e30f0f7833bf5de8eeb7713b65da0ec775f3ad5d58ea374d3a45d10e7f73b39b5cc8e5b7293925c80e377173895c38e137053805bf0df06f3b779baadcc6e1b6e9b62da86cfb659b1ad846bdb5c9ad2d606abb539a8ad3c699b4a9a42d18687b4199facf4675b3899b2cd0663b2f996acac651b269922c8964031dd8dcc6562e314d894c4161c30bd84cc1e60ab031806bfa5f8afa17bebd65e72f15778bb35d52e85730b8f5c3adf96eab6c5b1ad696a2b4859facd965ab2458dac4d614b0157c2bbd5ccadd56a2b2d584ab95582a9d53ca955462a0d4f4a71534297d4aca4d52228ed464a29510285d41ca054fe27cd3d49e14ec273d38c9bd4da26ad3449994c8261d2fc9754b6258d2b49514a424fd26c92d492246d22490948023dd1dc8e546e234d1948c145c22bd14c89d44a222d104879438219d0bc856426a111076832414a08102e80e4029ff0fe67ea3f09f60f9e7c63de9ed0f567a23cc9e40f0e77e3ba9db0ec675a3a89d20e7e7363969c90e367123849c00dee6ee3729b70da66ca3609ae0d5e6a634e9a50d1668233c99c0cce65e32a9934c8863b31918a4c406173071814bf85f32f51784bb05cf2e316f4b685ab2d11664b205872bf95d8ada5642ad9548a9254029b94b8a4a51c2899428a024f827793989ba4d426593089724b0253927c92c48d24211ec8e4469230115c89c44521e10cc85442120c103c80c3fd1fa8fb07c63da1e88f2077e3b61d68e907363921c48e006ee36e1b28d706a634a1a08ce065e32618e8c5061630217c8bc45d02df16b0b345882bb1590aa45402971470a144f827313509844b024f12308f446822b11108644202070ff87d83da1e40ed87483921c00db86b834a19c0c986283021780b785982ba1540a6050c274131094047c22c10d08203ec1e40eb07103641a00c705f82d815a0a404d824811208003b81b80ca05c0298128082038017809803a014005800a13108f84341f60e906b83141660a104781fc0da05b02480dc04a0130007fbbfb9fcafdd7ea3f2df84fb97d83e9df3cf957c63e0def4f717b43d7deacf4d7a23cede64f297903c5de1cf0577e3bcddd4ee176c3b3dd8cebd75a3aadd44e997483a1dcfce75736398dcb4e5172438fdc6ce2d712386dc24e0970037ddbdede66eeb751b96dc26dcb6c1b4ed9e6cab631b06d7a6b8b5a1abed566a6b511a76d32694b481a2ed0e682b3f19e6cea670b36199ecc665eb2d1956ca264cb241910c7f63b31b58c8c5b6293125880c37617309583ac14605b0097f2bf05f3af797aabcd5e22eed764ba95d02e5d71cb865beadd16d6b625acad4168eb3e59aacb1646b1a5892c25600af75772b955b8ad35652b05570aaf5532a75528a8b54129e54e0a6752f2955498a4351d28c5450a1f50b28354089fb4f927a53c09d74e727153789b34d5268533098f4c325f52e896b4b125652a094749f24d525892348d24452108ff47b23b51c88db46923251808b7457229513889344522050f086f43321750aa84c421a0e906282840fa05901a8043fd9fc8fd27e03eb9f38f8a7bc3d99ea8f427983c79e18efa7743b59d88eb27503a39cf8e6a72c3919c68e2270837f9bd8dda6e436d9b48d926c035b9ab8d4a69c3499a28d026783379998cba654326190cc74631314187cc2c60d30217ecbe45e92f0175cb9c5c52de16ccb545a12cc163cb0c57e2ba95b0ac655a2a89520a7e5362969490a3651228494009ee4ee27293709a64ca26092e095e4a624f125491848323d11c48d045f22b113488843b21910a484041720710147f83f41f58f887b23d01e38ef876a3ac1d18e687223881bf8dd86da3641ad8d4869234019b8cb864a31c1898c286022f81780b9c5bc2d51660b0c5742b11540a7c52c28d14209ec4e4269130095c49c24511e08cc45422110c083c40c1fe0fa87b03c61da0e8872037e1b60d686903361920c486002ee16e0b285702a614b0a104e426012708f045421810307d03c41d40e106c033c18c0be05a82b014609a04882200fe07603681900b6052024810006e02e012807002600a000c25e11d08583e41ce0d506182c413e08d03e81ac0b204701a808c021ffeff67f6bf91fb8fd37e53f05f70faf7d33e75f28f8b7c13de5ee0f677af3d55e98f4379d3cc5e50f1f78b3c35e08efb7793ba5dc0ed77673b15d78eb37553a85d30e8f74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b9bcaddc6e9b729b82db86d7b699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a62d2868fb459a1ad0467db3c99d2ce066bb33998acbc659b2a9942c98647b21d8fcc75636318d8b4c5162430fd86cc2d6123071826c0a600afe17debe65eeaf51798bc35dd2ec5750b9f5cb2e3570ab7c5b9ada96c2b585a7ad1967ab34595ac89632b115842bfd5ecaed5722b6d5a4ac95602add55caa554e2a4d514a8153c29bd4cca5d52a292d484a39518289d43ca15506280d3f49f14f4277d3ac9cd4e226ed3649a94d0265d31c9854be25cd2d49614ac253d28c93d49a24ad244919488241d1fc8f5476238d1b48d146422fd16c8ad452226d12488944021dd0dc86542e215109684241ca0c104e81e40aa0310067fa3f89fa0fbe7d63e69f10f767b23d49e80f2e78e3c29df0ee676a3b09d60e9e74639e9cd0e5672238c9c40e0e6fe37a9bb0dc66da3689b20d7e6b63569a90d366923449a00cee66e3329970ca664b32118e4c6062730f1854c186032fd17c4bd05df2eb1734b885bb2d916a4b405972c71614afa5742b59588ab25502a394f8a6a52c2919468a2250827f93d89da4e426d93489924c025b92b894a49d24a122c904479238119c8bc455226110c874431214107c82c40d2020fec7e63ea1f08f6079e3c61de8ed07563a21cc8e4070e37e1ba8db06c635a1a88d2067e3361968c906363121848c005ee2ef1730b745a82cb1610ae45602a714f0a5451828313d09c44d025f12b093448823b11908a444021710708143fa1f40f587883b21d00e386f836a1ac0d186683221880bf85d82da1640ad854829414109c04bc24c11d08a042c2040f907803a41c00d7067031417a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 8 0x15143c36342fb12b2a234b
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x3d3e7f2f8fc5e1f076fb5d7eb757a9d3e973b9bcce572791c7e2f1387c2e0f037fbedeef377badcee36fb6daed367b2d8ec35faed6eb357aad4ea34fa6d2e9347a2d0e833f9ecee73379acce632f96cae532792c8e431f8ec6e33178ac4e230f86c2e130581c05fefd7dbe5eef579bc5deed75ba5cee571b85bedd6db65aed569b459ecd65b258ec561b057ebd5dae56eb559ac55ead55aa54ea551a853e9d4da652e9549a451e8d45a250e8541a04fe7d3d9e4ee75399c4de6d359a4ce6531984be5d2d964ae55299449e4d259248e45219047e3d1d8e46e35198c45e2d158a44e25118843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562ad54a95429d4ca55228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c854220d0481401fcfc7d3e1ecf4793c1dcec753a1cce471381bcdc6d361acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c14090401c0c050200c0200
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0xf6fb3d7eaf479bc9dfef777b9d9ec747a1cfe5f1b0602
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x3dbecf5fabb3e9ec7a3afe7eb757a9d3f3797c9e3e9747c5e1e873f9dcde672fc1dfef72b93c8eef1f8dc5e277387c2e0f037fbedeef377badcee36fb6daed367b2d8ec35faed6eb357aad4ea34fa6d2e9347a2d0e833f9ecee73379acce632f96cae532792c8e431f8ec6e33178ac4e230f86c2e130782ede07017fbf5f6f97bbd5e6f177bb5d6e973b95c6e16fb75b6d96bb55a6d167b3596c963b1586c15faf576b95bad566b157ab556a953a9546a14fa7536994ba55269147a35168943a1506813f9f4f6793b9d4e671379b4d66933994c6612f974b6592b954a6512793496492391486411f8f476391b8d46631178b456291389446210f87436190b8542611078341609038140600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab552a550a75329548a351285409f4f275389b4d26530974b255289349245208f47235188b45225108743215088341205007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b050241007030140803017680200
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1945616063da672c813aa43206fb222ad585c369cacaa2592a8eb96310767c0d82c59b36eaf79a8238fba0521a0c4ba2301839fd389fbce1129a4b9da11d6e31624b75a5713ca9a8deb288bb7e250164bf67b67c4351a773d8250ef9a550e0b8c0260881df7359e3c20b26a33919b1a6cb0a1eba58d6536a851ddf2288b6618fa76399cb61c1d199b6dd5268e394580c860c6290a029f131973b5d923a1b8595176b2fd7d4c575593093485d31c85b4e0cf479cc9bf5bbed311481d2280d78e5b1080421009d505eb0a95d2dd2d28fb798f14a7d42bca055d4ef99646dc71682b360341b5e31b355bbed1207bcf29878605e120101afd9bcf9e50794521cccf8e36d89115c2ceb69d53296f393455bb107fb1df73bb2e1e84d1b8eb92c75cc2b06c5a611384810fa9a4eddf0492d15c6cc8cb61830e5dac2b09a50a8aed9043daf0a7c3be5ce3afe06908642ea1386fc92c87c2e641505416f7994b602eb91509c0c98b351a70ca6ab6aa974a23ee78d425a3055fb0e68ddacdee9c8c3fe894466322e088040f7fce680f484caa94e868c79bac689ad96b5d4faaaa57bcaa32e18a40d96ff9fda714d7a9dd764923ce71503a2f2f8940a067e4da7af18349e8ee56746db4c3882e5655a4e29d4978c9226db873f1d4e99cd8f0b4467dbf589839e595c342c310a026097ccc25eee81c9288e265c61aec05eaf15f574ca492375c7a1ad5843d9e33070d76ff4a4420f4c9e36e41684000
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x42cbd8c6f8cac0b3034d10fb58416f12dc17d75600398c3cc590718dac8b7054e117b98617f1ae019d862063c8b906f655c02e728cdd434c1b8454dc12b6b18d5c51132649ca38de23a760d5d460d799760fedac009d0529c28a9a32ce91e5a97a109f2477f1232e4dcd1936669da40b730429424af0e2c69cbba87b6b5f0467e92e044ccd9473ef51fbe48474e19e78912e4c50c51933c78d1b7371e8ff253748931e74efa26ded9c21a7a8a547dd5bf8a37f694acfdac7f94b00d3eaa9ea82612d4d4dd4939eb50fb275f19e22a828fa3d0919db48f7255e1961ea627f9b2039e85e847bab23949ce5ca0f7a97e13efad011f4d4b2c3feb60053c0b504f555475a527cd53f4a17e68892a5515274a4a78d33e4997a668829ca1e7c88eba37b126eeca0ed2f989e4ec90efa57c12ef2cc0fd3541ce909d344f5245d9921ca5524361a63dd08cf3d01c8e39f79116e6c60cd1d35c88d9bb3970213bddc41b7b09871c37e75e043b8b102f454c71b8a97a20582b434b7122e6acc3ac7d6c5f84a8093e0c50cf95740eed2bc07cf6780e5dda07439b3d99720c9d237770e30e3f1ce11a58bb4acac8adb1852bc136283980095f5c1736f105a83ed10d3302acabe316f62cbb0adba266c085aad00f35446da125cc5374615e5881265b342a1365052c619b22cecaaeb02a6be10ad03d820a5e0157418b3876d0b6b75a56f61555714b5b072d406ba03d754d5850d5c1150ab02d7a065c00
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x198581706c06694281c2e854c85b4e98d68643a9f51afa85435fbee5ebf7dcbd86c79cd0edb8fa93371fb6661af6ccc2c0b846033ba14061742a642da74c85b4e994fa8d7d4351afdf72f5fbee5ebf7dcbe876dc7d4edb8fdb3371fb6660ff6ccc2c0b836033ba14061742a642da74c85b4e994fa8d7d42a9afdf72f5fbee5ebf63ce6876dc7d4edb8fdb3371fb6661676ccc2c0b8360334a140e1742a642da74c85c321d4fa8d7d42a1afdf72f5fbee5ec363ce6876dc7d499b8fdb3371fb6661605c23019dd0a030ba153216d3a642da74ca8546bea1a8d7efb97afdf72f5fbee5f43b6e3e876dc7ed99b8fdb3307fb6661605c23019dd0a030ba153216d3a642da74ca7d46bea1a8d7efb97afdf72f5fbee5f43b6e3ea76dc7ed99b8fdb3307fb6661605c1b019dd0a030ba153216d3a642da74ca7d46bea15157efb97afdf72f5fb1e7343b6e3ea76dc7ed99b8fdb330b3b6661605c1b019a50a070ba153216d3a642e190ea7d46bea150d7efb97afdf72f61b1e7343b6e3ea4cdc7ed99b8fdb330b02e1180cee850185d0a990b69d3216d3a6542a35f50d46bf7dcbd7efb97afdf72fa1db71f43b6e3f6ccdc7ed9983fdb330b02e1180cee850185d0a990b69d3216d3a653ea35f50aa6bf7dcbd7efb97afdf72fa1db71f53b6e3f6ccdc7ed9983fdb330b02e0d80cee850185d0a990b69d3216d3a653ea35f50a8abf7dcbd7efb97afd8f39a1db71f5266e3f6ccdc7ed99859db
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x2b156aa54ca54f2752c97a12391486409e4ea71371b8d7152f178b4562913892411e8e87436188a44c26108642c15068240c0600ff7f3f5f8fb7d3e5f0f77b3d5e872793c5e0ef773b5d8eb753a5d0e773395c8e3c7385c0df2eb75b85a6d364ae562a951a8d369345a0cf6733598cb6532590466331588426130580bf5f2f5783ab32e570b71aad568b318ac5602ead2b4562a148a150265354548a351285409f4f524361a4d26530164b255289349246780e06a35188b04821108702a15080200801007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f6dcb85bda164b1b1d86bca85329144a04f27134984b251249047d0114884377104803f1f0f4783b1d0e470371b63c68331962c602fc40b45985c260f042713094482311084401f0f074381bba06430170b054281309044200fb459c180b0558d68070357c0803ae56c0159ac55eadd6aa752a5d2e8f439fcee6a769549a47238fc6a271387c2e0f037f3d9e4ef77badccde6db6daccd09b2984be5daed6eb357aad4ea34fa6d2e9347a2d09c73f9ecee73379acce632f96cae532792c8e431f8ec6e32158ac4c1f0f868240e0455c0e02ff7ebedf2f77abcde2ef76babcee772b8bbedf6eb6db2d76ab48e6cf66b2d91c562b0d81bd5eaeb6eb75a6c35dacd5aa896a752a8d429f4ea6d32974a0d31e8f46a28568742a0d027f3e9eaed753a9cce16cb59acd1653298abd5c00
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x2b156aa54ca54f2752c97a12391486409e94271371b8d7152f178b4562913892411e8e87436188a44c26108642c15068240c0600ff7f3f5f8fb7d3e5f0f77b3d5e872793c5e1708f3b5d8eb753a5d0e773395c8e3c7385c0df2eb75b85a6d364ae5696951a8d369345a0cf6733598cb6532590466331588426130580bf5f2f5783ab32e570b71af6a20b318ac5602ead2b4562a148a150265354548a351285409fe652437264d26530164b255289349246780e06a35188b04821108702ece1e0200801007f3f1f4f87b3d1e4f0773b1d4e873e4c7ce06f371b4d86b351a4d06733194c86331184c05f2f6dcb85bda164b1b1d86bfae5329144a04f27134984b251249047d0114884377104803f1f0f4783bdec6470371b44468331962c602fc40b45985c260f0427eacac482311084401f0f07439caba06430178e30c281309044200fb4460180b0558d68070357c0803ae41bb159ac55eadd6aa75259d2e8cab9fcee6a7649cba47238fc6a271387c2e0f037f1ddf4ef77badccde6db6daccd09b2984be5daed6eb357aad4ea34fa6d2e9347a2d09c73f9ecee73379acce632f96cae532792c8e431fb8c6e32158ac4c1f0f868240e0455c0e02ff7ebedf2f77abcde2ef76babcee772b8bbedf6eb6db2d76ab48e6cfbcb2d91c562b0d81bd5eaeb6eb7d96c35dacd5aa896a752e9d429f4ea6d32974a0d31e8f46a28568742a0d027f3e9eaed753a9cce16cb59acd1653298abd5c00
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0x8000000000000000000000000000000000000000000000000000000000000000000000023c000000000000000000000000000000000014000000000000000000000000000000000000000000000002248000000000000000000000000000000004001e00000000000000000000000000000000180000000000000000000000000024200000000000000000000000000000000000000000018000000000000000000000000000000000000019b00000d0000000000000000000000c800000000000000300000038200000000001b0000000000000000052c00000000004c00160000004c30000000000000000290c000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000600000000000000000e0000000000000c0000000000000000000000000000000000000000000000000000
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x3add4e97439fcee6f238fc4e1f0b83c0dfeef75b9856db6b07d94120702d76b759abd56a751a7d369749a3d1685e79fcf677399bcd6673197cb6572993c964720e2c763718dec5625b787c3361aed66ae07017fbf5f6f97bbd5e6f177bb5d58f73b95c6df6eb6db2d76ab4aed7566b2d916d62b0d81655eaeabd5d5a562ad54a9aaa9ea6a5a8d429f4ea6d32969d4e26e8f46a2a5e8742a0d027f3e4823d1d3a9cce114899acd10d3298a0d048196cb2572a94ca24f2692c92472290c823f1e8ec72371a8cc622f168ac52271288c421f0e86c32165d84c20b5068295cac5580c01fefe7ebf1f6fa7cbe1eef67abd08cf278bc084ee76bb1d6ea74ba1cee672b91c63570b81be316eb705cda6c8ac542914351a6d268b419ece66b3196ca64b2034c662b1186c260b017ebe5eaf01c0d5cae16e09042d1660558ac0040156f6bb3d8ebaa3aaa6e9a9146a250a813fcce5f2b929a4ca638a964aa51269248efb7bbc46a3117b8dba210fb4d9a1363b0d7a00fe7e3e9f0f67a3c9e0ee763a9d0e7a0389c0de6e369b0d66a349a0ce6632990c66230980be5ec5970b7882c9630b84c1e08a652289409e4e26930964a249208f74229108770209007e3e1e8f077681c8e06e36b18d06632af8c05f5c168b2b358abd584f54128904622108803e1e0e87293480c8602f440a8502612088401f3c9d830160a9bcd80e0699810073097cbba3c6c7d9eb752a54f5deb54f214e4541d0982c1b
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x2f97abc5df6573d85bf5c23d6eaf53a6b057ab95bd2e884153d0e7f3b9bcce5a8942a0e5727909c4df1b8a984bf0d2a9449eff7dbdde6ef75b9dc6df6db5da6cf6484d86bf5dadd66af55a9d469f4da5d268f45a107e7f3d9d37e6f346ccc65cd2683399b2591c863f1d8dc662f1589c461f0c58c260f0454c0e02ff7ebedf2f64c075e2ef7623dd2e77221dc2de4006db07a3c1d8eace38b2832c762b0d82bf5eae82c5a2cacd62ae28aad52a752a8d4014200fd32974a0d86a8f460bd1286140984a7f3e9ecf2773a9cce26f369acd2673298cc25f2e96cb2572a94ca24f2692c92472290c823f1e8ef1e371ae24622fc2e0f02271288c421f0e86c32170a84c220f06d8c12070204c01fefe7ebf1f6fa7cbe1eef67ae81e6f278e71deeeccbb1d796cae5326e672b91c6e270b81bede6eb71b6dac2b61aed66ab51a6d268b419ecebd5e596ca64dd410c662dc586c2b75b57f6bb55a6d0bab32e2c8b65aad166b25881eb95bad2b156aaab2a14ea652a91474fa75353e9e4ed26909a4cd140c96a1506809248a411e8e46a31168a44a210e8642815068240a00fe7e3e9f0f67a3c9e0ee763a9d0e672389c2386e36c64d66a8b456280432990c66230980be5e2e970b65a2cc14ae562ac04a652289409e4e2680c964a24921e84622911e04220bb47e3e753a5d0e71c8086e361a8d06632188c05e2e00364562a148044e2612890462210b35981e0e87190c70c86188160ab058000
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0x3ffff68fffdfffeed87ffdff9dd90afe3bf1cd8ffffffffed8fffddffeed87ffdffce6c857e1df8e647ffefffff6c3ffeefef76c2ffcefe73600010
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x40000000001000000000040000000001000000001000000000004000000005800000000010000000106000000000040000000598000000106000000000040000000598000000000100000000004000000000100000000004000015002800000000100000000001000000000040001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001001500000a00000000040000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000008500000000400000000010000000000400000000010000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000005980000002a0154000015002800000000100000000004000015002800000000100000000001000000000040001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001000000000040150000028000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000000400000000010000000010000000000400000000010000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000005980000002a01540000150028000000001000000000040000000000000415000800080000010000000000400015000280000000010000000000400015000280002a0001540000000001001500000a0000000004000000000100000000004015000002800000000100000000004040000000009500000080000000004040000000001000000000850000000040000000001000000000040000000001000000001000000000004000000005800000000010000000106000000005800000000010000000106000000000040000000598000000106000000020914000000000100000000004000015002800000000100000000004000000000940001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001001500000a0000000004000000000100000000004040000000009500000080000000004040000000009500000080000000004040000000001000000000850000000040000000001000000000040000000001000000001000000000004000000005800000000010000000106000000000040000000598000000106000000000040000000598000000000100000000004000000000100000000004000015002800000000100000000001000000000040001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001001500000a00000000040000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000008500000000400000000010000000000400000000010000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000005980000002a0154000015002800000000100000000004000000000000041500080008000001000000000040001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001000000000040150000028000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000000400000000010000000010000000000400000000010000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000005980000002a01540000150028000000001000000000040000000000000415000800080000010000000000400015000280000000010000000000400015000280002a0001540000000001001500000a0000000004000000000100000000004040000000009500000080000000004040000000009500000080000000004040000000001000000000850000000040000000001000000000040000000001000000001000000000004000000005800000000010000000106000000005800000000010000000106000000000040000000598000000000100000000004000000000100000000004000015002800000000100000000004000000000940001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001001500000a00000000040000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000008500000000400000000010000000000400000000010000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000005980000002a0154000015002800000000100000000004000015002800000000100000000001000000000040001500028000000001000000000040001500028000000001000000000040000000001000000000040000000001001500000a00000000040000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000000400000000010000000010000000000400000000010000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000005980000002a01540000150028000000001000000000040000000000000415000800080000010000000000400015000280000000010000000000400015000280002a0001540015000028000000001000000000040000000001000000000040150000028000000001000000000040400000000095000000800000000040400000000000000000109500000020400000000010000000000400000000010000000010000000000040000000058000000010000000000040000000058000000000100000001060000000000400000005980000001060000000000400000020995000000000040000150028000000001000000000040000000009400015000280000000010000000000400015000280000000010000000000400015000280002a0001540000000001001500000a000000000400000000010000000000404000000000950000008000000000404000000000950000008000000000404000000000100000000085000000000a4400000000000900002a000005402a000015001000000020201000000020994000002a000150002a001400046a0000014020910000006a000000502a0054000042000000002a000054000840000000000000000100000940082a01500002
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 14 0x2c003850000084f000084fe14084fe13e01da13484d6134848613684b212d84e800b01da13484da132848a13584b612e84e400b01da13484da132848e13484b212f84e400b000000085000010000001000213f0004000002c003000213f84fa13f850214084fe13e00000000000000000000185021400004000002c002000214084fa140850213f84fe13e002c002000613f84fa140850213e850213e002c002000214084fe13f850213e850213e000000000000018500000000613e0008000002c003850213f850214084f400084fe13e002c003850214084f800084f400084fe13e002c003850214084f800084f400084fe13e002c002000214084f800084fa14084fe13e002c002000000084f614084fe14084fe13e002c003850214084fa14084fe14084fe13e000000000000000000000850000285000000000000000000185000000002140000400000000018500000000000000000008500001
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 14 0x838402c005800084ae11583fe0e9834e0bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059047d10fa4000756597156251a136e49d10000000000000000000000000000000000000000000000000000000000000000000000258082c105800074ad91453f90e833488bc0000000000000000000000000000000000000000000000000000000000000000000000758406400c8000843e0de82ae079811e01577809db56380002ec97630754d8764e43ab278452d0a580007aadc1666016ea51511bd350586a735800011b08d935151b25879a8a79846dd503c00034c9a65195938982f0cad1c819d5762c0000ed876c2c88ed84a39645
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0x6be6bd6bc6bb6ba6b96b86b76b66b588f88e88d88c88b88a889888887886885a5fa5ea5da5ca5ba5aa59a58a57a56a55a54a53a52a51a50a4fa4ea4da4ca4ba4aa49a48a47a46a45a44a43a42a41a40a3fa3ea3da3ca3ba3aa39a38a37a3685a85985885785685585485385285185084f84ea28a27a26a25a24a23a22a21a20a1fa1ea1da1ca1ba1aa19a18a17a16a15a14a13a12a11a10a0fa0ea0da0ca0ba0aa09a08a07a06a05a04a03a02a01bdbbdabd9bd8bd79fb9fa9f99f89f79f69f5bcfbcebcdbccbcbbcabc9bc8bc7da1da0d9fd9ed9dd9cd9bbbfd99d98d97d96d95d94d93d92d91d90d8fd8ed8df67f66f65f64f63f62f61f60f5ff5ef5dd81d80d7fd7ed7dd7cd7bd7ad79d78d77d76d75d74d73d72d71d70d6fb93b92b91b90b8fb8eb8db8cb8bb8ab89b88b87b86b85b84b83b82b81b80b7fb7eb7db7cb7bb7ab79b78b7799b99a99999899799699599499399299199098f98e98d98c98b98a989b63b62b61b60b5fb5eb5db5c98097f97e97d97c97b97a97997897797697597497397297197096f96e96d79179078f78e78d78c78b78a7897887873d03cf3ce3cd3cc1f01ef1ee1ed1ec1eb1ea1e91e81e71e61e51e41e33bd3bc3bb3ba3b93b83b73b659058f58e58d58c58b58a5895885873ab3aa3a93a83a758158057f57e57d57c3a039f39e39d39c39b39a39939839739639539439339239139038f38e56856756656556456356256156055f55e55d55c55b55a55955855755673072f72e72d72c72b72a72972872772672572472372272172054454354254154053f53e53d53c53b53a53971371271171070f70e70d70c70b70a7097087077067057047037027017006ff6fe6fd6fc6fb6fa6f98d36f76f66f56f46f36f26f16f06ef6ee6ed6ec51050f50e50d50c50b50a6e46e35075065055045035025015003246d96d86d76d66d58af8ae8ad8ac8ab8aa8a96cd6cc6cb6ca6c96c86c76c66c56c46c36c26c16c06bf1d11c618f16715b15214a13d0ef0b509e08507205503a0261f601601b
def alpha (i : Fin 10) : ℕ := alphaCode i.val
def beta (j : Fin 475) : ℕ := betaCode j.val
def colour (e : Fin 10 × Fin 475) : Fin 4256 := Fin.ofNat 4256 (alpha e.1+beta e.2)
def pivotCell (g : Fin 4256) : Fin 10 × Fin 475 := finProdFinEquiv.symm (Fin.ofNat 4750 (pivotCode g.val))
def freeCell (d : Fin 494) : Fin 10 × Fin 475 := finProdFinEquiv.symm (Fin.ofNat 4750 (freeCode d.val))
private def opposite (d : Fin 494) : Fin 10 × Fin 475 := finProdFinEquiv.symm (Fin.ofNat 4750 (negativeCode d.val))
private def forward : Fin 4256 ⊕ Fin 494 → Fin 10 × Fin 475 := Sum.elim pivotCell freeCell
private def backward (e : Fin 10 × Fin 475) : Fin 4256 ⊕ Fin 494 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<4256 then .inl (Fin.ofNat 4256 i) else .inr (Fin.ofNat 494 (i-4256))
private abbrev pivotInversePred (i : Fin 4256) : Prop :=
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
private def pivotInverseUntil4256 : CriticalFifthIdentity.Read pivotInversePred 4256 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4200) 56 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 4256) : pivotInversePred i := pivotInverseUntil4256.holds i i.isLt
private abbrev freeInversePred (i : Fin 494) : Prop :=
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
private def freeInverseUntil494 : CriticalFifthIdentity.Read freeInversePred 494 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil448) 46 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem freeInverse (i : Fin 494) : freeInversePred i := freeInverseUntil494.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 4256 ⊕ Fin 494) ≃ (Fin 10 × Fin 475) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)
private abbrev pivotColourPred (i : Fin 4256) : Prop :=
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
private def pivotColourUntil4256 : CriticalFifthIdentity.Read pivotColourPred 4256 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4200) 56 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 4256) : pivotColourPred i := pivotColourUntil4256.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 4256) : colour (pos (.inl g))=g := pivotColour g
def norm (d : Fin 494) (l : Fin 11) : ZMod 8513 := B475Numbers.data.normal d l
def probe (l : Fin 11) : Fin 494 := Fin.ofNat 494 (probeCode l.val)
def ch (c : Fin 20) : Fin 494 := Fin.ofNat 494 (chordCode c.val)
def cycles (d : Fin 494) (c : Fin 20) : ZMod 8513 :=
  let v := cycleCode (d.val*20+c.val)
  if v=2 then -1 else (v : ZMod 8513)
def arm (i : Fin 10) (c : Fin 20) : ZMod 8513 := (armCode (c.val*10+i.val) : ZMod 8513)
def recov (c : Fin 20) (i : Fin 10) : ZMod 8513 := (recCode (c.val*10+i.val) : ZMod 8513)
private def tree (t : Fin 474) : Fin 494 := Fin.ofNat 494 (treeCode t.val)
private def forestForward : Fin 474 ⊕ Fin 20 → Fin 494 := Sum.elim tree ch
private def forestBack (e : Fin 494) : Fin 474 ⊕ Fin 20 :=
  let j := forestInverse e.val
  if j<474 then .inl (Fin.ofNat 474 j) else .inr (Fin.ofNat 20 (j-474))
private abbrev treeInversePred (i : Fin 474) : Prop :=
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
private def treeInverseUntil474 : CriticalFifthIdentity.Read treeInversePred 474 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil450) 24 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 474) : treeInversePred i := treeInverseUntil474.holds i i.isLt
private abbrev chordInversePred (i : Fin 20) : Prop :=
  forestBack (forestForward (.inr i))=.inr i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordInverse : ∀ i, chordInversePred i := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem forestLeft : Function.LeftInverse forestBack forestForward := by
  rintro (t|c)
  · exact treeInverse t
  · exact chordInverse c
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def forest : (Fin 474 ⊕ Fin 20) ≃ Fin 494 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)
private def height (v : Fin 475) : ℕ := label v.val
private def stop (v : Fin 475) : ℕ := finish v.val
private def parent (v : Fin 475) : Fin 475 := Fin.ofNat 475 (parentCode v.val)
private def prev (v : Fin 475) : Fin 475 := Fin.ofNat 475 (prevCode v.val)
private def jumps (v : Fin 475) : ℕ := jumpCode v.val
private def child (t : Fin 474) : Fin 475 := Fin.ofNat 475 (childCode t.val)
private def down (t : Fin 474) : Bool := downCode t.val==1
private def head (d : Fin 494) : Fin 475 := (freeCell d).2
private def tail (d : Fin 494) : Fin 475 := (opposite d).2
private abbrev heightInvPred (v : Fin 475) : Prop :=
  Fin.ofNat 475 (dfsCode (height v))=v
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
private def heightInvUntil475 : CriticalFifthIdentity.Read heightInvPred 475 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil450) 25 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 475) : heightInvPred v := heightInvUntil475.holds v v.isLt
private abbrev childInvOkPred (t : Fin 474) : Prop :=
  Fin.ofNat 474 (childInv (child t).val)=t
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
private def childInvOkUntil474 : CriticalFifthIdentity.Read childInvOkPred 474 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil450) 24 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 474) : childInvOkPred t := childInvOkUntil474.holds t t.isLt
private abbrev verticesPred (v : Fin 475) : Prop :=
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
private def verticesUntil475 : CriticalFifthIdentity.Read verticesPred 475 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil448) 27 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 475) : verticesPred v := verticesUntil475.holds v v.isLt
private abbrev edgesPred (t : Fin 474) : Prop :=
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
private def edgesUntil474 : CriticalFifthIdentity.Read edgesPred 474 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil440) 34 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 474) : edgesPred t := edgesUntil474.holds t t.isLt
private abbrev treeRowsPred (t : Fin 474) : Prop :=
  ∀ c : Fin 20, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 8513) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 8513) height stop child down t (tail (ch c)))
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
private def treeRowsUntil474 : CriticalFifthIdentity.Read treeRowsPred 474 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil472) 2 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 474) : treeRowsPred t := treeRowsUntil474.holds t t.isLt
private abbrev chordRowsPred (c : Fin 20) : Prop :=
  ∀ j : Fin 20, cycles (ch c) j=if c=j then 1 else 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordRowsUntil12 : CriticalFifthIdentity.Read chordRowsPred 12 :=
  CriticalFifthIdentity.extend chordRowsPred (CriticalFifthIdentity.start chordRowsPred) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordRowsUntil20 : CriticalFifthIdentity.Read chordRowsPred 20 :=
  CriticalFifthIdentity.extend chordRowsPred (chordRowsUntil12) 8 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordRows (c : Fin 20) : chordRowsPred c := chordRowsUntil20.holds c c.isLt
private abbrev oppositeOkPred (d : Fin 494) : Prop :=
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
private def oppositeOkUntil494 : CriticalFifthIdentity.Read oppositeOkPred 494 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil480) 14 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 494) : oppositeOkPred d := oppositeOkUntil494.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 494 → ZMod 8513)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 8513)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 494) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 475 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 475 => Fin.ofNat 474 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 20, arm i c=CriticalFifthIdentity.fold 494 (fun k =>
    let d := Fin.ofNat 494 k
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
theorem readArms (i : Fin 10) (c : Fin 20) : arm i c=
    ∑ d,((if (pos (.inr d)).1=i then 1 else 0)-(if (pos (.inl (colour (pos (.inr d))))).1=i then 1 else 0))*cycles d c := by
  rw [CriticalFifthIdentity.sum_as_fold]
  simpa only [oppositeOk,show ∀ e, freeCell e=pos (.inr e) from fun _ => rfl] using armNumerals i c
private abbrev chordNumeralsPred (c : Fin 20) : Prop :=
  ∀ j : Fin 20, (if c=j then (1:ZMod 8513) else 0)=
    CriticalFifthIdentity.fold 10 (fun k => recov c (Fin.ofNat 10 k)*arm (Fin.ofNat 10 k) j)+
    CriticalFifthIdentity.fold 11 (fun k => norm (ch c) (Fin.ofNat 11 k)*cycles (probe (Fin.ofNat 11 k)) j)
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
private def chordNumeralsUntil20 : CriticalFifthIdentity.Read chordNumeralsPred 20 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil18) 2 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordNumerals (c : Fin 20) : chordNumeralsPred c := chordNumeralsUntil20.holds c c.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem chordEq (c j : Fin 20) : (if c=j then (1:ZMod 8513) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j
private abbrev normNumeralsPred (d : Fin 494) : Prop :=
  ∀ l : Fin 11, norm d l=CriticalFifthIdentity.fold 20
    (fun k => cycles d (Fin.ofNat 20 k)*norm (ch (Fin.ofNat 20 k)) l)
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
private def normNumeralsUntil494 : CriticalFifthIdentity.Read normNumeralsPred 494 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil492) 2 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 494) : normNumeralsPred d := normNumeralsUntil494.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 494) (l : Fin 11) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 475 → ZMod 8513)
    (zero : ∀ g : Fin 4256,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 475) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 8513) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e
end B475Physical
namespace B475Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 475 → ZMod 8513)
    (zero : ∀ g : Fin 4256,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 11 → ZMod 8513,∀ d : Fin 494,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 8513) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col
end B475Physical

end

section

namespace B475Physical
open CriticalOrbitVerifier
def chart : Chart 8513 10 475 4256 11 494 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity
end B475Physical
namespace Friedland475
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
local instance : Fact (Nat.Prime 8513) := ⟨by norm_num⟩
private abbrev projectedColor (d : Fin 494) : Prop :=
  B475Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=4256) B475Physical.chart.α B475Physical.chart.β (B475Physical.chart.pos (.inr d))).val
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
private def colorThrough494 : CriticalFifthIdentity.Read projectedColor 494 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough480) 14 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private theorem colors (d : Fin 494) : projectedColor d := colorThrough494.holds d d.isLt
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,475,4161] 4256 :=
  B475Numbers.rank_from_chart B475Physical.chart colors (fun _ _ => rfl)
end Friedland475

end

end CaseTop475

namespace Friedland475

theorem rank : Arxiv.«0805.3777».IsGenericRank [10,475,4161] 4256 :=
  CaseTop475.Friedland475.rank

end Friedland475
