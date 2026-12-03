import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Complex generic rank of 10 by 511 by 4466 tensors

The first two factors use a cyclic orbit over the field of order 9157.
A spanning forest reduces the physical equations in 532 free matrix
cells to 13 independent normals. Leading-coefficient extraction proves
ordinary tangent injectivity for 40 successive marks. The explicit
short-packet inverse certificates give the necessary marked tangents,
and common specialization assembles them into a spanning witness at
the dimension-count ceiling 4578.
-/

namespace CaseTop511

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

namespace B511Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (oneAt flat flat_lt)
local instance : Fact (Nat.Prime 9157) := ⟨by norm_num⟩
private def normalWordsPage0 : Array ℕ := #[
  0x8f123c48f100000000000000000000023c40000000,
  0x23c48f123c48f123c48f123c400000018f100000000001,
  0x1000000000000008f123c48f123c400000000000000,
  0x10004001000400100040018f123c4000000000023c4,
  0x400000023c4000000000000018f100000000000,
  0x23c48f123c48f10000000000000000000000000,
  0x40010004001000400100023c4000400000023c4,
  0x23c40000000000000000000010000000]
private def normalWordsPage1 : Array ℕ := #[
  0x400100040010004000000000000000000000000,
  0x1000000000000008f123c48f123c400000000000000,
  0x23c28f0e3c38f0e3c38f10000000800200000000000001,
  0x23c48f123c48f100000000000000000000000000000000,
  0x100040010004001000000000000008f100000000000,
  0x100040010004001000400000040000000000,
  0x8f1000000000000000000000000000000000004000,
  0x8f1000000040000000000]
private def normalWordsPage2 : Array ℕ := #[
  0x4001000000000000000000000,
  0x8f123c48f123c4000000000000000000000,
  0x23c4000000000000000000000000400000000008f10000,
  0x23c48f123c400000000000000000400100000000000000,
  0x30008002000800200040008f123c400000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000]
private def normalWordsPage3 : Array ℕ := #[
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x400100040010004001000000000000000000000,
  0x8f123c48f123c40000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000]
private def normalWordsPage4 : Array ℕ := #[
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x400100040010008002000000000000000000000,
  0x8f123c48f123c48f123c4000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage5 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000]
private def normalWordsPage6 : Array ℕ := #[
  0x40018f100000000000,
  0x23c48f123c48f100000000000000000000040000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x100000000000000]
private def normalWordsPage7 : Array ℕ := #[
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000,
  0x40018f100000000000,
  0x23c48f123c48f100000000000000000000040000000000,
  0x23c48f123c4000000000000000000000,
  0x100040010004001000000000000000000000,
  0x23c48f100000000000000000000023c40000000]
private def normalWordsPage8 : Array ℕ := #[
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x23c4000000000000000000000000400100000008f10000,
  0x8f123c48f123c48f123c400000018f100000004001,
  0x10004001000400100040018f123c3000400000023c3,
  0x1,
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000]
private def normalWordsPage9 : Array ℕ := #[
  0x8f1000000000008f123c400023c400040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x10000000000000000000008f123c4000000000023c4]
private def normalWordsPage10 : Array ℕ := #[
  0x1,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000]
private def normalWordsPage11 : Array ℕ := #[
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000]
private def normalWordsPage12 : Array ℕ := #[
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000]
private def normalWordsPage13 : Array ℕ := #[
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000]
private def normalWordsPage14 : Array ℕ := #[
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000]
private def normalWordsPage15 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000]
private def normalWordsPage16 : Array ℕ := #[
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000]
private def normalWordsPage17 : Array ℕ := #[
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage18 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000]
private def normalWordsPage19 : Array ℕ := #[
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000]
private def normalWordsPage20 : Array ℕ := #[
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x400100040010008002000000000000000000000,
  0x8f123c48f123c48f123c4000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000]
private def normalWordsPage21 : Array ℕ := #[
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000,
  0x40018f100000000000,
  0x23c48f123c48f100000000000000000000040000000000,
  0x40000000000000000000000000000000]
private def normalWordsPage22 : Array ℕ := #[
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000]
private def normalWordsPage23 : Array ℕ := #[
  0x40018f100000000000,
  0x23c48f123c48f100000000000000000000040000000000,
  0x23c48f123c4000000000000000000000,
  0x100040010004001000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x23c4000000000000000000000000400100000008f10000]
private def normalWordsPage24 : Array ℕ := #[
  0x8f123c48f123c48f123c400000018f100000004001,
  0x10004001000400100040018f123c3000400000023c3,
  0x1,
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000,
  0x8f1000000000008f123c400023c400040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000]
private def normalWordsPage25 : Array ℕ := #[
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x10000000000000000000008f123c4000000000023c4,
  0x1,
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000]
private def normalWordsPage26 : Array ℕ := #[
  0x8f1000000000008f123c400023c400040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x10000000000000000000008f123c4000000000023c4]
private def normalWordsPage27 : Array ℕ := #[
  0x1,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000]
private def normalWordsPage28 : Array ℕ := #[
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000]
private def normalWordsPage29 : Array ℕ := #[
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000]
private def normalWordsPage30 : Array ℕ := #[
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage31 : Array ℕ := #[
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000]
private def normalWordsPage32 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000]
private def normalWordsPage33 : Array ℕ := #[
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000]
private def normalWordsPage34 : Array ℕ := #[
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage35 : Array ℕ := #[
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x400100040010008002000000000000000000000,
  0x8f123c48f123c48f123c4000000000000000000000]
private def normalWordsPage36 : Array ℕ := #[
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001]
private def normalWordsPage37 : Array ℕ := #[
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000,
  0x23c48f123c48f123c40000000000400100000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000]
private def normalWordsPage38 : Array ℕ := #[
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000,
  0x40018f100000000000,
  0x23c48f123c48f100000000000000000000040000000000,
  0x23c48f123c4000000000000000000000]
private def normalWordsPage39 : Array ℕ := #[
  0x100040010004001000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x23c4000000000000000000000000400100000008f10000,
  0x8f123c48f123c48f123c400000018f100000004001,
  0x10004001000400100040018f123c3000400000023c3,
  0x1]
private def normalWordsPage40 : Array ℕ := #[
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000,
  0x8f1000000000008f123c400023c400040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000]
private def normalWordsPage41 : Array ℕ := #[
  0x4000,
  0x10000000000000000000008f123c4000000000023c4,
  0x1,
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000,
  0x8f1000000000008f123c400023c400040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000]
private def normalWordsPage42 : Array ℕ := #[
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x10000000000000000000008f123c4000000000023c4,
  0x1,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000]
private def normalWordsPage43 : Array ℕ := #[
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000]
private def normalWordsPage44 : Array ℕ := #[
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000]
private def normalWordsPage45 : Array ℕ := #[
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000]
private def normalWordsPage46 : Array ℕ := #[
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000]
private def normalWordsPage47 : Array ℕ := #[
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage48 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x40018f100000000000,
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage49 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000]
private def normalWordsPage50 : Array ℕ := #[
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000]
private def normalWordsPage51 : Array ℕ := #[
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x400100040010004001000000000000000000000,
  0x8f123c48f123c40000000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000]
private def normalWordsPage52 : Array ℕ := #[
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000,
  0x23c48f123c48f123c40000000000400100000000000000]
private def normalWordsPage53 : Array ℕ := #[
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001]
private def normalWordsPage54 : Array ℕ := #[
  0x23c4000400000023c4,
  0x10004001000400100040018f123c400000000000000,
  0x40018f100000000000,
  0x23c48f123c48f100000000000000000000040000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x23c48f100000000000000000000023c40000000,
  0x1000400100040000000000000000000000010000000]
private def normalWordsPage55 : Array ℕ := #[
  0x8f123c400000000000000,
  0x100000000000000,
  0x23c48f123c48f123c48f123c400040018f100000000001,
  0x10004001000400100040018f123c3000400000023c3,
  0x1,
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000,
  0x8f1000000000008f123c400023c400040000000000]
private def normalWordsPage56 : Array ℕ := #[
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x8f123c400000000000000,
  0x23c4000000000000000000000000400100000008f10000,
  0x4000,
  0x10000000000000000000008f123c4000000000023c4,
  0x1]
private def normalWordsPage57 : Array ℕ := #[
  0x40018f100000000000,
  0x23c400023c48f123c40000000000000100000000000000,
  0x8f1000000000008f123c400023c400040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000]
private def normalWordsPage58 : Array ℕ := #[
  0x4000,
  0x10000000000000000000008f123c4000000000023c4,
  0x1,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000]
private def normalWordsPage59 : Array ℕ := #[
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000]
private def normalWordsPage60 : Array ℕ := #[
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x1000400100040000000000000000000000010000000,
  0x23c48f123c400000000000000000000000000000000000,
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000]
private def normalWordsPage61 : Array ℕ := #[
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x23c48f123c48f123c48f1000000000000000000,
  0x23c48f1000000000000000000000400000040000000000,
  0x1000000000000000000000,
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000]
private def normalWordsPage62 : Array ℕ := #[
  0x400100000000000000000000000000008f10000,
  0x4000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000,
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000]
private def normalWordsPage63 : Array ℕ := #[
  0x10004000000000000023c40000000,
  0x10000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x23c38f0e3c38f0e3c38f10000000400100000000000000,
  0x30008002000800200040008f0e3c300000000000000,
  0x40018f100000000000]
private def normalWordsPage64 : Array ℕ := #[
  0x40000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000,
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000]
private def normalWordsPage65 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000,
  0x8f123c400000000000000,
  0x100000000000000,
  0x400000000000000000,
  0x23c48f123c48f123c48f123c4000000000000000000000,
  0x1000000000000000000000,
  0x4000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage66 : Array ℕ := #[
  0x40000000000000000000000000000000,
  0x100000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000]
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55,normalWordsPage56,normalWordsPage57,normalWordsPage58,normalWordsPage59,normalWordsPage60,normalWordsPage61,normalWordsPage62,normalWordsPage63,normalWordsPage64,normalWordsPage65,normalWordsPage66]
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def annWordsPage0 : Array ℕ := #[
  0x14a200435801cc539348980f4d9e95cb86d63b756027bba0db2c9d8383388d7027e18f38cc91fd43d019b31b601377d007435de1b1249c8ef64b82168b490fe4b80b916e0917d26884f11c1cf98311a29d67946740ea01b9718c9db69f1aea757a1da4218f74887e0013889ef424b9c744f4523b6b523935ece0162ed60466d810ba7031b6807013a20fd21381cfd434590d72516301608a59c6a2949aab5ab9a48393917f473c13b7269ec8417d58d8d34e2544a0ce781905c56be57fe3d3d0151d4029555298fc0da8e5a49a94f403b05fd40c08b86811bee48f220a0c102e5308631f318881846d02e249bd53b7958a8e877075d01d237f007c2a965222217084ee055a0a015c3d3f17f2e01d538dc161379dfd1b70c9a5cfd58632880907489e2087858093fcce8e7ea04ec4f10fb26adc8a60e400f944716ef5b99df0261c0da8c6981f3a4d58130651f94014a2e34a599b6ad14827cfce3313ac933119d58967060cf4f34f0d209470c63ed0a979ecead27a513952c8d31392d15d6819e4e1d4c0086368f2f5d447f320dcc262e6943379f854a45982464d0c65f11bc37f67e503631f90ae6a496f15f0cd8e389c9c6790114d8370c1681dd8ea0cc1ef469ad93468f15e332e483e7f6165818b63a8155011c35fd332760c18200c9bca892ddc177302b0021d0312a4c844748933c7cf908a24be13f541a23029ccb1d583035a1b1830e87484f22704e774ecdfcb5cf06bb5d3c401842cdff76c546264d847a5aa8c1421686e141fcc8086fd6fd27f0b3539c96df213cabc58c9c4c275d50e7db1da527797c910a5584217009d0671c852b85d7c6d207e8003848c161c857818d90e1f343ec12717b736b53d8157c5e773e45723805cf46544e96135937c4e15a082f7db9a2efcd0622ca2871cb40045d345c21dde37f4e3a3291f7dab552e44f66f441185a8d3916099067840ce5900940f613b622831b05835ef1b3b8320b6665e06a379a523c3814da65d303431656276159164641fd90e436db666bb4c196405da06ec5d7002f5585064215d02a106049e1f5237408ba8a1d0b33ccda233c78e508024b6828b952f54110a1119113d1b11b0f5c31d8889f603438dca323a8d34a0ddd55d2524a471f689090e6144f73a5efb7f9c5d9510092983ede0c7511ef56430d2b756866f7655c6a8cc507435b54a36f6cea682b97e93c363a28d68ce9383418f23dc2564d68e8770cd6935e9030020b41834ba60c9544c13b263cd2c0d0d8b878d0a7d84dd109,
  0x40004f1de057348e9e760d664042a09624ccf9c16c4e3d80c0a4b85a0c22641c1716f95856603999a306c0e031b54c7843416b707239387b95ac65256e12e9c1b5136027e130a1e95cf881c52487d6756877088b98be5ce4e5e45d8bb47955f1c1e29bb1458cb2236dc5d311d1b590e6d76a44d91862e64fcd15142bd50609a0227a1ef24ccf5d18a0dba6a7de187c9e3780d7c19e12922fc2bfcde47aae1e327891f728e110c642d12e21e9acd18dda066f65d848641f3f69eda8c4cd5b726974c7b22941ee4b85711654a101176d2568a51c5035958507f2821606e9f7f10d812f59908b97fc802a6aa04f760f84491d21a723cc829d1981b225e443814bed3773fb5756181c8c5393d83584cc38c2e5959d24a2308464d42132d9f9a0d805a7361c6ab3058a8a650405243263767c39bc87aa10b919ec9711020e2727b544061122fc732c01a3a10deb5048eb18ba16031af9d4812b06013a59b0e30a881a3344538837812522216371b1d8c332411d96cf4adc8e7167a660d7e6134c9d860e860f64c844377cd86037c8e198a648da337dffd560570c65f155788220e44cf9c0a68d9c8d691593271c99e417b97f54730c8c2d50ad05210e9f3eb86805e8c86e5b4c7412c5891f34bde18114d3832b110e600d16005eb0c236b5cbe41312153047e1147a2602e0928d2966e9d616ae1b6d54ddd0d320c3bd018218f86c63802bbcfee50c447b8d68a4515ad85c1c8e247008c6c54ead34258c0b5825e45428c18f822b157ff2f48db6564c13c52587b1739d56558c996332b54498380e331d1a29d46788987d606dd135553856088b10ac089386287b5897421024314244c1968a22b159221b54c45b849bf6a45c227de949623c4a58135d6d27710bb1767c4de8a85f582c441a511f509e8e5cf9a46586930049aa1849058c68d80426d7067346e11f7386014b32a1eb46ce4a4d1c5c3dd2bbc1008ad53418e00f7f385d6de1f2cd8f5a6c94305654432e3c91c2fa59064dc5d915cdd1f52b9958177608591ca615461717133fa0b585380d6111490890e59f7f4489bfc1a48ae44964abb5bac8703c6de1c1819a9b336d2cc6174271630c38f0b34a5d01884340bfc12e15683fc618811a5e7e23084ac52c2ec5fff07f9f90868d4d951a5672156079a79f02ca6d1a3158231d6d51da1a018d50011de92270119ed26e55b8a67a014a811a01c05fd8ee4c6d61e59d0f773654cf2735050e26f9c5853a52ae1a223bd0dd8bba1d9074c3ed043e7d9968e35e5404,
  0x1000000051fd59689780574e34acd2914bf6530163f74d546f1b2e2e61501f4a70b467d47b489f60dd89c6014e165168fd81910dc4553ce6835e15123a01bb1516c37144411e577fdcf88258b2b4bd15a77668e965e0cbeb3d50d8706cc6f95e723737ee02097d212e134009d93d100700b1e1bf72ccced87e10c8477c68374f126f21ec34f8199e05183c64f2eb89bc28f13138128a6b8c14fb459153db336d4961034002793c78f0d8513c30b45ff41212db1c0551f21899e50e609ef02c901f19ed07a6ff89243f2cc1e00c5f7b0a2c318165c7d530d14fc2341fa15ab546c8879b542060fba1c18ff228e1a681e0902a0f2c1f70e7e2c420c0137598d1f44861f381caca654d2d04c34dd1387dd6191020c55419a621e79a45db66c1b517ebcdde2490fea895d5dc5c792d95e9ce997f60fd6654126d5a4e0a87f80b6b2c7c6978d04c8683ede265c3217e34d40533e615658c74c4c65e499867000fe81c620a68e4e2701648f033591ac505c6f25e49b654accb1e2968e404b29c733b3e05833816941575884440e20e210612e71b5360702c35218f8be362845373e7173260a04aa7ec5ad333ea0f11a06114445c4088b3560a592dd5e7c18cd472ac85f67be1826bf228d2b842bc2b414c054c9fdc6df822f8ccc04c33e07f18d204066690d7363d8ee9519c0d73e35d388825c984f341971c08754491860c75fdbfc18147f1568d14a86f8d59110dad91c09d4261e4d3f15751357d70fcc85ecb852ba9594653ca438389ba22e08f00836843d2f0c74d3c8231672a5274247d90962a4d3c402175284759b46a805ce22944d30971a0557822e94bcd4b45e8863c29091df4e2c1e98a99e5b5eb085e50458a94601386720de250c85e368a4a22a1000d5a6f921e332c59f84cd22de3f20809237021510103cc86993eb03192f40e801fd2381b522d36042238d47c7bd15466ae5f5f88d400700d54e013a9e508e6114824483d638320f31d5e2cc55223513509a348c05f5b59c98701a258327a68aaa6ec8a78788902728edfc87574a6b210db7e7559f91263d002569047d2eb92df359945303844a323107fd61dcd6e83915d85f3d0ed2d194755f2d4894e3090c318cd2f2c58f2f85e53ac71a9d152e951b74140b0b372e0221b45c510ece2e1046607e86f60974605dd302948ac7c5c7291fa60a23cd11fd602d6a60c60dd6013d22d45d52118c197870301b780661a80094d6133c311cd790deb306fccd75d999d15a2c5ef73515c86f920bb79ac00b05cc5e8,
  0x4000000000027d50cc6db041f7bcd0521ddda535309a2a66a07b084853822b3e0f9160813304320318caa3bc21bd5526c0c93d13046491ed006984d5a9c6009f3b2c149a4101c55d522112981088f83985e52129de1a773853f86a1e4c64ac2854a51e320415ff9046c6182041c6f88e9c992ff8bcd20017481c6828f3461e7a3b04388649097f75cc9ab48d94fc50b8327808c56f079d02f31092f0801955b8a61ba51a3861982a411280541d130a98a54ac17630f65d5a4b21fc48c85e2e4de921701962610efd6596bd08945cdd5eb3e50aa213ed5c345b568713313a88cbe0b37502049031058541b1138133c0e155fc7098645fbc25fe1ae686c0c6417976f1394eb6557559713e0bfd286d70e07748bd51adcf57abdc0b2abc1366a1095202206d51e39d640eedf244ebd29827ea0db2b70b6e8d21733205cbdf2ca9e0c7e8818b220120d4999d488c08ed5119e2c153609eb1c386613598eaf6bb4d0d069066227062922d20f9e21a1ef861c4e566645af8609c655509d6337bd558317663aa1f7c33c1ccc09e4b042833621fc04c4918f6e6df555185c1e764d7187b0a08356fe2543a884fd029da6f583082a852198223843274041ae78b45bcb429856615c111874e847431a1c292b2493b55c53d33a45a5a8d99a277cad43c33c56f918f00c84234dd5486cfde6355b73585d39526281f457282d3548002d06ba1ab09a4a596ad86cd2ff907d6f4d5317c4d517798175622d23bc7e19cbe18f58a4586960c3e4129d1800bbd58edd3b5570f888cdc6dd36ddead80ed133104d54f2f20e2276ad43874cdf85179c1d24e2008404804fa4da15502b8e05d5fe43e519fdae853956940050f1812c21e48b6dd4325f03fb46743b2807503f4fd0f87707cfb1860ca3d75f99eb327e10d4e1c4d808090e183742c030c1ffb74a980d15a05442b912431936161161958b7b9a25d0865c626cb917e1e28ac052445468b25f8f00d8752370910e4bd20450a496da615a0ff2a70dfb29a17702bd1a9b2cd4e667e902f34074ed775f4fb03f8058b3bd127152758cb5a347b5113e3513810c0731661708e205115b494e33c6031c07ea2bd6ad50c907192507c143507768ac26de84b131d20100c5c6db4530f724e1caf93139636131977c88e18e83359dd96a610d95b715041dc624a1d25af413e1a0c07214696905ae001b111a1e0633026a1fc90cdc2ca6d317fc5071ee82a38a75398e2c96c5d6251a7d3578c9820a88f55f9661d5f03269df881a1b438b48c425035293,
  0x1000000000000004678b3036ce2080ec046c41983ae8e388dd012e1e451f23655b0ccae3bc8fb317a9cfc03a0a957550304295005d26148bc8a00d8e8d8c6d667a03c27b0a1306b3540036c80038519d8846201b67174d3563402961324ae381f97301999b6e68ac3404ec144b4ea063f5fa9f952d8c7ee63e60441225f28447517e1c2d9261fada1560dd52a3cc09e721c4cfc463d2958c2c0d1595e0c2380cbbe5b88b9b051211462fc92978c62c604e0c997d859c45914c137d71dfb09290a602c0962468a17e0a6d9175f1877580e8bb34725e1188cd9aa736a23503757a71a2d9d6806d1d8843812b63b60620b214ca51b03a31444bc649e402969a5ec909493d860b9dab51f591706a846063ee307692e183047df4a41e86176c2534648f5dcc3538a342f6c0746a213505decba34021d6814fd8298904ca4340517f5d88c06347004b7cfc6c6893cc246378fab1f80edc8eacb8581441494b00d2b755d7ad449043f12e469c03b91688c190c24ec059a43a190c621dca966add492770e916a9dfd1393136286c54ca21e037940fe31c45c8fa68ec8a3a2508a538af4f9e393469e8045c50486c433123c70702650f6796a19771a03576aed2221170ac384d9d6d723876115a41d73700e1a6ecd0181b8d7812fbd234444ce8204b5cc807e14d67fa41bb274cf6d46850ab74c551d81e17697bd58f95c94adf06c04ad2840a5b117d0fd3c4e0663221e9720e16634b549f75d1da6f8ab4fa115b578569b60ab0ac5c7c836c947525a2dd18bce974bfda710bd02a22a111b375a5f1959dc7334dfe35933a446138c9b246fec9c935ccfe96589be427c851324145b00e789e415c199028f00227204c307dfa23f12d88892641ac42d8228a11a87cd8ec0d6c1109166897dfed2a341f5164910e2535c0380d01b117755632fa9bc76f8cc73625437c418c10532c06ce6e9206f657d91c141c9054020ee40c311058ca18a964dd30c22a5d991b2a05643edb8f0a0e0101d6198c34450ae80e02a477dc14182ad93433c937658a222c1f5c1f666c05bf47a0d0320b568e12c221e5b119050bb233401d0b5655d88a1691d158591999f508d3ee085d4f256f13d404945a44ead88c228c06855b88da195893a44752114ce07790e69cb2024cc334fb18b50b6613c2f4d5cf52bde9a6b422cc51018388dc81de7319e00516c73a3129bdd076d6b83be18bf7a59f078da5bb22409578624caf48ec086a7d798e132adb691db08f34d352c2414064b23dd01a8664a787c784531d082f1,
  0x40000000000000000060e981e66b5ad31698f254b106ab74d9ff78d0004262d05491b59b1559b9cc308a20ad725df095d5d26164ac6a66321dab3c653853e7872a53bd322169d074074900d1ef4e76687d61131e55777db8eca2f6d9150c858795e85b328c00161375d5b23ef008b7d4873055c9139158dc81724606a176164923344302be9293190563215d41122a880410c5a2471cf806040544fc7f419ff4d90ad36da4bbe37a44c52c695cc20d87834b9919e6e90fe284c5e674889d8a6d3091f7fe9598156c62040b60831a3608883da1e93425941868a03416245732cd4a0d6ad008185aa17383686bd314c20d45685524cf6279792dfd343c48922fa564053e1c75489d4d0780a2ca01b150e2d0a1c10d317511cbd22469717c06bec25f1db5c2c601a3611654a0308b499c43812a129943240079e3302d158d24ec2d058e1d9759d869e52ba13e15b527201998e0557930e8a9c6d73824afe017c8a883522fd3909a0a8069a351f58112714c15c4b1195a2d20f2008d9ae4272409051a8408390978c2b5c9f104ad98752c091d530c57681600da12d8ad1037d5961e68ae43480f1c85f166411998113bfe2db3765f7c78c1875884092a4ccd9fb53f9b146df839b20fd6b8038a1e0576200c18ea02b180d8de5da55a26015615026504a81c90e24a8510a8df15b84b64f022c088e85a74d5019159e36a81a9618e00692678699380d95e6165ae8199e1b21934f5202116f659d5d5719a84620368fc72c545d038c56d98928d14126c1360ae85920b21fd541810ec28bc8f541783f511a861a49ede368c71ac4296146d6ca0e405aa8ce01ac9a941edd0482615a450eda1786b6630189f960f35a15c202297ab6da44c9677dfbb88a17a12800c7f21b1bbb3b8423c494c0996e80b623f561aa5b9db2e08bc44c452c65f46c9f7c34d95166559b3f7e604aa8bb046928e96a615a47be888411670a46a0715084f8344faf3fb99554fb0f6d21e216a6479b8b16f97e3643c7ff71c07c714a9844087c36f2e8833d78dce1a7300948234088d2a08eb477ec72821d506678bddf063b599b81462ae0e343db25393746cb14ff6e7181e4dfe335883c2fe59784681b7477f7cb46698d2a20b7b358205d4ddef0fe0e5d08d8a7c0dc81653cbc8cf497203149493af3d140d40b7cd6280c454e00d4c15776d268334ce6f349c9406f2056e177d66c276d3cf489021a67791fe023d6e414910b63b8d8fb30b887d649d9c419d0101703e104758dfa60cbdd1a61c163f42554b268ad378,
  0x10000000000000000000000b115935b49dd7487dcb016e5139585815e67853a952350a5546c5030b616af85693f1741db9c1ed9e1c4eada67852016d575cdd2386050559d15b453f58757b40ad500a07df7471cbb66160587c292854825bf31ea2000696d7527bd09f005112e8069db796600f261d2cd4b72b54c60458059611da4b38ed468732804c5471f9429b1e9614a54df543d3c73ac93681b34e4b30b5a2b31e9e064d8a18311fcec950219fb5858961643e2fd2c4612b36f2339699caba400c241840cdb623bd1ba17a1c22606565509591f2295d3067614fb3748c68646802214e583b90da80dc6be21b610556fb58711ef334538419f8a4e5f292804e11007235511018d18304034315743153080917ef49e41fd16959b08a6d6064480bdf2e355262925cc64b30dfe878061b1c942f34be219450e597b0cd01fc18c47d47c692482fd0f7c86b80ef52c183c7a30cae7e442142e1cbad5a5167704883b8516c22a6e3d5804a8c6f413d9f56427ce6103b8f44159e16e85d8e183d2df9188294d411cccd01799f2b0b701668e5cffa52541f20f9d1887b65b6a784d65c76c05ce4840d5775c5cf03f3174b4fc80a67ca87f538c16c42484c384699877796222588f18fd7d64a310c55d258bd100e7e7815042b925471522b61afd72c7f292d8386dde210ac34e194d64c89fd8c64cc9ede476566d8019160085e125477a39e57a51fc77e8a8d2ac891a43dc35d60b4b5d3b1045f1f2985242ed0e843cd5075eee27e495cbe417b94823a4169e2f30203473599d6b7d86c083c31b4ec970d31c56e416f0e2842b114d492c8e7213dcdd03680d54a5ddf22a350f38d3cf8e800402511b0b9d807951954c9fa039d4cf10d1e1966ce1445821c669204c5908bca2826d3a238026502f65de2948af42257d61d250789c292068d9f5201db42d7d53600a089749fe23d752428134e9f6c7b351f67b39b527bad30082d9099082978c5828dc152fc7dc6b1474087a50ce4e586975db958675f4bb6839940649d9bf819b0c6a87652b482e863259ccccc2a444136add77d2f61b11076414649841a41a54d541a9980a005a0ea4210e6168600e7453a06d710209e6ca5adb833577a4ef83455185cb81ec416f6e31a9c2050bfd4578fef4c5d6081cf80e781bc34b549a0575d40f1c51756bb0b116ca11c63514d707028eec29e2f653ba11359b749bdb2456153fe1d0212730d98616ac58ac883a36211fe055340df663bc1730639a3b02825c8601c522c2118ec700a42c43f097aa82fcd8c,
  0x4000000000000000000000000017585885a89e86ec908d61d18623cc17071669c961a8173616249ba00f498f6becda20d888d327704f149e96f850657dd88a9702426639352691e31b0200a1ea4d2453d92123af968e1f794e0646cf43588497d8211f5c5665ef1302df243bcdb77859d76f18392ea0e5c17486ecd4a5f34ac75b9875a0d411be59656152140acf357996a8498a6e350cf3c4a9033166dde1a6a818620f74d9f2f998903719cce0c290fa84c07354d8178347910c139d467d2724ba1272611c138c02330e9a431b15b222f74b8a165dce16d09539553c6d27e7d30f57986f18734c3f10199d001e058228087f82cf8f912fe99151668a003b1d98861695cc6321a691d5de93182490842363a877d98066575cab0bdc239723c74209204a52c65432770c0f34b443bb35bc1a45860400150505e0ca55370d79b08223427b830508c6ba14dd246d29b74f591e24599d04a2c88e09c08f312352870c71c3957fd1a5413e1c73b6dbbd595624563656537928e0c4738e8a52202cd55763b1390d6be070609068be18015ae0a5060d59c21e1b1f373139a16d118e7cbc3547f29e471bdc7608238f7c6e40b1b3b591cd3d90e373a320245f91ef823b8388667889611002fd714dd901e4178d4dd907a41c0ac4093c4f215b43691c85eda1e9e10a41e5e450e44c192ed1c141099e29339c84187c5a854f3ce4665b506073895568c0c7eb661a2a710848f153953b549c8eef8cbcd191dac76f0034d424364cb235b46e26fd21bf49bc1ef62254e1197c9f4767dd136cec0c103e08ac253d7160dc4b68799deb751285c904fd06751693840cfcc7a01bcc3e6985c9e4e2567a08c410051046501e548a360b17420929616160128e77599e9685d17b7e4919b1f9df875bf52da1a1e2e529ad17e88c487f6a389c056d451342a8f50678c82726bc77d56b15812f458bc697e2a5823d48c51a586c8f0076e53650aa8efca38153460933117828d35a3c0c396543da05b5666ce445d288b6081126f60eceaa7429dcc1ef10174df208c5f19f2763dc178667056b34b990377121ed6fb58fe6ff912d49060814864cd12d1631d1124f9569b8a422afdc95657d7fd5bc47b87c11ef10bc95c265046da5dfc0c71b54b8f18748c578c892d1ee60580785ebb8b8489c4a147d404d908281f868d4e504aa04540766d1cb951fc9c3c3eb87285a79132009c70a11ac2483f3e34b1901eb9133881257540ca6f7117d6aba3a54dda17b81e4ad01374cc226f08bf648dd8e17d848054754753f1e116]
private def annWordsPage1 : Array ℕ := #[
  0x10000000000000000000000000000830d2787c80ae188896e48c9802168fd1fd6b9ce3721f8bb658de0c46ab8bac7b110ea42563bd198c0165a704ae860c5cf88a45d33948e4558e110f0d49465797421a4d55d51240df715ada3a01434cd001fc30469f189979b1b3b86f8ab64e900dc82e1d8a68dc11a8845316640c50445695662f4923674200522e5d6735ae91435a5d54623245ce7d3999619989404dd9a8a1aa9a7d360a25d11aa14e29c46b47a5101f48cc17509bcee529890bb46ba2e52be12cf86eda54261593d32e9f633b611da1d315947e9180a315c9f938cdc5c5adde72627408459e97f04af5f5c3881237408216468f4c86482a11812698ca693d0eb8c49ecf4f1125b63941f201cce085709b4627a0148404004d5b41dea53ce2ca464178c8129bbe2b380e936d5e801c4a16a43a487f4e0635878d569281c8d321400b864a5c379029cf897ba070d12283f636e0ab7783c17a6e350f676ce31b8255591892a19545a0d9801896296ee99e276ada9037ce0d60fa84897a28045723835779c84b802a0d653835a2b120420486715a58085930046207a50ad94d2db1dfd40a9ac55828d695e698af32edb546c49a6b093886b65f832b152024f57604722f50a2343cc8346d000f41584e471529be72e251084e5d4d82ed19847278541790c6858305d4c01c1949614a3327bf9d37654993367ddd804a2c4f75a88a7c19aa393326066520a5b61133941956142772a20e4a8a3d1d8590a3491e8131115157516189ada6f808824e763be46a93f26ff119b162d7bd73b09a22a41b6b6000f842b5816c8758edf290819a654d0f25c304055f2995f8d3851022a4bb016e9b7934e5e954b3149800d615c5f354c45e7829f7bb9b051fcd32f420561964f5a73848997e260862f4b99a33818a2c28a8623e538185b7e545f14031ae272b143969049053df81bb1a7d97c174878958887a93449493496d842597c779548d5fe5391b957308b8e298028c7659732537d58a1c0d8eb39d8c454501ae857acc14173caab88fc59e59210ba8a090de4035bbc17e94fe61dd31532407bd5884d75001dc7f5d8566166ad5a88c252918f107a1100dec25fdc79f89e05b91f45cfe8e189e72648f6e567dc6e8ef4f357abd319164db2f763d88588f025a08c4826477031318c82c214112bf8a1548c04a00fa875a11b12a84003f19daf4ce495b0d4de76673631481f83b34d752c6159c8cd8c98deb85ddfd361c21321804ae174e58c747a8c0e5bf935572a4c5a155154e7c8530c17ed9cd34cdaf0,
  0x400000000000000000000000000000006b1848f768cc0a652d7aa84f91cf044e3a58aa48ea60547824ff836c6f71e2407fd373820426f4d79d4d208075158d9c927f2804056c106821062c60bcd26b379e15b19ccee98cd471b3c562ef5841a542609fe3639a252681612b8cb51e37120d628d65c6f4fa5de3631493079414ae306e1be59b5bbf448d28d2dc8c7512e86cf68dcfe172dc8257b9cbae13787eb3df19a4056445081b98d438555bd6f78ec921d9db3230a0d17f90bb7843db99082e0eb527d8026c5e0488c19d2d2a95cc18928671426474d1f4470f8b9158451e9aed10ac5d685a49fd1f3152c5e556b212808a4491050444acb6570e9530158db5a043dac84d3597e6d855ed2c3dc312fece1a636834a80a992c0ce13ed6020f076aa10475d6540289f16a23cb4a8542dd03d1a8de4806a17e92dcdda77651661804d7741a6c96d801845b026168143ddca15488fd807b9f122e8e19732ba3511b1975521e15e731b8c8509ec0a5862628b5ba60314061aa5758a2a58a150b95fe02225858d44142e16f64584c227e0cac72961da66c47197b818d0826deec559e02027c40c302cc9f7023523b0d51ea517a89d8796068040e4f4806213b947e93727c09ce93a289207da1ec342b5bbe21dcba1286023f88c147155b111322e0da5422e0ca1e90f583a51b61622851a36154fa43e80597d6dac40dac61a54c5e983b460bc2f1d1985d08e580535b214f4894e2b7a09b00303c40d8227162f203377697247c386026ee19ea758c7ee42281d8702ccdd80e8cfe57751527d516813e2cce50afc32c88c09c58929b497b60876298e1da8ea23742f786ed166c9233e2c5c8317870840b83022ff5e4d0e190c75c7e2392539f040fe19b7026558669acbbc116cab54a261e031905be431c252106da5f5d89ec65f01afa3921cff7dfcd2a1dfc9a40a415542d8910f55581123405f52281d8fa20f88fe5e09c7b3cb54eb4ada27213a87d755d88bc745560a23c5209696e3bf5ab1a993a9cff1811d8f0028a03a6d0e24017b46ba27fce4e0fe45541d3e34b7a80d2a6a491cd3fac242500d1894cbc18b00b980758923521040f2965344205cd53b108c0a67452041006e0e0b5369e1d4e3519514816a020f50b4181067829496be6f747912f858a607ece1a1f9c57939e473b28fc0d18d486014495e6f35acf071ab5c5273e0f7e63e03cb734d739069cabf05dd8c95711d620cdc5837dec77a07d47205d5d42883b185d8a3d7ed6de4a2d7c1863f1ca56cf06317e926c610b3f44b7b2c9470f,
  0x1000000000000000000000000000000000003c1d2c851b0a594a4e34147585aa3728df45e6de6872b9ef756c0b69890155e26b22bf3520b670651e3a3d6df936a811d530b1de018520d74a744133dbe0883e3938e1dee0f738e977e86b482c5724c106e6c00c87e61af4349e370c60f267b748af130168574fd9114a5584908a45dc46a027f5c9e03d7c45d266ec86ef254da4d10217a513357140939c3350e84922ef40a37704d1f817cd5803101cf29c8d2020687ad3ce02913211cb2052461200dc5b118bc3ab73448c242e9d312688cac82999aa661a124300da334c511e40e8cc7c7fa13847164c914eedbc947bcc5789501535a4637452144ef477149410d863c221e18a7fedb8f20c820a561463772cc1a5633479e8bf98258194c6587ca35e2860e8e61e43d480d9d9216b1fa78a59c9d498d7301b8402e37ecbf359b046d5990b4139fe0cc0f8e1fd7280f5111544a33051f958899384854635f3e4c50b7eca1c1555d5437639ae4845df7a6ec9be35d0d80a114e3af6a5c0427dedb0d5f692d33c6116b5190fcb360d2e185c963d58ae1f6161064821f117c51688d74fc92b33589b2f10b05c07e350417210da44a488fb6484aa647c9b4437917bd484d9047560af189f0a5c46e975304f5a485121f991a5c8cf609e040198d72784ac512878c0e107aa38f8cc967877f9b20418d06c12cd4e3784a1171338c41894c2fe4d00ab67dd45a7576dc506dbe1d57bb844548a61ad5b6488b67b49ef7c982995c7407a35595368175c2b2ee9c1f8dad8e24bc0a08755c9540334ac00039f526df4ca01d8ca497fd017639b8be25c043660e48a3f86446fb84d5bdd2e45a992be089765d1e393b543a25764a154b1a1bb21ea21842ae0796619b6f6760d465ec9982065440d5bf0dd67b297031494a9d3ce5afe75291d765f145a7f6ca273968ec930105fe1661d517111b104bb08b18864abf01742317b14aa4648d0da3ba9070881ca2e6794d2b1e1d91d4b2875c7b385494d545856da54ac02dde531719d77363148f2ca5ad44974c2880c13bc1b88f8358c58bc0570235799091346ac5257c1d9d165e8c910c8507419edbad7c383865d8504231a832c53449a171f9997735973d5278ec835599c30445a2f1d85cee8d59da3431dae60a61b80238866f63e5f857ef84831b45a4c67e0c7a1140be802fcac8479d5975fdc3a4591d2f20d9e2ba25581784b4984126d085035edc840e58f0a0238ceb5eed40888dc04b59b91073aec73600599e7157e313080caf570a011481583f85265fbd0528952,
  0x40000000000000000000000000000000000000010c528a6b103211bc83e7350a18b4f5565616da0ea72092d413482f35b982494b39fc37165ec5300e26f7a00dc63c60165800df932950301200424e5a692ee6fca39351d62bd6ff50d706c9105299a0f94860ab43a2849c6a34d374f119926531db5068d11d27713f27e55cb6689cb676f5153a1278a5927352044a81e0f7ca115e6a293860955120465598e30bd67e5bc03aa245dfb14a70f7181cdc7e867483402b609e6cf96cf2bc8f908d08af35394f7d0cfd0876b1862d63ad2752dd489d7a3c9711a3015178856093ee8fe44bac5fd3f8850c4e2a1373365b1a86e9e6d88100185084d083c1d5e766006715e4a30328ccbd47ad48bd75455341e70f3f11416d3058002f01d60613625fb92a705cf4370eca0eb551a8bb43951ce4ffc324c4b62f20d456d1c6da25e23850c64f084b149e80779ba941206014998bc9793014229f9d516931a5e783933c75fc37e15f06044e99e9b68585eb65ed178235a28288e0a2d8735c0e1e2d4ed852c2b668d853d33a9a420f50d5c0e093c45fdcf980b1c52622ea1ec2f782d18a3d0ea8a01f5a79e1fbe12ce1ca3dd5d32793588b5c54b9613d52c7647819048f61117b459da47f91227989b968074a0a8e983e13418bcc0ce9df46890d483db9f9a566d5a84e343751b40599250c35d2e2c8408354c444521a6166a09267e0a24b61d86cf78548b808edd310cb5425257d57e6a80cdf45a5b0b041d53c8a252b6893cef23205a125e5a35874e638574b0fc36441f6872088b78eed51334ec32e39f14473160fed0694d48585cb4600042f7371507e0035472171d4110b1573915d139b577c3a382d212a1d1ce0e584d34442941c5778455588d9db30744654408e2994289a2c89bcee654590b704618d7037420228743230ae08cd69545460a020337e05e461e747b7282537e60f0d0c223145e665986c1c5dd9983a17b02f19081019d2571a915376eddb801b58f911f3ceb23d5924c2a620b909c62401621d3c6b08e9b2cb52df5189a81251da1365190b344b59e110adbaa8374fb11941a2f5a910541a343c677784852a846cb64a83d0882a09a256cb7723bd0b07a0cd2124d05913f70ac04385e3082017fb7d5db973c1a17b4469ccd5cf893462e9c296af06591ef60a94bfd5db59f5c52002c0328974df01b4a0414860b9f8b6206e64c9944770201e16699e132f49f861800eb64d458425684b280f4cb185a0486627866d80b04145fd556e2b1109261244d30464fe453b81c170a0c50793cc291ca8179]
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0,annWordsPage1]
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def nodeAt (i : ℕ) : ℕ := CriticalCyclicPacked.digitB 14 0x44f1abc55b85be3821ca4762c83e8ce9e292c1139e6fbd88e39686fd813c7fe67d134741c842c2a8951112408470785a1a366c7420cbc0b928287fc162cc3b6f2cede7a5a06628d637437e40c231d83ed208a3a40c2dace691a1654cd83ec3f4201e6a6a0277419c187e74fbc1b75bac0a35cab2e3a0e83595c7f6e254f432a0d6815d4256574606214a155c27d92801a752666dc22197f85e0f7f5e3514331c645116121138c1678410cfb4f60bbf39307324b00fe37521602371a2ba2e7590579ea0d04b70f7952846381c79d4443d637365c57c54f84e2b28f49c91991ae815cd1b23b147f63f69adc6844b2f2d4409834562ca7f449db2cf12ca2a855aa27dcad2288de9c585df5905a51a8501c87f04348cc4731db762813328a901b84c2cc39485da0d188a0fe5d2a2792814a9d5ec96b74b0dc9e10556df8601a7a6e117957b3d7e480c90167c556db71ccc6239c493418282b02911b917c385130f26237406dc7412d11f755a80b18ed4f913ca933e381883b59fd397289e3a901a88a73f286a815d9e6d655c8d38e5129c18cc9bf2e99b7169ac9ed4050aac3f3c4075c513f1897ded86941c234ab52b9878049e2048f7048d4a47121c5db17c178367de0026c10509242e2c00538a6480d00ba0970b8247046e2642d42b48bd4964ca0421090443e77ba2e269696e1489218640acce3653e27e1d91c3b34d9fbf140d35a36723591ad4cef8ba100b21013de05c237023b166f8ca19514c88e70438828468fcf9d79459c109e436a328034e3428bf5735129d1baa3253258890364e0ed2b10a584435dfc8ab44243bf0ed07b2d2d7486830342d21db1cfda3967b092d601cdcb8065d3b3a243bd4c40998640211b3cc9d5819c62613df215c43287fb34e48b53e554378559b195a70b7f141a01560b807169bc4af526001b1d117981f16276843c00b5b542fd6c0ccb7161568a1a9cd246b9cd2138b028f353d29a361050b75d060766ea3776ad0b54354d7a78e9cfc6066db234568af64f4ce6081cd1ae26e1da30b1cc7b05319c064a0c1334391021c9dfb03398245252c84130c04f62f843934ebc4b033a87525d8d5546a45dbb845598120d04b77ac9ffc06393aa1d45f114738e5b8c5001031f1d6375181991ae824606749454a41ad1005c2372601e77505484a3a700e739e1afc7ad10a02268851819199171a19522dd11f674610d085c63bb150808953e037912f5463456c3485d65a966c68eee3c15e9221ecfb46b10ecd55adc832a5c49f51f49224f18b946475f232c71bf707a995e2e7138d i
private def packPowers (node : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packPowers node n (x*node%9157)) <<< 14)
def data : Basis 9157 4578 13 532 40 12 where
  bits := 14
  lane := 52
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x2bba2162b88a3d7c596b93e2476374163952fac94638ac95628c922b15e4322084c90001013e18d510e12d9962d5de1c791efe1015f14b9754c0c8364c08a64881c53569d9710ec100051447851ca8e1c60f63738719ebf07652ee6972087374825f43d4f606119a824a7d56259d0c8c40fdd44230cd293d14f5401b4af17c6c5d51c79a0822b0c2a48e4f693d54b5b2508638404826f33f18354e34b793ce5b40528576d3e39a4452692756d5d5a051e4f792d714301225af432b084d2ca63164b708796c4208c82cddb98e69ecc036e0d0630968c61e4b9c1130418204181279ea2a16f29a9b16d4f10217921e19dd9050eb52fb6578aa430e1c296e7189d2e74f3a09a52f2893d9cb565478e87fa2ba3b814496d914a2896cddf0585ed73718e4b0591bdc22e4b2c806cdcf156960249fdd5413295fe2a3004b83310cf75210b619b5708520d176792d5b58d84fe3652149335f435b43f145831f5f264b0185e0aa8dfc80bd1c91dcd90c22947327808ac53cd085f74304c80088dea3930c5268b539b55a5b6c030d4e37594bbf74910b57d118b726847398bea2c14f6088080214c30649dda0b44b02092ccfb351d53c025c4fc7fbe1ad1f9082b84114ca1a292111dd4b23151dcf63adc16763843ac2035b0d8e1c1fb83604e3245043a57e82991c1d9092e80c3f8484fd37504bbe48d92645188e7a39414454dc5b5e6a608b05074b7d5cb14847191c9c825c9d92cd0c3c015d4e081810cc810d5c32631c168a414d54dd63514f710736531c861b04b1e58ac19c7f5d5c0321e12307a99e386082eb2419e0f271dd161b153113dbc95f05043047f857bd7dda2a88308ed22964f312d6a2191f9c5306fdd1ab05f040410595f96dc08b6389c16343b8a6801295de49f926619e4b1c013c4fa284c14657957761a74b1d2cf434b53d4b8344d8a6a589928011f431b83814c97d853c081600e627d863d8bcddc97e843dc7f9d1c75571c6a5a9967d0e6c1184f9dd5e1b1c5283045f2356edd6b172530a29dd52881882e373947c278192b821e102288ed5d14df0484204d51765b5f825af0c8e09599e67a1e1a3179d9017dfd9b7466c5757bd08cf04f5ed60b60ffa691d19f35a1838424866c30696321a5140e6990ca801691e56d4cdad6cd47b618b432753d00954b9634d2fa572f462575765f5b897e447d55c496800281fd0432185071fc1c95b9d18705edcdb1714b1744ccd656ccd59f262d12801e89f324e043b83a00ea47a63461bc62f833957365a04b8e7885baa8a357d062082ab63a9e8072ad1b05175f5e5aec1a01014f04512828d4bcc9786072077472dd4f56b9e696eb14a451c8a815c94f8c11a17f881d86dd7bf8acc50b205b86c04e90c79de53ef1c423ac924b85314cc7198eb374e5f9d7eb82de281102d2d8434c7f8c9d470614a745dc5745018a7e68814991e1dd062af8a3c50a1868129e0eb86d0cdc809c1e353ac98688308e56c4dd916e99a9a7a310bf85047e12c9824c5fa4b988078ad401352e335c4f4705ae0d482d4fd080f10cb555577289bd1d90dea1e10fb1bee6a710a33585340716c1c82fe5336697929e29d182306a860287cd5cf85947e2585009d8b2d5d56dbe18d3f59a461ac4f1735586552c6d9261aa62f66b39a9402f5ad90ee91fd0dec90a08f430b0450bf401562c98ef9ecd2f25f218e920c94f2a2554f54b7b05417e21a8082218c002c3f9e13b375d540222a2050fb431763b5b855e78e913d3d1514d70c7668b9e894ee82892c010344165b4803089f57c500dd4b9d564222c92e08f8df98ca96d62a49e1a5ac8a914cb18618dd08ef7440cbb74ad5ad4dedd5b2708a353cc006c000e0ca7ae20a67add5b88198ad658a4f858cd63c16f486bc7009e964af106b25986396c000c05f7a2723b7a2327b0a2a3378573d6de638a8b15bcb071040667c929b35bdd301324b1030ed92e5a3d57e1a3c12d8b3ddc852cc58b541478a682c5b11c74f1a296c1481ff14187185f97077ccf84109a490ed8a0a28dc147834d5c745fd55a1a39a0402e52e629d8a3a8845bc64aa0c711d3432f04556e289ac9e628d9a1e8a08ae51d09a094e68a7b746d9a62a9a214632cd9b254823f639e17b86e14cf65ac9a66869a8f468634453682916b982bc7f7c1e18b50ce4312183002b13e48164bd4211d11f25ad91a4a553650e14b0754b04907fb00e333c4b4a09362d727a473b5445f63175dcfa5aa9e7082908db6458aa26885f87176042353ec58d1c7042c3029a2b86118c716a100e79053b841c8e5e78d5fa40385ada3aa104e3975347854d9c44275357756a2992f9044e67d04b22844f2f650c1b257a147b06407fe18bd90346596590e699ef565927c813c9d76474f9a396006617e471f04c46fd5c31c762ae82496b910a58cf4fe239696420a6dce356ae16482e57c3660188e6a104b6481087384186e10cb04106fbc1c53bd184375f57ac6205b826a6539e49b965f85a4fd53d6086010d43192c11827267630b17c5afe3aa5b3c32b9e291f2d5150e462e003e1bd92ed10398ce92dd4d9d9611ea472b642968e2a4083e684189289de1bf671cda23929a3b762e19c03bc1056b6d9963a7d93f7611ca432e20266ae969a89a57cf365045a38214438569ebc13517fb75ec1d06f7c5be187dcfc2305b124a8dd553ee144f55b8a8870743c324318198dc96d881b9abc22c5f0b273a20e7b057b53e40c5b44f04743030c427898ac668886b010a4f057ce00de77553b54db536b85500ed3bb9e390f49dea8a753d7855e1b72785b1a8a24fdd7cf9ead4eecd772545b166a596995ded97e0ac9de24ade14f47457592e5182b4641c4f36d202d7ec8ad10d217f042414553de006e577dd6c42dd15b5565f656ecd99c22a4f255d19288518d9683285f2776b96af36318396e004bd5bf206f079470218a140b757d1b50de56f3166d10c417d55269b43b753e088830a474b44604730478df14d100897b453bc61947a208cc10e47a8a6f1508a155c8928725d5b1706fd4ea89763bb87210d689004ed2c457295dfe1717eec1e05f98e930598df3156e0f043404713c1d14f8514fd411a8a0f7461ca13ecc16e7765ba832c5b2e0af91f689214d385782ea8775fbe8aa92d92dd201d8eac1fc20043344fd8e77452d9525a4206c1380c0f251d9191e9d51471a00ca676d19c418dd454ec4b7a689d9917e0e1aa2b7cd3801799d8525d57081918bf661dd863aec95a4894b6f34f08514c71c5a6a7cda821510215d357802269e0c330a223279181f75f0cbe68c10a0417184d7de86d668196953e2203a7ad18b306b8df56cddd920b3d8eb16a5afc7249e9a6abc9af44a4b68211141a39e1c395e8e1721b900318b218d081f00e7539048e28404416bc9a952ead92a3a71c3a8a45fc34718a6e7864bc4310084a389045e57ecd87156002657747905055f5c037c4fe4819e4f76a1ca55e99e77075e0d776e8ac37474bbd1d21413260043d4bfe1510fa13fb85608e020c82372404b2e48c8a716c786b7248433c005c0ff83463b0537635b57663626b457997dd57ba89c43f000713e061992900210bf0709c5c06fed99e7a14bc7251433d2c163151fb8a2840b964f067470050457691e6e100335cd462938246777d5b20a5d4f0719d9a16e286ba189a1f482f5fb64b120517ecd5bf06662d26b34fa609b0ff775096ac421dd467a7c9cb05100096b5149e69a149b758d9a88209eb62b2a2158ee4bec50d0c7c50e146f35f1c324aac97609000107f308d57c314bc817c5de87c8ae18c520c52f5c54c304864c50304884018e5b84c00ec1001fe872d53ad0e1e0e34739a544285b4a5a78697444d5572625f110f617f4620cd995cec59d0c8cd011d44b227879ea50f55aef76410b871253aa1a0822b53b5f627ab9ea92f2143306395e7263433f8385fb776c9ea21b41ffc82bd5c61a457097dc4fc715a1ff27ac82d71431bf61af432b739dd9e6aa04b773c86c4208d11e8909ac91ecc92820d1813168e0f20b9c11304182045f9d9818df18d53e61c410f113fa59a8a8f8455bbf36c183a0aa430e87786e783eddbb56c5b6e5a7d1853d920394f19a626a443b87f986d95c2d18831a5b2c429d55432100591bddd020b2d0f831953395d8cd911d553155d882a3241083334947525841c6f1708e12590108481063ac33a86523859e33272043f1459df366b04b05fe928d0dfd0fd7d18ace190dcfd4ebd96376143cd2c2474304c91eb557439353de15f376202e1b6c92238aa22d2f847497c047d13c7dd3c7289aa18e104f6088080238892476565b88528c98430c0c43153c91704fd0ed8cfc1f92bf08415c553857d61cb12ee8a436480c9f252e10c03adcd7865d1d325c083628a82454bc57616de8ab384582e8300631c339a224534967012656fb56043947f95fb062e86a608b1fdb76cc5cb14847191c9d11775282cd0c3c90714e081810cd102398826363a08a48025fb18ea04f734386536411c8452a8e7c019d0e715c0c1344e925d3da9a4326b142441d4b6364a1c857e60ccd2d25b2403062cc830d9c022a9a13565dd6a7a814b98d68aeb0530fef357005f04052e881486dc5040c7b252961e0a691f55d6968259f1c720b1c9054c84b7648d204d5f01c7b766dda327120112f4963051f576c1281bf326e0838801a2ac13c08164871460718d1ae891a2bc03dd0eb358c55763f578c81cc9d80118deb64e8aa30529dd842e8e604131c465a94b8f15299fb26aa20d4f4d96412b821e57ad18081204df0484af638de12f670c5af541927861710934568a6b84510d13d7cd5870c47bd2c95b2366600b65784f83356435a1839607066d4e95dbc1a55b986990ca91f97d34fc678fe1a14f41c5f26ec53d6be5f8d8e9ddce3af5f363b1e13386da2b873257a716800281fd043218510116d18eab354c95040a1c452edcd3e78b4fbe3964b5411292012db824e280083a4875f4e6ad1c9022f9e0d5ec2074531a25c633637717d1803267181d1e8101c11b1feb66e8ea001a1bd50f056f56ddcdae0978607443cd64411574e89b86eb14a56ff75d209d0f8c11a17f9a00722d9a20acc50b442086c70392aa89343ef63cd58f361085314cd8fc327a2228aed9ce4a682817b7ddac034d0ea09d4706386cd4f05756e452086887fe8ad364914920a3c50a1868a1b44b086d0cdd0fb25a8e2c51108837434fb688e18cc62247a3348632473314ac024e0ce0b999ea0ad5ae736a9e30330c94c20d63010fd080f34920295efd18d7d292c18d300fb63786a73469e2c134100801c9dd25ac187a5a2829d3be924d4d8d16e399632d4f6c5856bed1a48124fcd8cdd5d861d1c8032dd53871a4bb860b1c7e6a818961a95b0386292d17d4c9d05095b6326d00450bf5ae98e19ad28a1ddc68a708e98c196d58da5fc92f400545f6c1a84fac18c002cceb4500c6715414058d55bcf26de10f86d57ca79e0cc57ca04d7540186e89d96d16dd82c01035eea1b4921375447c56c2cdab1564b1450b92727949aad5e6148765a578f75e04cb83b08dd2cb4744308103c80fcdd0412145375843cc006c8f268547ae683109f15b99fc526205e7ad63a18f118d706bd8e366204af343143c71886c000c17da69fd59a69bd9934669e4c828e1b26b163853f900714b9185f3660c4d1d31c060b10c0060b8e955d08a956c7d1a51dc8e1e29520154f14f747101c9b56a4b8801481ff141a1ec435c9690cf95f385992d05194b7f250d126398cd515ce53861a05b025a7148051c635863504aa77c1ca726f5b195e6d18c517147061a9a8376353b385596c92e41038613148c2214f2431614372604f2b454086e3894f4c51318693e55f3c23457196de189c02bd0e96d308b50ce4312183002b13e62ea0bd4b0334e4b4c60a5f797eb5bb52ecc54b04907fb24a9e1052d5b67469dd4e2b020184328a67648578d1e708292ca1828522e15c434c17627e8e3070dc1c7042d4e53df08613c8c16a579a26413b95ff55ea2611fa5b0c62643aa57d9e6b370d14619c5efb371d9398de82f94bd867d4c3dd5832f4f42493c57a38400644f88a7d3cc964881a92c93db5748127d1052d9e11b572439647f1c522ae5b20724c5c364014916d986b97bf63a3576d5795dcc99840a8e5c21663023b8866060186a14c404812c39a2472300cb0410fed6d143bd3c0a23317ae0f4630e17a5b2967e3a2632e7b243d60861be16e682c13bedd3b46d1c506289e7e1b3d50e8978ae48065bb822e003e87282ed7b89ab17e2cdcb84b1cbe2af18255e182a44fc8684601d18f4584f63552d5753e01054219c92d6c54fa86120c993d047611ca432e67b18915e2636e3b943654be43823809a391ebc1353bc105001d0fe94d48a791cfdd04629cd9a88a43ee381573e0a8a1db27882438369abf16d99fe1abdd0042d1456699a28483043e4302044f047430353cd96c525186b06b1bde7a547ce486a2497f05faf37308556c3d59e89892d7657637b379d147457dd4c62a63767b2d9b289fcde0313dd2862a188881e8ed0610928f656cd9f4515f4882a82e53bf0464401436d8b7d9cf76200d217f04247fa43de47f8e691d6cd1f352202a8ab4fde199dcfe7a757b41288e0a1969dfc42ed94e3a7436383886e0700c5bf4435b4d4e8c18a37d10497d05bb23ab8a58110cd095cde16f277c53e0889dde2b10446283922a79404d16bda28813be0ed4f2c97e489965d2e3533375657ab364dd313edc9615c7636b47808725860890703dd988278ed18cc10e001e17dc325923c31b8a4820f04346fc0cb335163250fd52fd2dd474687f0cde48fa24a1ba9e0062b929259808923899a3a4a7634b6749a8d7e282dd8b6d1dc01fdcd403356e0323cd4460dc5a4206c1382fd4b438468adb151471a4854f68119cd0a8895fc05304f7b84e10d26934ba90d391fa19d8e1715708193c84f536510ca050e5f5d2f3434f73a04c763e4f990da82157b720a717814091e0d51345e82793be475f544868c10a0417839d9c14e6186481e43e267c47ad3c7924e7944fbf651c9a53cb1c3e1afd9076624f9d2d75f1e0b682115ba439e8788eda68fc1b96b808b218d081f24ac5394c182846f9189f85e4bdc60b43a763c6378438965451fa25a0bc43104fd43894be8e70314c15647b204b0791fd91f5c9294c89664421476a87f57cc423c967449d9512e8a21b770c1d237d82606f8cdb18ca00fa37c085608e13ef25fdd1452b966f75c18aa2a7dd1c033c8f724c630823b200b472204a6aee18882ea2b15f4637003f000713e17fc12900210bf0ffb05c0ff0612a2752f8dd256e8dd958e653de0a295ee3a15b3b0701fd882b8ad82100c2754d147649d10695d3c99714f100b84f18c54e4536c21f630367404b18ba10de3985b3a6a5e187573009b33bd93316acd1364d10992d900516b586b55c2869a386104a19a9a0366414958d663c20bec50d0c7c50e383435f63bcd9c510009000107f374247c314bd1094d69a5f76308c58c14be7054d4e7064c50304895e4322084c00ec1001fea2017efc9d344a96561a55efc62d578a2a5cd36391dd368a600f617f4f1278e8ec070ec9ba7851ca852ad96a89f5bc93eb476410ba1e65b3538325f200f66ed98e89f82f237f924639add37270630c437d94f662c1b41ffd11d5d51c78825a2b0338c15a677d98f269c1436381c8326f102b65286aa287d91f06c4afa58a9a738618ade092820d3bd8a5a687c9ab24d92240204eeb84d08df84243e687900f15b8577d2e563193f8436c5fc5b7e4a99a5a2aad130418204062f8e997cd43d98b896d461ee17803b99dc7228eb41189dee1b2cd1b15543216ba8aaf648c9a410f9ded7e88eca78e1ca97e657bb26682412bf9e1d4edc5844035353559c59010862e423ad51d4ddd56841f8272280532841b866b04b17e17ddc9d17c4d9b45258a82884cddd3d2a2356f1dd962b0922f35b202b2758e2f452437667b8aa850ad56d8d7ddcc729a2947320cb91d3d90b85f08e14c800884f8d56b360e12a1b88e1a098430c3008a452cdc9417c3d1c16d482bf73920997ed47d688014d12e086483064b44210c92c409d157359825c4fc146d6d95f9082b18c12e79a2802e9dd4231d51c22257171671bfa3ac203403962cd1fb18114e3008b43a105e2991c1c7268abb34dd9356e1c9b52ccc14e08189fe588d57b262863a08a62d68b008ea28bd5262a186411c8570d0e7c90b34ac15c2fd96317dad5bd3e0826b1425ef12f2864a87d47e6781dda61b25b0422cd12219c140d3dd8e5764f47a88009ab92eb005333b43572425b1412e99f706dc50430414355da92897d457b95e0c59f63fc9a37455f9c530048d8b9c5f0404105841682718b614d71631ff3176c1283fb826e08399e422ac13c4fa0487146100a5939a7422bc92f34b0c4a291e113178d10e09d91f431b18312e692351dd96110e6041363d207d2f553353dc144d8d5cde6196530e49a8e6c118081228a5b1c5280c7f44f4f622975724127861734596392e308457c20cc90d5a1e0730dd9d3ee8666484204c3349e2a4ae536639cc9588038ecd6cf579c71e92ad7d4a2a757510818cf04f44024b60708e1928add1db6559e8366c0ca344f9a5022ba2063b6c16800281fd4bbc1857b618b43270c46095040a8794bdf54ca25f5749e6a0b552f57d514be49d82804fc5f5b66d86ad1c91412895c5ec2075714225e107473c17d3bc8267836c1e8101c11b43b18510ea001a8725bc48244fcf553927a29ccd350d65ee55ed9a7e2ab1c1e3ac475d8bec9ea48a53621a01014612c99e28d0442086d8e65a3636727b4f2e39543612c18a3e18fd50a69ad1a061596896dd10a91dac9265875b714e90c783115b2b16e570306899e12e986495c1c9954c953692de044b73bc9bf34c143d0e2c5112c4a217574088e18ce0f62b69e1c232473314ac916685929c6175b813ead54d1e30c22094dce18e500fd2bd43498b78ee17cdd9b57e108d324c181a2a6d5291e2c13410091ff655c5ac60057856ded5a17d9cdca58f9e6d8e7cde870d4fb011a62e67b1d1bf15d861d1c80c1f153a1ee0bb860b64086a86021c7d3ec9a457e210c609d1fdd3f2826d6b95b938639ac4625d19365508a77439aa482263ae8b182f40054ee801a8dec018c8f430b0450302c1547f563a93f94b5f44d63415f5479e78147ca289c5405ff9a8082218c002c1bd7667539735da2287314fb43171c2a0b156ee59fd97785fc5e6384e12e3b5475e289083b742dd9f0744308103d1010dd0412381a22c03cc8f8507e1594f38683346533e19fc52667ea2818ef08f13c9c95d3ca86622874343143d8fb06c000c5f64f915d24f8d3d596491e4d11a693e1858ed43f96bc04b93c24366779c1d363900b10c017ee79e57b375e4fb97cf53bf55a82958b65fc50f74710406203e0b891f725c532421ecd2774b92b239b9a3c12d1fed2f44b4258b0c8a78a20a25b11c74628c5a71481ff023586354c3477c406dd438668ed8118c51714717fd3e4a2373779a3882182e41038613148dcf50f2431637fdd3432f04544ff9e5d0f4c51383b9eb91f3dd0882686de189c91d7c386d37405ba24a9c18323f1c126a75b912ec9e220b4e0de8aca2bf8704bde29100492bc142d1e120013f2cd5b64d82b020196152e2e11c82dc1e773782ca1828e14215cd2649014610e30fff258c93480343df73b0cba48f575c226531e39c57418db1cce1b0e0fa4b357604230c6258d1c7042c0c638489ac16e496a071ccdb51d59e0356ccd854d0438400656db75cd5af16499fd7e19eaf1748a197c54bcb44e20464b2047f63ddd821b2101629886407fe18bc720a2934768e6880c8ece09995ed0e5dcea6a8d59b06617e471f04c46fd14a61a2472324900417b3e1a56f0d5a345f8a6c20f4f2269057955e09e766aba2864b6008687318c96e10cb0410046d1c5180b6608aa55c99a7a0ae62da1bb822e47c9a556e3d99b86010d4319084b64482af83757c402a56df0684ef33555f2c3328e4480c43e01054b0b747e1990fa861277e9ea472b1c9e4ab867b83e20b66af9e8d6eb5f924b0d5638588add6c843bc105001d7b396b775c8ac11d04f1b552635e4b79e555ec928b45a145b2609a193e853506188a9d1d0042d5be187c228630403e43022815b1b26c8e2e196c5253c3006b636a2794f596698d9a2c4437437373a4fb55d29a7b369e12b4740c6b350cd491d4e0fe6b010a4613d1910de0c051d2862a1889a010ed17f33654f483165f251f49a0d6e343bf0465ed56ebd1a93d94762485c17f04262ce4b6966279b8ac830e435267b637f5768a8b648a27b17b530b55953791dfcd2060d9e7b2729a1b06e0ff22985f17869cdda491437d7b9a2a4633d58e0a58a027858ebf4534b694cc926b65682b14bd146659b479470218a02288a2d8c3cde4510966c81addb736fa22a3b70c568880cdf74b209b47304784ffc5860890ff51d99a0a7a208cc10e001e17dd508123d4fe0a4820f04346fc3079e258e75bd17e4ddb14ed087f546967269d539d1e0180e5a1c598501d56c61c5f7b471185785dd9c56e2d1a811dc9111cd5b0716e0c150d44eff05a4af80139dd12f09a292ea1c254ea5f590f68a0b549635d1fc2004334084e585e16776f92b6598538031dc1577369e9c33186510ca1fe28aaddc7271473a288e1127ae92bd6d647b7446c1787f58ad238d96416dc9e922b25727068c10a27dd12b85104e618662f24b6e15072fd5aa59da2683384f4374f43cb63c8aa13cce1367aeddab66a92996d6208e4b29a5b5664f816d086b8503c18d2be4b3c70896a402846f93c663320bde0df276e110237961b165570269e5b900311fd16ed96a10e70c0648e047b44100798b28ae774796ab1665ef54ef635317ccd152d2cd3b84a14cb45e1062495d5600260fea79008ca488437c4fe008e37b4b511d1570e3a3475c6034b991d1c9252cbdd20230823b43d047267d4fa02189a118e020c8237003f23cc13e17fc1296b700bf33c005c0ff17f58dc4bea8874fda88e63ba5b692855d79e753f000701fd9a0e0ad82102fec54d5c0049d7bb8ec52d5c14f33d084f8415fb8136dcf346c867470008ba5869e6c62c4f97454c5732460c2d3cf8a5c30d864d7be82d96ba189872057a54e2438657d537d3dc86647fe63aa6b4c9b0705c9b94c99e572724f2d0d9c5100090001
  colors := CriticalCyclicPacked.digitB 14 0x116c452112444010dc42e109441c104c40a10043f80fbc3e60f743d40f2c3c20ee43b00e9c39e0e5838d0e1037b0dc83690d803570d383450cf03330ca83210c6030f0c182fd0bd02eb0b882d90b402c70af82b50ab02a30a682910a2027f09d826d099025b0948249090023708b82250870213082820107e01ef07981dd07501cb07081b906c01a70678195063418405ec17205a4160055c14e051413c04d012b0488119044010803fc0f603b40e4036c0d203240c002dc0ae029409c024c08a020407801bc0660174054012c04200e403000a001f005800d00111dd47511cb47091b946c11a74679195463118345e917145a115f455914d451113b44c912a4485118443d10643f50f443ad0e243650d0431d0be42d50ac429109b4249089420107741bd0664175054412d04240e5030409d01e405500c400cffa3fc4fe83f7cfd63f34fc43eecfb23ea4fa03e5cf8e3e14f7c3dccf6a3d84f583d3cf463cf4f343cacf223c64f103c1cefe3bd4eec3b8ceda3b44ec83afceb63ab4ea43a6ce923a24e8039dce6e3994e5c394ce4a3904e3838bce263874e153830e0337e8df137a0ddf3758dcd3710dbb36c8da93680d973638d8535f0d7335a8d613560d4f3518d3d34d0d2b3488d193440d0733f8cf533b0ce33368cd13320cbf32d8cad3290c9b3248c893200c7731b8c653170c533128c4130e0c2f3098c1d3050c0b3008bf92fc0be72f78bd52f34bc42eecbb22ea4ba02e5cb8e2e14b7c2dccb6a2d84b582d3cb462cf4b342cb0b232c68b112c20aff2bd8aed2b94adc2b4caca2b04ab82abcaa62a74a942a2ca8229e4a70299ca5e2954a4c290ca3a28c4a28287ca162834a0427ec9f227a49e0275c9ce27149bc26cc9aa2684998263c98625f497425ac9622564950251c93e24d492c248c91a244490823fc8f623b48e523708d323288c122e08af229889d225088b220887921c08672178855213084320e883120a4820205c80e20147fc1fcc7ea1f847d81f3c7c61ef47b41eac7a21e647901e1c77e1dd476c1d8c75a1d447481cfc7361cb47241c6c7121c247001bdc6ee1b946dc1b4c6ca1b046b81abc6a61a746941a2c68219e4670199c65e195464c190c63a18c4628187c616183460417f05f317a85e117605d0171c5bf16d85ad169459c164c58a160457815bc5661574554152c54214e4530149c51e145450c140c4fa13c44e913804d8133c4c612f44b512b04a31268491122047f11d846d119111c3c4ceba3a38dae3338c48304c9b91dc46d01a244890f341a005d0163052408d01f0059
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
private theorem prepFrom528 : RowRange prepAt 528 4 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prep (i : Fin 532) : data.ordinaryWide i.val=encode data.radix 520 (data.scalarRow 0 i.val) := by
  simpa only [prepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom0 prepFrom12) (rowRange_append prepFrom24 prepFrom36)) (rowRange_append (rowRange_append prepFrom48 prepFrom60) (rowRange_append prepFrom72 prepFrom84))) (rowRange_append (rowRange_append (rowRange_append prepFrom96 prepFrom108) (rowRange_append prepFrom120 prepFrom132)) (rowRange_append (rowRange_append prepFrom144 prepFrom156) (rowRange_append prepFrom168 prepFrom180)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom192 prepFrom204) (rowRange_append prepFrom216 prepFrom228)) (rowRange_append (rowRange_append prepFrom240 prepFrom252) (rowRange_append prepFrom264 prepFrom276))) (rowRange_append (rowRange_append (rowRange_append prepFrom288 prepFrom300) (rowRange_append prepFrom312 prepFrom324)) (rowRange_append (rowRange_append prepFrom336 prepFrom348) (rowRange_append prepFrom360 prepFrom372))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom384 prepFrom396) (rowRange_append prepFrom408 prepFrom420)) (rowRange_append (rowRange_append prepFrom432 prepFrom444) (rowRange_append prepFrom456 prepFrom468))) (rowRange_append (rowRange_append (rowRange_append prepFrom480 prepFrom492) (rowRange_append prepFrom504 prepFrom516)) prepFrom528))) i)
private def annAt (index : ℕ) : Prop := rowOK data.radix 9157 532 520 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true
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
private theorem annFrom10 : RowRange annAt 10 2 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem ann (i : Fin 12) : rowOK data.radix 9157 532 520 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [annAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append annFrom0 annFrom2) (rowRange_append annFrom4 annFrom6)) (rowRange_append annFrom8 annFrom10)) i)
private theorem light : data.Light := ⟨by decide +kernel,prep,ann⟩
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 9157)=(data.digit data.powers index : ZMod 9157)*36 ∧ (data.digit data.powers (index+1) : ZMod 9157)≠1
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
private theorem successiveFrom4416 : RowRange successiveAt 4416 161 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successive (i : Fin 4577) : (data.digit data.powers (i.val+1) : ZMod 9157)=(data.digit data.powers i.val : ZMod 9157)*36 ∧ (data.digit data.powers (i.val+1) : ZMod 9157)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom192) (rowRange_append successiveFrom384 successiveFrom576)) (rowRange_append (rowRange_append successiveFrom768 successiveFrom960) (rowRange_append successiveFrom1152 successiveFrom1344))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1728) (rowRange_append successiveFrom1920 successiveFrom2112)) (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2496) (rowRange_append successiveFrom2688 successiveFrom2880)))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3264) (rowRange_append successiveFrom3456 successiveFrom3648)) (rowRange_append (rowRange_append successiveFrom3840 successiveFrom4032) (rowRange_append successiveFrom4224 successiveFrom4416)))) i)
private theorem rootChecks :
    (∀ i : Fin 4578,(data.digit data.powers i.val : ZMod 9157)=(36 : ZMod 9157)^i.val) ∧
      IsPrimitiveRoot (36 : ZMod 9157) 4578 :=
  CriticalSixthNumeric.Power.of_steps (36 : ZMod 9157) (by decide : 0<4578)
    (fun i => (data.digit data.powers i : ZMod 9157)) (by decide +kernel) (by decide +kernel) successive
private def topCoeffPage0 : Array ℕ := #[
  0x3474791357d7cb576e30f779c7da623594a777d14a56e9113079cc8156d4b7b261119e7b320861b31cfe0854e1604e996f168e16327d8eb42ec176f5e4dc892e51c5f85e06ef2f700db2e3533118e5dc73e8001030e577e0990e57674a3800e4d9e63539d12788a36b27bdd1f895d652174c56d657ddb03b99d4c5c65d5e4b115a47a1457a1e413b34d591622634982594967623c983b51bca993b856590209c7d6191bf9805d1891ed980b2809fdc82617f437b01156aba1200141ecd66543992d41b1e3c7808170905da47ac0837261c4e6ba96eb2968d9a3b3e1b219c20035dae3660a30c191641316808da52772a0d27400aa8002d84c348ccd0575da155b61ee149d1d1908806ea37097887f8c4836cd53da70ec1447715e32438226a30e84ac6ff90c051700dd07fd44c838da734505302723ded9463573532b032b34a49573389d1f2325afc5ac9413112cff7743879d42a146e774865972216e0209077c385c4e338398fb433a16939a1b2f14f61cc0ce1ebe61d890974495762030d451b083226ab4bb617f81cb2bf4b721131c9976bc95434e9bdc3cd543b3a1d713869a0be21cc3a87d9cee685c1e8473fcf4b6b988005c7996913e86ea75841ab8d9e30f59f218b7b881c804910dd42147fb50a4323840cf753ff1e9727bd36303ae2863058bab46a0ff00c7895411407e33b884765aade0b887cd5f1515f52662986840593a68b844992fad1fc047921341f9e6a0bf134d19646560f9e19e38e8e565618eaf7b7848e68c453328a1bc001b4ff15058b5a3e2d4106b11c1118e413f5be9cd775f506a08ed9c203fe2bb0404b451c7d47c160e02036a1d6b67817403e393651b516ca4868ceb30c0a764451fd360e55910d158bc67806302d9c07036e00cd36f949c1e29a6a25061db4e498021494cc82a7d09488e97d911156567341ec32fa1bac73ce29d5efc1bf449848419f984c7cfd38d7f259eb7625d4c4e48c6c4201d1349e167065a832a60e1bb5507847617a0f9d3fd4d064618abb132148f249a0c3083a10f6288dfe361546c18494c54529a1a07496c742fdde439020987eb056012f86001c3c36947258c2816a151887621504d944c41461e2001619475f1aec50b239d7d5d11b7abd0e456a993e5dca0a23c6cee52750b717298bb41b5605769a869802bc7230ddd69a37f44c957b5cee8e5d642793db77694e1de7744b151328f5c1205e525ef21b81c2015d09f16f3215d71d3b65a461bc4bb10ca470358081681e90af08900fa8,
  0xa540b83e6457924cc98579955ba26962dd59c064d808d4f533d4d6145780b0709c26064e402571b0d747bf98f77934f258329a5773bcb2e89c173261f45245d1c67c3cc132a4abce6404417d77cb619c6c442345a757fd84ccd7f395cea713857d0377028247717464d8405631c55eb4315ee874ee0ee79d5cae3c9419e12d518d5d844a9789c5491018fd50b4d52d28d863c377037986d121a7f484ac17d41fb870e2858be8129398d37088e4c10360c69b8d6835f148e13013f8b7972b4d8663dce387ab08e28079ef581a85a681622b254f15507cb8c26477caf171f8d917d945f83d7c5bd31bcd664ef8ae32381b6863a08bb05e97a12db085d542cf513f3c5ee3388b2218d498d42e83e33c99e9725286ce330ccaf84a0b2e3b34a8d32648e8341957e8338ba83998f015379e8685d485f4998cd487a98233e1c21927ce1fa3991b868a3c35a2ce53ad1278bf53c7077010e13d112fdda44e18ecd0c25a2e3d185be66fd18606c541d8d91a45738406518048d183f97f25600f526d59b6b43146bf2aad23f3709e4954e900b603c2a21834a5d4e1933544c5a7626f8fed371481609b9654888442723c8ddb474c43d4010e5624e92ec18e4fe076a43064f1950918304995a5569f312d181160cb1145c8d3e75080780d6cda909d060d5f342e857300d22f0839b0089c87435238c05c56474a5cb5928150ff565625c07fa2692f68a3a2bb08fa03e840e09b5e6926a5b2174d82d82149b7572f967c2218983269428b09bdace7dfc7cb22285ed1a503f41e35d7b7b14cf18b1e32405ac31722888652230b2c37410595ed80eb801525f854032f7b5c3564f953661f2044b87688a5104e31753ce3107b2424f3170d6f2c301aa4b5481e32e4f460f35f1d6bf838c8035e9e26718a95402005751d562736815b2eb5ddf6f9dbd54231a875fe14480541237233cb4d85aa0b82d51f861b243dd86be2347c8cceb16a0286308d018393496f6c8a1044c2467750bce7d50a455a1f04cd512d97b1832838b8d685f6216481413301fd27584e78989d804e08037051c0e81e458a94e619576e5c8587655a8043423ab5b6c9cd639d7be2419fd479f534a6448853071417263a57211b7873a0201c0a370a21a745dc766d596b01bf0af26259ab54e44a0b2348a162cb19eb61f0b20468572d1319dc64f6da513c84d1f3470dcb51c03413739af636750b455b033f78e54371d3ce5c53460c050d4f9515a4fa64e601cf2e30e1276ce3096cf8a237d0805f5a849f3,
  0x33641621a9c718115c3f214856226b94bf4046a20f797dead0b683e16aa0f1f1dbccf32dc1e8964d9cbd1461de459b42e007989602f1db7d1a5887e4e7612939e43994e9617f29d63ad8c1437a143848869f0d5463d80533f418b145d8e946884a4821bdb7363b03a4426d263639a1627880f7a0998e3336c088300a1af10eddf5a5981ff76cca2dc5aaa24b26c061b42263112f3d83a5859a4950b10aa1a6d2d714c56d38e558e561dc25661a990305d4e798d4889582e099e383080707d20f828cc66d8288a587eb164609a89f98e59b387dd577e3f9c0155855fd2670902134d635b77152bf596615b41ad7ef124095e3cf606604f0fb486e017a75191ce0d002685f9832813c221265b4e163ef828d16dcf501bd858e7c259e759593bd5fd8db77de4f86765d6e12359cbc4cd61d08ed03df7840c506cdc41b00156dd00b871838dc3f7895996b0b8010688c911d77d57156279a7828310c13cb48b7202158430252a315085218df5e8c4ccc7db7b0df740d55f7465f9ef3010061f22f9dbf05da21c0ae9bbe5d4cc82837d45c3731eb44e2173d6484d03735d0643be5882648103946a1eab57bd961819cc4c29f605873e43b52710de12ac139e06182a465c9eeb5bb89153b7215b76c15f24c7507961e14807991a051d8030a145892a5a8095688522c30f00afe1c51648478d5644ed0a9b80ccfb91c48df65ed5684328464d58f224c7015ffc83520a126262223ec08da4929e0906c454451a56cf8a6997a5e8e1b124496ac5bb18d0170c36663a936d8ddd80c8ea9efa0d306a377197af5d3d0492e8dc2e7da63810fec8d713bcc751b044160b39edf8a5c3c108e02bf7cdcfb42c380df787a19a335c9e182016c62ee537d5a985310235cc2117c83a29757bc549852140498a68d251dc725895348a0c0f275624a8c5e20f216d3bc1cf077f466c0632948ab06e8d0346b8d18927d1c87146c3b08a79d544729b410f9d97057b91ca606c2de65e45f040399c9245087030e863220cc4ab812d1a003bc0d71ddcc998bf0efb63f5c0581f83ec6fa883b15dc6c544d40ec44bc7cd8859873327c9821fcc0442ecc6d6417c8e36a6dfe32315f6e2d2d9fd8df8563066579f437160a67cdff050890c32c7d60d573c7e7290548459a54e8209e2137f50a42541db8164a5381165de258b2c9ef2bd5e611dfc7dc1eac92831390873d7c71b8d7043158509c3395d06f7a0085c1bb8e8d83289496cec4a97980c180d14a67669df6165c053277254356375f5a,
  0x3f662193ca1b2a6808c37742408c4499f0b2ff5ac5783e1710cf596e4359e221c6d2e43b50f025b30b7f227e073336002565e23be8cf04800c38a805e0a197860c1ba43c8b2808320c63cfa17f55c1c934841b44421df6a12b184224da18224643f574016833b78ca375908dd72f99e815bdd285bf4cd646356d6050016f4afe2542285cc32d8d3de5af8a118ba1dab0fa60aa5a01f4a3190ecb0bb0edd7ca9b2d30ae3340c45a1e4419fce36b96384c7c8a060b8fe04770f2f4b4ddcb4c1de5a20486335d04c151299d180da8cb843a8b0a4b5dda98c886487330043855d6602721219353086721423922b78e0c47f858c71a485b541c82967158cf2fec529273126b348ce7d5e94405630e3bf2c15e704b14f8c5ef5bab6ca9b9d824157565a9a4a39dccbc17fdf4e725c70b6654e032e0d60b7b490db4b59eef0dfd2524139eb227586b5523991361b581708d197839598de33b99636934b6726f49f07218f57453800b2309a7d7df845b6ac5440703d42d1b0469c74c42a2792233b77c5beb3da496d2e455f138f07a545ec95d3728cea3191c0770cd78c23e07394b19e66239d9c001c13985e34b7083b165226d00e78cb9af7534d1f284511d35fbc3a4228513b4c8c317422c44d09f1bd282a603e152cbeb3644f6b4186202218983020022551a423893709f5c6d416a54b49a085061e1c15b04554ace1d2727e3ba44acd6648e1ebf82e45ac54f43d979c9e0388d4ec31d69b10247157a1840f8f82859ee22757b933d40220d00c3854dcb35615a15125bd11510099f34539d2e61716d031c805959a8bb21af9a4d3ea86f28242292861dd2f6ff42c387299d6861e1405ca89c43e5486b47f61b158d84966f2dd328424189775c03e7f04aa569fc7e440b537f3b214f5085097885d9c8a8d84e9168d60631a688cb8aa0b824f7d5964aa8e8389d01655ff009a3eb41ec4db47a46ff96c26ac569c6734d6633749bf892dadc72d1cc1290999b77d8fd025d15de3f3d09829bcb96478cfca3fddeb7597cd415bf601a718967b85720ca411c0ec1b892d187d89bd5568e515c5207f866421f002206d86b14158a95e4938dc85e55046a78b288300acc2f36a3e0791b44a482e0cd218be965074ee2e85308bf68da88d6781c0813bcdcbc508025d757cd0e59002b573a089128bc00276718158c009fa5fae39567bc10920557cd83c4a997fa1f61678d59605d1d7d6df526b5225a95711483d643c2da05b4d1f1cf5d813d4a2a40b051526e08ab81cb805c,
  0x34f1d4a4a950f8829e1cf30903fb5cd9db723a537b4c8172518f5c7269a5f6b11e9fa34fe9e7f46f14e85c399db034cc6808bc8f7852d4ee6da5ee255d407c5ad996d42c834a6db939833b946e57c9a0d55a20421d3041b89895c560a8a317bc46944281e4904798fc84058f82ae9bfa788454860b1932203d849392cf96269c8b6110596c2e840b25c253965a3d5fe8da46b737be03c399477c89f9fac413612d5390155548e2dc34e6128675d6b78305ceb244cc843529db67dc573d4954f086f9c85b8979c764c4111b570d68b774c87a8b194776c595a10da48a98dc2218439dcee073996a4ee84055c7d7e87ede0634d99340362d50b00513747ac06257fd92c5261494015ac47610a13411badbd95ccd46909ea11231c00158ee636680395db79edb5b2b09ee81190baf39a0780743c0170b3c21a5850ac382188ff52e08363c8d62181d53b14cfcef90d6555a69008be541cbcd109ca113b44cda6e78df74624b7929287dd7995dde02e06168e4044d2d0509564f9b0c61e581522414d46834fb767c44727480bca0bcc31342687f10f8d503044de0f27fd8321cc8f4d2bd594e264872b558cced22018438c8a2e26558f120479bee88f8f596cd42965fb425363cd1c15369f611b54db40fa58770ca11ca8880879796990d40bc75179445a27211bea52c47fb68450196a0ca0587448097eaa08b88bcaa10fc84d87709d3635bc55a30ea01e575dc371f304892d68ffd4d01e1b6b721251fc41697728727029a38e6b294972d585125ff51ca76d99347178c264d5a3ac3d91c651d0916030d0cc21889a7c719607053cc0136ae8f4040dc5781509b195ee05068e35b742c344282f3de1e76647d753954fc52821665e85dd46cfccd4778a0bf04752295f2c4d83329f0777e00d012907d551fe1448e7d3ed1cf0c0b720db4d111e0e4149a3788ac21832ed0e0172b5c002991c1f85fc6fb30b620e3e7da8d2450ae20939d923e34f588cf98ff830d85828dc92e4a35cfc3c042502168a22238d91f80dccf733a1aeb27002a12e85efc771c25c44d9ae830d21a94164ca7047536526c987c022202459c4e6345c0a5b256da1278ede2738a0e638a1583e53396ea4cadebe1f6e20a40109ea3db030273bdd5a1a0848f0f2da26407065713255888bde0d15a1c87312a11d22b3639843307ee309e21941e02d08038248111548d60c5f7387442b1099409852a638c86e90707c41fc909484ba21b91155f100a14f948cf0ee63152374e2f276daef5529070,
  0x58d8a94463d7951c2591b66fc4c751754466a801270a5caa65349a385b78fbb5a78b675ae55eb87e51ad4a15a3c22261214ce58e24f343f5412833b4d9d07b6d0c43815452d98e1c4397f3034445643288dd4fa8203d1a754b02c4689d77d3e016b81bed06913815c15881ab753c591067086d662b487919b9f981701f3e24dcfa70619b966735d8637787e4752d02850edeb42291d6947d05fb57b18f90ca597158cd9a6489c3a85ed5d9a65da3a35b78c6760dd7260bb1f9b621d9f819a54c056bdcad155c8138709a4961c62da28e8cac46d556263606b68190e746c484926f8ca5e4ebdc2989acc4d1009b7089cd569338576e21a832b57d85898099755291898b1b91fd63c2dc7d6748ec150a8c7564455fc613dd9800215f32e6d5a606e49523db1d810a211b72510fe830141330b9899c19f81445aedd72613c6551f61f0323c01394aac8f7020c2c120ccfcb2a5cb2e495231a81403d830ec74d87d492d7a84f1988cca3b3ba1df944048e614a23234541491083c5b1128cbeb71e45fd8468abe7b181003279e9a5e65f9635e553802fa1df0124c4376495b27bd498162b05a82dbcaf921f193a423da6d779c38e771dabc45080eb18a44ae3b350141da1fb22dc99455f9daad6f14d2c5d3c08e012a04b37d850763152bc677433e33051260285df87d7413189a5d863c3dbbd5a809480d3061c68304a686a9f0e7a007ea2135ffe11c1a8f564503f4da17f07f08eee6c099860bea1ad1cf5b840fec2af4ec0de521cc2953b3171978c61d13638feb64098fe14bced1590c22b33e4cfa53b61fd7d28e5c39eca7f3e1215e81281cb779157a2ea55fc054179a035031c57d857e2eed8011f5c51333d8ba84c51800417962a5eb056f2b4d9b47d999bb7e7cc1c22f1fa0622d08d7f7564a1f6a3475c24b4c20cc4b781413535b80f2212d104613515920090aa9186162518115de4a7e297666c06109b87fa1c4cbd057405ae5704b520f3d99a66250f316d82710ff4bce13203615100c772638273854860d448ce7c5a5a1ac28841d44e50a930a690687cc8c7a2ad0ae88a59c5a7185f7d2dc9f8e04d52876d08d5d81b12da1181c6a18ccf627bf1eb8425163d6d2829678608e80ef8d5b7a080d346adcdf6a51d486594b4b0c745f57dc12546d822e95cf1cbb6ba0c8985e1e16202c1a376a52204ca0e3f45dcc7b60350cf2839a6f8d2a0d56dd4330433d0bd33215f32511c5b5ab57511611fee3d9800c82f4780817c39e4ea182740b8c5375208b2,
  0x18e96567fe07bb01a0af709114037a596268de883311d12d154d964a669e3474bc4f71878e034453cf0a6af231c3b5219d0178cf466f4d82685cf630ea015386657ee6c30d2234c81cf1260c5553dcac083882d35cc970f8505e6b402c3bc33b1b981bf121a166c23203d93a7831d6e905f60fa4d65e9c6d51a8f72a101f037a0fc73554742fe9ea971296115590e0100c00862d761c64f847a933fe3855c78b0b2eecf4724299bb20d21a219642298c21f1841ac0aa005110748191338be40e9655c91f6ac0d2a63645f625f5c8842451a327e472d709ca876060f718ab51a50fa214338e21ee60e9367518417b3700e8047d98a08a9411123b9c7d88e20e51f3026b1234ef42d65dd435f513630d843708e5e6947c4c8f7c158c119895da0d2914604041a71fd1b6b3680f5e19f00711348f22273a30630ea22921796eb47789ef799df9c73615e1770e33933099fd4aa60886accbe502d9d253a801cb44b5837790a2f16844d5e6a89ca34731f7a2be5632376c3a439016d45d115bb2abc51841f51486ac9f21512501a30540f30200c8b210c05f242d2fb3bb5128700ce4f5d9902f434424f26c4cdd12c5980845100186e937c5f700a41c58fd206d59763d81c260b71ca57dad0c208218aa67d83f3578c3f209b10892e563bd735e2545db92862a81c138c81e4a5cfcd5f4795938665d302780c3b744d42572f8e3757b8617e72213294a1db7d8160e46380c30603f06226bca25e8366282120c4163a6569b14f891930f034044760700c8543010661e30a94a127339d1679721fa5d4d0286bcd2bd1ff04fc69ea080341ccc756edf756dde08900ecfc473bd4a52a8cba700c0cb67b850f565ea2411cbcbca011c74005642ff6b987f34c7c7145e315aa26010c71b11df524f0b676f4dc1a2860ebf5ca0efa0440f368d98d0216743488855c8a03408a159f40498c1132c56551827210a4666622ff49f504305322392be5c501684ca41925fbe1c3c0875c6636f4fd5d893dd040d5dc600c4dfc8a27709e6934bc4aa33d88aa3d160990121eca34a193212715293c01091478900a24d5f717305d206fecc27539a1d52485d49608a0e806d9a085dbe065433cdd25d6c5e92b383181c21d175db9e0b4dbcf1a4fa927458c43822679d3a620d50d0f9de3d7ce5f8b00f52fd8eb0e6c3d40e580eedc752b1d49913454e465a918a83f40b175a81e0143921d72e9de83d1d59a7dec7415874b8152352e852c534821e83552a689112f3c0db6cd563908796b3,
  0x490d999047d995768c407517c8db08451158628bf7786a04840494778ee001e0b6de9c2f411996d147db6278f8a0088c7e86cd9d100e460d646803f48d0c220760d252444afd48a21d84db466e7cf0ac51d50d95399139e77e569785ea3b15725f4f8430d952b662bc54d4c491e50c103841813243d09c13d1e331dd07ce4be8d6b24e847d8cecf891d4829e2c6136955921782da4bc94bd41d24698cfe3ed4a8a6300e406670e576f58d181614d2b73451f98b797d11550f3c162c8544970876852978a5eedb6a6ee86400a1dd7246edf438798b5b53690fd49f8d5d8d0115e7bed7f2199cf3c8d2151686bde6049052b765c15cb04de1d28289aa23fb50551b0631c255436e6a84389078985e65ed7565130b1b199861b019060474244960c21ddf6c94e6e865902216457e53c5507b8dc09b57b503427d645053e38a1603761142e4c01a0f903ce85ac3dc4055f464a4990c1a61df11de4146372d3870e953535469ea768313166a54a986c211aa71613ab2a0c8ad803e157432d85b73046226dfdd7f677c6492ec0cf54dd872b4d4009463b204168700676031f8684691da39b46a43eca1742aac5ce41c07722f51ab124cc3957fdd42204802d38b5131865083ff629c4b73385e902ea5a7136395c329553194b9e14b6974c6357b0f8a4e2014a88a434240fd182358558211e05cd62c867760805fa3ca56ab2eb11348a3215566e86cb1068e8515a1a543954a6e301c3a85ea1e9b0425d2e6d71a8f070444d24fc9392b39fea59651f98249d883801940066566218c5c163cf41bb384cd9c0ff20176214b622e247ce18815428a2109832bc1c149e5a7c306227e42b9e5f035505319b22b24340f9d562815449580ff4e2436383446c2598493e603c7a8427de0a370433a27290c053fc13180c4c0672c1c166ef54e716b62526a856e726a87d60498a3855c8e5e533a34e42d970248f110352b14c51ead1f44f70ee98504998721543a32d58024124a9f6a8055138a5c4d52bc5bf02a465285f033c08d847754c91873e78e1f296915b4b7910a5da62cf4d9d61f17acb4a877c1a92011e92726a32f37295036e3d5ce7cc5440147167273f9364379e271450549321cd0d4667e1d45fa0a271d6e3a37dd61ae4c39fdf5c509315c2c3354dc0b8b43ed7cd581c435005c08f281dfe51bd5eb589a40598d411af489cf1c63bd526116883a4ec17f43775f960a463be5a6559d33d111e2b0d17a190d4e146542826e11a8a3da588b1a4d27124f22425f14548]
private def topCoeffPage1 : Array ℕ := #[
  0x279048b84d9d697019bec21a1e2e1fedee469f5c675dbd8da41b960a3bac5228a6d50a191c9c558e86164fd1acf4731d1218685d73ddc705740827a5c717a752e92552f70e911e5063162de2c4563971c79dd44a1cf554f7fa462251b9d155dec79f7a756da7950ca949fa29788ce08631681c54839bc66595985444d3c33c2446b7fe531d4239af9244541a02fdb4f287826e0ef60267158cf518a859b0f6c52d1cfc89e29c13903429a76016d86f34806a34535a0b8cb190b0d30af4357069d54dd3608d6dc0d3fe894f20e471575fccad041131f58cd07224498977bce0b35d9d94036f59d94c313c775fe09146f5c3453c5fe22775c4d307ddc32109a498a8c588880d64a12821f56c64c7b5b693080c206588e8d4955d8dce5306c36541c45955e598dc09a8c8947d041f48717c81720c1f116077e4584e501230f7856c046c87823a014fe17856e61f8079495d5b1c8635ea4e3642bde6b1b9cee36ce92ab46d17af6bb235224b55e66c59ba34109dfe26c537e47603511e641f379554951b0532f122c0b35c88d804ccdf588c51dd525207033564f764f68224024466448b541c4ece2371bf0ee60b40bd804c47d78685f117bc224c0ba969e3b48fb9326d05a6d88c321ba40338bf83ea8eb1cbd65ed383208c0a601962692d49bf5636d6af5cdd8dc30241b72afc0305b1504163f58a77e9dc4688de104205d7421115edb8a4c39564593842f4e07d249813e8b8089f4bf15f38b780a875d9cf03a3076529c184f49310e551ecd761384e310a421160928dd8706e1a0049110f5c4883f393443e36018145405ad50111bc55df89ba01d8a3f305da0d8810621726c76272e50c03e45e5b04f9bc800d51275bc0cb488091e6284e17a30188894718c382380b3a54442f315482a20aa5ec2863c87e18320f07e7e1ac3c6c47081d56262580b2f7da4cb027c0c0a47c941e3000776017c10d25048e420d57311ab46501445f298c413fd856063063461f434d478a74c4bc354311705ef4ade15946113dbde5641c1bf23d64b0e8639a0344a195a607216e3451b9815501dc78c543125761778ca537371e0385803c84f0834be75ff992a3a849575afd32e58ecb3754ee2ba29b82337fd936a1cdd55e89599654ad1e6a4da4c211479f432d1457576840ef41bda0b38ea2c0862c4a5616ce322f9d610375849a03c8b0c8e15485105017d8a761d43f48ff187f18f50e140db5109aab6fa44650aea0575c059fe834a1846a196ca274e1f321a9ac84f992e7,
  0x3a0adf75714598a8896824c570e00423936d8c4494e35ce031a20af8708b0c257475c75497ab57a95956da4d821b7893558a8dad28498e02f907b109695f346f619f12f46cc337a3a87d79533105536e5d25c4f187d1c4647d8f71af94f1786807724e1004028c0ee71962017895062794a0ef5b8a2258149f2e6dd0bfc826480a74edb9d0a0852385e15ec14050cf88fcc937da60ea6404f3411519ea5749dd135c9f8b2730c7552ccafe7fc1edd5b308a90bd8d0230f89a2718cfac48adcc683dda938de916f7d3cc1b5955a8267100f32b8cfd4546819384a076925f101d060df3b16ac22627847753d2022d1ec1ef420807c23a914fb16291cc2de4c5e154c1a82be8b7376e580c5c5c82b83104fc468151871a4c250d043528c0e33e138c4d701f0bc65f20baa4130ab03d05da7278d50786890c979587be70bcefd67902e25061c91085416e7680cb216b15d16a016b008dd5c2583826c661026683455a270814993230fe260d5d7c8e722e23f458d3645d1736e59e1739e41e832f8bd85669b0b8d1c241800052267b87012af20a525fcffa8511c8869c88947bf9feb201e04c3159c016eaa0f77b51c6b102476d23f05197cf51b640181aa0dc08dc609d5dd4d003965ce931b41e1d6e2965cfb88f1c618655b811105d930440cb628dc41d6a5d09c3a5e34b0f184bd0e5cb64614891206459a60a4cdea69457937fb466c49d22f32dbdb470504f9c0f0508e1365cb134f1a823f78410558466b06cd5931aa0ef50e818314ebddae5629f073d9cbdc598210b201629e8e0c0cf2fc179e0d18f0d810c7a640e1c675370857586d0e34475c1f7ffded5055dedd2d31751898d4d41bf5c55201606211b536b5c4d2220e6dfe33ae4c5585522f515452112b2440805453fd895d75b2e9613d0f1056a442d2b93c8e36d1a311b83f9dce825722222d0548b6988f2f34e441c401565711860916289e8f51650360961e5e7db02a5036e2ec85cdfe187c006c31ce2bd7d8586c0ced3d306e07b82db084c5ee454a19c0a0e28950b035a038456a84b4506583c69b139822a4dc91379d0405ee36a1bbd2908d94658571cf0157309db391547a4bf81f780d00ae7adc7e747f56d1871614a7d0de2a6bb222e8205c4651bcda626f91db78851a00bb988032b9b1047de34d7230ef80aa1e284b523578385efc03e81be386cb663eb8b4f18f5de46a6585a0dbd3db87805047d80406645951b8c69aa164150e8319df1d7a1d5ad7ce1f264e6d777359cf40429db9f,
  0x63f218229e97eb30b9b6e6495b331fd21844c342e029598df19780d86444f7884f071201c511b68243e63a11c4b1f25edb7400f5405687818bba2050c494f18d4d74052fd66f877e05a4091d946d298c34c4a30c696188c7b8187b81f5f144649b4e10b85c78b5508d745d66c143d3d113a9b3b8335caf65a1f8c4d8d29b5741684785605a62a4c8e822828339ec0915d84c974d6050f77fc1a208f442677595825628aa340f5a762ce95e1409586618d814c8789e3f730ca641901e163db193a2c5803084c8dae89d400773950262c15fc3713196806a9dda434da96834d94181edbc1414099e6016250365c882340e169524ca573e494936d2896f0ddcb1d72b155a122e1af6769b0a41d100289463493fdca0b30559b42f298a284d464f583596941d0d9635f8936606c2b860548a00fc87cc17a5e2e261466f7d106ee40f494e71954906a721a364de26265e155269ddc9712f80833908e321a2c1d54d0534429cc6fe014cb132225c0002ee25a1e215e14bf44a83ef16f206f1b157aadef80f3c3a70c51e1864994611ffdefe603d5ab3d322f8711d97120ad6ae864456402d456e3ff96540ff40f326654877c30a1580f8185549570d74c56d24fd9e427f71f6553512404bbc24f6d18c03263e25461c040e6d3c22b7795d9c1998e4d636dded55ddf3e636213a89284133b5e2a22a40a5c28d073c2ec43960bf9b442dccc9704a820d3bdc7596bd54b75ca117b3b60a4506806270c492c57f20b6f77895b17e4cc0d783a14f49d4de358395a06430b8981ac54b78c58c2458013b5a242805a98e500ca14a9551913403dcc7276d6383786ca205d006952e79c86562c30f18f460618e48e1485a22247851607a0045e3ee54860b015e0842d22a42d80881dd05d882e8fa85700c6f71522bf7d98ea715211096c21db786b4abb3b7225f77d20fb126c4c836e22b3298d321814d8d4765904b39f9c311d221667f9056d5fa08427d2e33801cdb898a9c6502ae207b3d34eca144cc872ebe24d8728fd768c141b75352917d7c3e031fe03f0dbe3603375ab12d40f5f5b7879b370db275004ec70b3054572ae34d75c9a0b074ddf8310819a18c923508f15145a10e6e0a08aec73582fb795c5c13c01aeb3ee84f8478a3c44fe133c37d0c9b3e7cf0089b437e6141fa85ce59f41b1618b56603cc4f10c861bf98b63df17964a4109f0d588276aad8bc62c05261011ddb83b61c67ee03730fa844b1e51e317cf107c4a24d7a3cf16fc67298513eecce436bcca3,
  0x173d49c0c31d7214dcb1440400315105d075da40d40971a60335457e5be9aff235c69f80a1e0b366595e1ab54d25d6cb888634d4d736635c7cbd1843b4962679788594435e0f5859cef23194665a91c6008e940b7cd8a387f754ee69558bd77f8e6f6241bcd50818624a90cd18cae15580de3815021c9e478de5312a123c02f0be56bc905b20f81b2257d0ab1228cb62188167265c72c0b65eb333accfc11ecde06b70e18213183977000ff62cdc4d76a6328699c3891ae48624b3185e7b29c975d7450d4c7221f44204190c6cc87460a34a1ba5a4f729e18b5859325071dbbe4904f1b458073c260d51a20c9f1312dd77d70a591f8468d5086c620c1908f6e71f0b102ac010c38b4f4e8e9605e6b3637e72741af08848cd35b87c840743d2191498827b01215f1c6128b5555f67a97fe65d9c2b5ea5c9b1309217744209d24ed82048850258bd50cc33550c650246b213bda5c22747f473a518f388188b7a2a06618051b57381f4a802c03b4d3ca444620a3317d46302e461461bd87382001ec4885c7e72588a9a056238562d93fd2d21f4b4545da82e4d93261209b55729f5b44f5781194d37909ac51919d5f9b2ec498d82642594699d847790d7015602ab76e92c720194f02c388471e186b95650e3d8e643ed72e9b887a349dd7b50b1f0188ccb40092ce618639135856154b71784612d18573ec1141cd01ee2bdd16744187e2231dd0e385140c864870982b203040ba27947b99927c7511c667926c13788f45a4616468e41807aad71909749995315a73605c33d006a0df7c58a3072ad2ae7c7d3f33e9c4fb01d22752359e1538d498573722d26288ecb287200c3eb1a725931bd568ad7785b7c001537569671416d5352dfa3395583f514072c03fdbe4090d18803bc10c30240b95a389f25d99d070c38b927bd8583260996f70e8a166e0e1157e2c8284cf42f5532008203bdc461dd5f9730282593558f615e09f7b08bc76572dd7ce8e6daea854806f18885603c11eda40845ad6f59b0b6e51a33445d79155347c24409e7a64750f45a00a10692c4a2731db235ecd4924274e4329816a56e182e14cf86c68cd000f102d4245e594c341b9dc474556e80fae26f14cc24e21eddf35c814c42acc9118a953933d989b76aba08f31f1e0446759e30184d6f30588fd37811ab4d010de708d3893500d94893915a6cccd5d7f38c1a2bc54bf50e614665014e379cd86b422169e452c16126b5131698827952f507d2e8d2964e6e034234e0194b1999602ad39c,
  0x31adeb72e1a2e583adbb54b960a053f550d8c51e3518105b682259f607e884f3c0166a867c58377663a766fc5f11de0ab742c04b0541227067e0f9442362dc1b700f05a19d688ba50a220a4c77093a0b972e483f7c7c61935356521e80707438d13b4bb422828d076e2840b0a85704161ba121c1bc150b43cd11b79d227553e13df531d4865eccf20543dc83843222843b06ec7ffc104700c4b46adc0bd29fcdba43d1c3788a13fb5675b12011dbf001b8f8618399c771c07886fb87e27d995ad61a5d651eb991d407c21455116ac73e84a957543f845890f3041103b17994b55cf99782889ea5830615d1aa1d995b0821c4a202414085ab72acd9b95e25d4a4a51048350950901c089f1af9da617361825319bef4ac0da98209c2f50487696a781573f550fa5eb51e37c9a33a7ac47230d0575034690ed7c096948b51caa509609b80e84af53e18210b19b5d695a3985f55c1b39321be5a118c27aa460984001280a092db0ca42d18e640a643a8a8e50d043b7a1cf1861d14f25ffc2d353016da28b8ea36899f0f45bc5d5248411753710d917816cc765d86f2ed19d50ca51ca34d9aa560b44ea171d34b4156261866c9e327adc9879aa032898a14b0ec08f90d8208c3669f721d6dfed89d09527fa9cf766f9f2d7a392b4583460e663d63e2ccc57f730d502274cb434071c9022a428e0cb1bc4518603e6510dca7ec10cf2fc020054920a712111938c0c3f48c340180fb022517401ef57b82d63f2dbfd5409a760c8d710845c2818605a4d7588b43661e1e4516cb29113c44e331dae65981f120dd49955ad4e194020b4989a081a8a48ecf543a2c4406827c2f9887e6e80a2a8130b9e58002b9248446f4c20fbc63d62f12414ac5494584f63d076233ad6e758f5ecb84006e8844964a70960090e7d01776cca4c6574d5874f499b772945b07a82854a603fc074c5c356f5c4c40b9bf15495e3b7a1cb5c7c2173315ec9ee1c8e26e482ccf917d9b3f0c99dde29389de7f48aa0817586a688ca1a72d555369404fb486062f2b598103c5806c6c150494b1c64482907fe258465503042ab1ffd30478d1480676439b895d08c68c55a8724003d47dcb2f41f52f9506c79831ac4f60790b572955cd23e78cea784a07f75648e92f2076f1319a8559e09ac809815d033606d5a05f531afd18443c450551bd916679608086f5dfc2265d6266813a81d44d0b4a1a0b16854f93844890427a1a0b6f505c31d2e20e0c5047a52205e92d68e2a12405cd67e1bb646dd3af]
private def topCoeffPages : Array (Array ℕ) := #[topCoeffPage0,topCoeffPage1]
private def topCoeff (i : ℕ) : ℕ := ((topCoeffPages[i/8]?).getD #[])[i%8]?.getD 0
private def leadingRowsAt (index : ℕ) : Prop := rowOK data.radix 9157 532 520 (data.digit (topCoeff index)) data.ordinaryWide (oneAt (507+index))=true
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
private theorem leadingRows (i : Fin 13) : rowOK data.radix 9157 532 520 (data.digit (topCoeff i.val)) data.ordinaryWide (oneAt (507+i.val))=true := by
  simpa only [leadingRowsAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append leadingRowsFrom0 leadingRowsFrom2) (rowRange_append leadingRowsFrom4 leadingRowsFrom6)) (rowRange_append (rowRange_append leadingRowsFrom8 leadingRowsFrom10) leadingRowsFrom12)) i)
private def coefficientRows : Matrix (Fin 13) (Fin 532) (ZMod 9157) :=
  fun i d => data.digit (topCoeff i.val) d.val
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ordinaryInjective :
    Function.Injective (ordinary (36 : ZMod 9157) data.color data.normal 40).mulVec := by
  let x := fun d : Fin 532 => ((36 : ZMod 9157)^data.color d)⁻¹
  have phases (i j : ℕ) : (((36 : ZMod 9157)^(i*j))⁻¹)=(((36 : ZMod 9157)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (36 : ZMod 9157) data.color data.normal 40=
      Friedland430Leading.samples x data.normal 40 := by
    ext d tl
    change ((36 : ZMod 9157)^(tl.1.val*data.color d))⁻¹ * _ = ((36 ^ data.color d : ZMod 9157)⁻¹)^tl.1.val * _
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
    data.row_cast 36 rootChecks.2 rootChecks.1,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq
private def packet8x7CoeffsPage0 : Array ℕ := #[
  0x22262eb09b728e89a404e0094130929e423d27e8e3dd12445110c8239b3c18361202611db365f4d5e88f44de3115d3e6661a221054eec6c3c686038860c888cce0286c580515132411e1c8918c115a4adca995738bba490538a024df331e003d21a20e6c1fc93127c18231621dcd929cd8bb5bb10bc44518ed03006835ac1bd304360d8347026c0aa834a1b3510d490c7da262619b320816f7f820775034eb1,
  0x60559093c446261c9702e01e6189d625e251698a10bdd60e56e88e61dda2409ad70b0d27b078d19a1fba148593d6dc07d169d21d078c56fc3650dd222b4e7c4d938e52ec30a81b167fc91721a224e0e481b425482bc1f460ce1df15c47c55a0b83fcf328bce133446c7e20b9a1891dc523c12cdc8f7e6476f5be04d92b249ab45cdb528a28d3e3e553ad45c804e792235c44882e3795c8a785da1d555e2249,
  0x90c8ebd75f507d19d3dd981135445960a199444e209ab41b221217d01004099ed01f3cdb94afce732e200593b4d00f852a37274fdf218b9993a410dfcf1a790e22b00b3561d942774f935e2e2c2066920af53ea142c01845d224a1e5451590316e1c27182442b679618151da580d7acd9e55658ea932561a93a459cd36edfe011d43943f61ee34f6d58d1f11c464d8c0d62a1c44e690815a476544469cd285,
  0x22da3465ea02cad709486077b269c9ed3a1d2518ab63468cbdfb1137cc8d2ec030f3779a76091dfe780e9fe9808526d0a01e5d79cdbee547da2b23000b2150ce937aacc925a80fcc376d2e95c4473c4864a5b80f1a132895c6a682cad208003443d304d26034825017912051706ec816180d20803cf0171bb06fb4fc08aacc2638d8e98105137e68e4c317fd99f7200856628a02d503f53bc10c17da106448d,
  0xcf739a1ddb3b7defd55b03dd566c1754c35f096821af8349df2933c97357f6d2a974d82b56b4c2331fc955c5af204f757c8d01cc21954ef5b4e100c4ec72b0c0f40cdb2682b10708ee98698695e3f356dceb20ea0b51f2d1630d591f572157635e25ed5009db3e62296b57949f271de621c2cc4e6c0c99c6b5b7084c4a0946a5b6978a187d3aa4bd1d4b5f29eb10e2961580c996d6258ccf62bc26638296bc,
  0x3db056db0b045d7cb6e540547a71fb70bc4a3e0ac13928698233228df6777e6107651196050355090e80cee2b8c51366fcbaa331c71657818381174c7d51a8b834c98d6b6ff5ee62894cda06a4df658c4db34071a9d51e872b754237616b22a56331c936dd6036375d75e3a013ea7d616e6543114828186bd08391b962d0d1c6b61b8f28de0e90b1e30a1511fe97b20bb852960135a3a113724e01b28b2329,
  0x17131384a682530e644469c198e4cd3a606dc3427816575981da56eb00bb3259ce56fc0fda75421111b9566a330a0c328be170640134978811b966718cc2eee02d46a007a2fb5fef51dd71f7f2d23e7a149923305b0436b5d108e65cef7dc4e7f43b1e4a6a9d68e356186785d068072b446f39d94191b903765b74e0e60c4238606d8984aa8c3b606c0d350c8b887881afb5d08a03721912307e5eda0320bd9,
  0x10bc5c54e92490d6483e4202e1b221623074f1400fe10f0b1d8fa7e54b412d250740c6cb1c82aa29975494fb47555d4527c5344419f617e64ebe288db581361f49034ce90719138a20b424b101618c418ccc86c6dc9408edc631ef8712837cfec5174cbb06d8806774cf9932089ee61c48195f745f17450461710982837641bf64d13222afdcc61dc88056fd13327da4da181f9f3446c8bc443e854e40b553b]
private def packet8x7CoeffsPage1 : Array ℕ := #[
  0x15766e90eb306695b628ade2667b1e5672ddd7744b045954504c9228815273c577244a439f2991bed2c505a524644607569e0d8144d1983b158b60f8e3c31b8471640da5f280481711d05ca0eb50dc08e55c04bb9f568ef123b7d71311302a0c265f8cd7094a10c180a0174079f681998cc84c2d1be1705429002625121109618ae4c4b52e80c04ce430e86641c52cde2983f4944a7dcc9f0296c0a73260d86,
  0x69223e984e2bd159e5e6cced53647dc7e993ca2fd17516db086585e812343303c35238b9d8538276578cbc721b124403442ed27cc62a4a3cba734023ab54059d182bc6ea756cf7d58a0d8a740d50b0d4ca582c0953980540b133360243989f7c6b55ea422c191f3be9ab540d5ec06f5809c60107d588acb1150957e320515f1477104c6c6cb16182580c203d7dc1c0488a3bd84dd5a1d6e23e2cd537015e90,
  0x1ae08d71cc357a1e3a877a1382cd8a10234ccd33089f643fdcbaf5eb533642420e983bc91d86cdd8b82212ae83a5dd1277d43d2b5c2f964ce37c517e068721994b01cd3d18914d605ef02fa5c1cc33441984088822ba0dcd48372dc62a8279691240a33057f99f332a1ed948b1a965c30c2c4f2de9e516d26281c427841d42c761f9151452d19130015d570c5e8d33303a37c461d82810cf10ca993b440128a,
  0x231c4751be06ab5f2807652243c41bee0885ada61b86c61e0d39a3f6894a373485505dd0954be4ce90ff937072d18e14b6e1a00215afb19f179929aa35a02c593f72319927cf21c82745ddd8134f6080cd9347cf025b22bcf46884d827272d6c487bcd7b6e59a99185ca3c11a20930a496a0804c61d3764ef303344ba08323a738f931d3f7106413a507d32f020f2288d1358b02f68ac4d2f4ec8b6305ae2d1,
  0x13d51ce13e64f6c7fb65715f573242b637edd5d017909f143d5c757651447e397304e8e1483e61625225c437350cd4d17acbbd33d53c16ce1a837c944d51ec4d6e88c8f165f606180820b3615bd1ed5339e0614e50c758c46c78b2dc3a25216b429701bf05edbf92cbd456498d0390e98f081ec15092a98c0871d4439623c7bc4efd42e3c85c9e45757b45f68cd24145d2e4819aea1fb15223079f2d2091b95,
  0x3b276e48cb7a34b37441812a2569c1301ac1c603c417f3bda10352e49f0526df5a1bd9b7a6494b5860523932c7e19f13741da1fa0184667121241256ab4c755c2443807b26a9c690a40230525811d73e1a7a2eb1c7151291ec18b4b2881be1fe42d8dfa192157e3b021a06f342082f20f7c8b908e9825c0254180846619c4444a516ad09bde7502fccee0ffcb370a59c1d1c6de8b0ea55284af546763e4937,
  0x2f860b865f51559dd00d87a887dcfff55b80d73b09288118e2c176f43b2292085f491d9b556c9bd70a142cd82c43982114fb86fec052848498a47760006e1dc533255c755a81ea9552187f6dd5dcc58aa32c0a41d901f844ea5505d9b4889d4877c9a1b60f1b130f1232d03e4a781f944cf18b11c620089aa2e3dc46225474269ed1f32fc5e7127955d3853184e513444f79a55b4251dd741e9c1a626459a0,
  0x131d1e392cd43fdb2b15495af7d9c36d0949cb935c1c6749e8a1a10507102b9dac513de3330c804c4306004f8da1a975dc50d45ffc44a1a81fa61c69eb02ecc7323a71b211764dc51088ffe2b3c3d90e3deb01aa49355d4939242cca961381c2d79562b770e81356b64c440baa0a05419efd57316ce74fe05517c93123860dc01b2039e54adbf05968ad05a692ea853e2b589dca604dd59bc1c0961a56be2c3]
private def packet8x7CoeffsPage2 : Array ℕ := #[
  0x12f353b846f06cdaf15e799bf6c7d87c73a858f0c4c8b3399da8a6de9e2159d435c87c0ff71da0af40020d87843416682b223342489b07b64e5c3fbd7da85b48713ee96831de42116c4081025bc00e819506f6aa577e4b449e46a9dab840ddf02739cfa66878bbc74c5e58759579680a57b3327126170a90ca50b23ad212206978bc5643cb9541541145e80dd3483efd4f2493439860812662b1de6967bd48b,
  0x162954e9b6085894b7128963642b94fa20b8597804d1fe1a686765cd442779cdb2b04c958723f1f3c50a825b386d0e8192cf078d748ea18040bb223874244e5d1f875dc853eb20be14bcef74401135690160567694c206813003b2982b5d7daae41c02c95071f7b226568445684c8631c78856f00e37555fc12f481ed5d120696df210c6e41fdd5cedad404b0b216044de44e45c9e7d20e891169b6c26dccd3,
  0x1d038871d934da1b133bce2f725790725c24dde4430d88053a2e110043a9182142052d10127145c8e7b1dd456dd98341cc9a635e55032321c2090f018b13be97c66accc52064094734be0f045c95d178b218c50546a72efccf125bd57471d97800881294054d72b0dcda5230913bb0b441960c8622760dd04725485c04a8d1376f712f3275dc984c007cc528d5866dc523558f17183cb4c2245643c03686351,
  0x14c08745b6342d0f2938d46693d5cc00368169c8d414282e6cf270aa844d75dcee14740e3d0fa500c2d8ca30081886c7e38f5148b47532d8811e332d22d06be2132c0633a2e1e39884b989c09acd8f3ac96ab0b3d1251fc0fb30c59cbd4ca94cd19dccb01bac0c4501980e4829f7c05a9ed60f34a0f604585f09d06fb1338c93037deb61161bff6e0e30f856147d694dfca7cfa2e054a5d22674d6a769e4ca2,
  0x17552f0dd35dec06918e580267cdc287d40e2484d54d034ede18324909a734604d4f54f3a5dc4fb0530db8757e4a9e51dcaff89493c429058dc8e9971a2dd0b4647860be1bb9a2268257706539ec96b15eff37696bf56a5884545d567589d04c02cc5802624b2b344de4b31b9adb83d4a326019b1f0ce05f2729c68431be17353891d86b755108a6930403e1aa053321dc4c09ba254ce13484c9af30a4e380,
  0x19194bf1ff0607174d3da08ee7958f5c44c15de1a8194a21e543a6b98e00687529b4540f4673a1ce7864d5d97f4c3c222fa18d24e630949c8ee16834d2c177d0af5ca99d2704439557a104882f610e4489524026133536f9bf9163e0c871e0c1188702eb8ebc0397631ea910d94c72b595eb1f70592688517b793cea969ac42a67a56c411351fd08b194d3ea07f388a18827b15a130d1d6d236e908237057c8,
  0x1e237bb145e2db473169ea1b4177a36d1718b4a64b229b230dc2b7b608b68be1a1651d125b83c4a834fe61bf5fc862c252e01f0989fcb4e4534b2f5065f11112a36d6542742383798d2c21b3cb5b062c8d0cb6bb8c0f38e845f0b6031316048492cfc8df240a0896774af568697951b705875c34e15496cf2f6b518c78b38c22786c4fb7c4db4e7084f0611cc4e22e049211fdc3f12ae20f924901b40a7d883,
  0xd3866517f618021b926496871a65e9e7f983524288a916c4d1466710f2953f58d640e84138bd5ba913a88856f15e55117578945bcee23bfc13a236e29a688596a6d8039a10541d414506143b79e3d44a559c68597d77a58b1e56e04870d24923257105c8795a7020dcd6a5320fb22eb98cd2b0d1db773485d4c54c1151ac2fd74e800e1c300c22e3e0df4c69e94339de2039198c9146c6bc0bdc593169d5a9]
private def packet8x7CoeffsPage3 : Array ℕ := #[
  0x16e34ec9f5328e808f10b08577e15eaa3910146116d3c805f4a661d850a000f471539fce68259dbec6069d9f64486583e3cc5f4a3d9cb6ec0792243dd4125501fe2a28e023c511e170cdd284b5522b4cacc0c7b21d7e0281e5004412b0025c7c70d594bf2ea9ebb73959864c381131c2040f7d45ff78bbd857338d77166f07778ca86565f69e6a096506b44912de2974969498064a50e55a241f6040143870d,
  0x1c933ecdb6604741733c741224a4cf196f380e82b21efa61487f96ed00676b31a071b081a55a38bf2556cffe0d5012f6120ab885d14f51b44ff02271e6133416e680b59cd3a9dd965d808ca134c95040f10c75419a2c2a3de700dd4e5f14ec05f1718d4d37dd9ef7a31e68865c7bd09fd0858a34e552598b3606e5aae6940a618a80ea90419a7047302520a7525932086f64c14a9f5328823469952f2178c8f,
  0x8c9892e1157c69c327180d2f4da8edb3681b4f2d840e11f89c471bc96ae5a3e2302f355534e3c0cb4d120da001ca2681ac4f55dfcbfd476d8342eb09ef8584afe64d808188bc99931204253ea83aa37c8a3774dda5d00cc5cb84a9e541e790107c694667bf1a5282954047015d0e38a01bc63e15c460ea1fb1c5c1897479f7e3c98aa66569be146f8ad44ab923c030d4492a961568d78aac2c1c71026a55f9,
  0x7728f110bb61987dc77451894338e1c653463658d83d038d9ec03ab510c2e2dcac237144f1e3c4c414008c10d6c50f4ffcba750300dd2c385055244c832dd18de76094952b5cf8b0a38cd18730bbb6cf0cb07afe27f320d0f54330e7b859d05e6f7a2cd187d0ce2fba361317c2a700cd05a7eb5ab13d706551ab612f6de217982e14b5221c7aa1545db703402c481c113f827c4a736804863b5e19d154422d,
  0x177354421fd185d64a05995477cb223a710db5506412fd73ec86b61640bc0676114303d4e00e6c9bb4514346061d13248c4c6531b059c01e44810dd9cd146a4aa987696ea4f60e9186983108279eff1035b210a2c3a722645316b8d54a0f684810f5df4e156e21b5dc0566592566844391ba4025844027cf562a94d1c479944e17d1717044531e561c0a414f1ad3471c4fb6e2c00a27a1c6b45a81ea4af4eaf,
  0x1b2a01dc47c56cc34b3b09bc768790ee15d17016dacea5868a05946b5f160e319bb7c51a8970e53550a19e0e19495e71784bcd3c257aa01c088467514d956acabc0c594c03cc156e76b08c7472cf8d69b4b0d8c062d81fa508d79100a95a684db15f0a3230c816b614581f650c5a764855b75889eb749e0b2c77cd8e06741202134c3f015d60f3091e0370a4d0fa103021847385d86618c265474c7b6a0ce1f,
  0xf6e6269dea41746bc4f74b0e7cf19dc19153194216161713180745713451bd9aab6070f496ce92be163e1330c58a144044c254c414351668cc97cf8a4225011ce2488f1f54e831947e8b123078f29583436085dcd6c0cb941c3bbc88a55459774e8d4571225c2659c8de03f6037485ee29d20496d84d1c4b30f042ba85d1afd0918d59146863d62c006d3c1cdf862e234f784d0595c60b9e8020e758984d53,
  0x14f20229a2f06fc3c701506878354b6c61f980120013bf2275bd719d130628b5e7d4dddb193fad24611522642c2083c2f9c5316df047505c08fb1bbd0931e850096171b2983ce3311985e887b919e45598eb03890f2f696d0ba67de27263edda67b2daf838f461e06a10fe82c9ccb8e9984060f0b6616f9ed610a05673c204da4ea190c44a0f6920ed4610fb8cfc5a3a2f544a863d886a37060ce02508796ae]
private def packet8x7CoeffsPage4 : Array ℕ := #[
  0x1e3f6c59c9e0e20257418d11c0f45aba5630fc84c3811a2ed046b7e9626f5a5225381951c769753de53ac78658163ac88a867c751479e7930c90319a2021350f7f82b18326a28cbe5ffc5ea034c6267d84c9b3719f1636e967b2ab5a0524cda901ec23a35de0167207439d65cd4e922047502f84b752d6c6a70c3985234c07d9736dce48625c87699c8497780c175f2e0e60338c4d042c0c306a446e548d350,
  0x65078314dd42d86243b30ea009294705cca2136c9deb78ded4b3272944959c57441c58c0e1f9cd8220e8a5037e5e0730d8e9a0da16b916fd39e80fc28f8ba926a47fd0087c2e0d11f20c24588082041288c982dc1f58cf42941db5814603c5e27b2d7224ee81675ada0a77fc0d1a0ebd1154370f2d4cd1e931ec007e86111a207c06db4cc1af64af83153a5cb26484c63544fc5258e48a2e46044f762f8558,
  0x14c27625e022878c582fd99085f3d6f74e65bed19ecd1c2e508718d9132c0eec85a1ce4a697d0cf0a51b9c1b09853a05ed9563729a2bc4ed5b228511f205056317481d79c3accdc960514c86eb4ea64a2d6af5b31a2480286b286390981610a5437902fc8100a975a8129301987ba5ed8a2e79422c5797dbf680b174d8c610e45db96e379d1dec6191f2f3b8214c42a1afe891c4cd8e9d90b2ac02bd1b98818,
  0xc7204430a7c683503b54cb9352140d18c56447eb4d253f78f282d7ddb33741ac941ec78449657a164d048f29e46b130a115a36c064778ed48c4e10c5e1c3d8c81561d402a5de625459dad5a0007523b971b3a4234d11e00e5505df18581537f5194656683191d3968ea886f80c32f7191b471a03467b0e226730663192e0a423acdee0fccf248272273771932485d82d21ded1068475d4d544c5871e000a5,
  0xd463864a0600fd7741115c6d4d49648449595562757c0516ca9d3bc12550d860de09106247a58c743a4937f77fd318734ca5131390823c4183d2929bcc3ccd8be09f8198845c0ec56b8d34195ce970bb9ebd2a30db0582c02a55a62f885709176a4e2e2178c7af295860740441b048215542274dac587883a632c71a55f228d40c13f08b2132f1fd0e6d7fc0c8c187d9226bea2496c9cbd94165c782d84bcb,
  0x22566bccca4470577e149d5bd47985ac7d655f2523d840623008b7dc88ed1429c7643a8d9b8be863c403c30b4b6a21e329a0278efd0e66b6da22702465261d11f98e703151acd1c555fc7eb41a082e51fce564d4d3171178742228625a88b81ee3ff86205e3c5682a401448158f670ef08a66e717820d7e2f8342cdc408a96ad3960b520f7608703884302f661a6833987e0bdc0848868abd467969e347403a,
  0x92a55f02b266745b5591a12a6368e226cd89bf5ab19b328b50e6261d10a82742ad6f1134451d52633b59f48775137c10bd03e116096a28016841df5f3c73906256ae5f9c3469e7c6b74dcb510e15875811e24d5d88832ed33f39d43bb65717cd7e1dbd60d6d84980f16e06199cfe60edb322a59c7b5a49c356ef5c09036406e7c65040054152249c00b05188a433fb18ce7c48f7a761dc774a1212923422b5,
  0x224f0c61a1063895db34515a431c522836182000b11fd255f975f3514f982d2a28c157232755e8e8c5078519657619a2fa1f787741804066cea67421c0c32001807da6066604a1b64bd5def2f285e9164891a6fd872069e1cb3285586c8460515842029034f5d6676f1b574adcbd0238925d453930b701c6353570cfb26109bf8cb1d423fa1d2a78e8625885417200c805d5a39a50752523911e1a916800cb4]
private def packet8x7CoeffsPage5 : Array ℕ := #[
  0x1e4430b50ca62b845c1ac997f7e889111140e2a74300297ec167f003e3a95dc59ac5900a3a8b04f0682b5bcc37854b70fe5c661929fb81528a203829b4e0b463b75dd1bdc36b180d4d9d5b244c9ca44c843700304cf9423063e2b561c51c558e064f2336716540326b5b4902680a11584877692c610886217f2ab1569655072639b93615790b4749a81d2043cc7d264028078593078d1569c6c59f093acd141,
  0x1a8c81262912ca8d248d3c6a362721152039f113a30cc5898218982b5ece1fa82021835a164dccf9970451ec2e8da67498844f4ef989d3aca27e3c6d7ac873d8386d6cbf3163439e623999d2d0801d6bae2af5cc508a0651cc98b202315fb9e5768118090b5934d74b20d12e3d9e46e262714238ec200bd9db7eac27e59501050ecdef169561252dec8ba7b8914d14fd7e4435120f4530aae21fdb38234c400,
  0x22b25a493c06b94d4603c0f352b1d1712041433332cf0163fa2e959288f73d1decd3f513787990712751c6513065eb44eb131c205495168547c73fde2714c6d4ee89d0cc979001360ce13261d55ef5572039f3d500c360160044a69c864d998a67b8836828007b47591ba12ef07145a35f453850b1e55dc22856f93168ae4fe9114173b0ae8b5205b022e16b171a24fd1007715b6e540166287b0629848d53d,
  0x1a78161832f5b91e2b5574879709d2293bf07de08d5cba17242825f0cf1129004d276e19c931b1ac980ddb9848e58da4d008ca71b13156e1917131709d42ec865377d0a4a1da8015269846e2489c492d20b04171588b0bb4c2b828049073b48163c803cc18ae1a96141d76347c184646001b541530511ddafb5d54f8a8099afc08e0bb0826904e7b8dd4102821b17e2816753399f24ad02181bb8b9a610537b,
  0x1068b561d35249639439111a0a09ffd29fc22b6a0c38c2135dbe36a062d74058f160be3b151596ee88cc7413191f0309654ae738d2a1201c285789921305e81f07b9cbdf5b693192c78bae854d46b46cda31288dd728c35da16e11cd95901735451dfdf22b180e5439ca31a453c9867c5eb1c84535754936036ddffe83f9e9620f5beb5f6952979a8f5a0cb80c8220d4f38e8c402095866178187f022bc5d5,
  0x1108a61d456d5414429c9fa21f48b455d8596e8df899d62991e4792db9643c47668c81839006cb8277315f688d0c7a0819b7b390dafa7021904506c23b46b83ab76f03ac3c80e9376917643cc5b055e14422532cb7148a4bb54d59cd536a96ee70417057381ee80de41150dcdfa62fe8101280987135013a685619656e41ce44d611c03775ceb610d6f787c16e648a48c84d2492b57091532e399d465bd518,
  0x69d69f17ca36d90a329ea01f1f8c510894d83d6b709b932b199d7e6050763c055e3124a5e0c49d9a743cf9f0e484aa7c5c2e85c5855f1c922ad7a920bf2fec5850bbcb212d609310c482fd82f4dfb5e8610c75609d60c28e2664ed633879809a74161c8166e3a4574948b826d0e070b93c060fe0ae3da160471d5c6223a80ea10f43a54001bdb49c212c57881265bf4b6573f119f423cf618c798e63099cda,
  0x1dce2fb479f498dc6027a485a60044dd0b341e77cea33d887039e6cf5da158be3a04cf8e9389993c93f24dd776052e427742e4885504c46d150b1fb422c5e697948ba8ce28e28ecd639814688a1298769a0fe549cfe83ce15857d1d15e4ae5c2b586d9025a4860e54609674a3ca0846e547649cca4040847b580a08081d8d009540a23518a926a554563087a158e706918e4a051625fb57f5702232e4eed52e]
private def packet8x7CoeffsPage6 : Array ℕ := #[
  0x163401f60bc0474e275e2c0dc4e2dde65b9e13888120f567f90e4562c97a8d44c6180c9cc52c85fdf488482c16f625f601a1032391dea03f40243db904278617520e50c9b2b3dd786a6ce941f8094f752d1ee57008a38410ebc68a5ddd03a153b827187f6b050111f9d41b0e111ce22ac6503a88a8b001df3525bc23d7cadd718651f330cf17c83ddcdcc0a5959282208157fec76784ac0e852cccdd00a197c,
  0x19cb39250e08a9cc607c65c8a20a18c70028ecc7fcdd7b12e839f834c77e8c214324a5217b3980a940efa0bb361081030722844520df172acd7f4eb07ca7a6e02228a42717ce9542499c59125216bd1611ac2450db9f449c61a224d5316ca53347f9d6da621639e615d8a966c835a629002113f5ad040e9c447dfcec9890cf23170c18c7b44c102c0a39e72ad9633fc52420abd2f169d409b4d98a584300e58,
  0xdc30a94a481f019d57fc529f27984715769dbb0665f843761b1942f60e68329b7407750e9825054269507ed562941a33b5b77211123483f03ea0eca3b45b7de2c879c8f56a4570d57c4da98efe2b0707495372541be4d2c94831141d92bfa03873c0600704069c4d459d352fa168181407433a0be63458448769983b36c0e7c5bb5c2552d52f40611a4d32f6191896cd2049c614679f500c47e100e6b18702,
  0xdf052d196495180e1ed0d377bc908507f5be2792cc661b5dff625c4474668943c413c1113eb8e60875083f4ee21fc41fc508578103b091cb7a549d95a6e3e3b88ce5bfc1be15a31a909151bf403b443c16900b8c3233e93177f4c9ae3a4c4b0317deee45e1b2b0df8a5c46901f34bd4b4381ad39d5344df833a43cb77d43096d1628403b510f13b23572475ee488721d23f0dc0013e4f806ae0fce72f125d,
  0x21ad3f25d382775ee848c91d15d2484e2bd1f1c38cd5317e493ea80f521b0d5100158944695d593c144e91678d1d5c678744ea6ad4fdc4be0fcd17aa2bc7c401e48d8c3bb445c0865e30c3607aa1386ff8ccf34d19b31d30fb05d8538a5470e5704e105641e099332a49282ca40fd527008956b1c7a6d549e736e0c5a553d3db88f8daf1ba973532b1f55866df5f7d55102661cf9946ad8142f1d3de7df5e0c,
  0x1b475b6dcd8637dc4012c196c528dd23069428a5c41cd21701d2047e1af5024c2bd038122189b900440d03ff4d79a7f552812a0d3153a6fba27400b4a0f2bbde3e2181c7125b05f0466d715573df320e848ac87422cd5149d387bfd3e2068a117690c7f80449fd00481e4f5e3d02467459ef41f943f1e561646c8a3a534c4ad21560181763815709890fc837de5a85c1c7e2bcc6e362c811361b15681994d38,
  0x16203e9882c80e9b19511c4dd6c091184045bf7158112d4710fcb6c5133a68490a977f114e624804e443cfb23721076555e33986d1c3924e42875c456281c4c2377fd17351da14bf3b25d2d83a013033814b07e644515980b5e6bbd01d8938a6c44583ec745546e0b3e0590c6a1db27c130279557558d35cdb7fd821d6ab618c270ce1f67690c21839dcb69f5d62829a31a6249e4a38390ae3f948a26e99531,
  0x15b2066c506192c6fc53c5e35641c0dc58d9a9e46ee14287fc9828b78a1d5bcc67582c88dd0e9913c1d71caa539e0b9095587d0fc10cc51319b130682d01fad28e249c3c212846a224d943a510629b2d901ab3e19a285448ad5294df3715a48255be442645bcbab3d7468d4b157cb351176615e0945280d1566cf0afa03e0d1639c9f7a295e1d3638205170c42595b8189e88916f18b794d47824bbd4e14cdb]
private def packet8x7CoeffsPage7 : Array ℕ := #[
  0x12e53d4c2c972e45e51b0c6025a4218241b1c9f570171e57ccc71693c59e56b81382e90f423244b0b62bd1a80cfc18506d8351428a1ca27d081e16f0eab8680dae4cf17af4cb0cac00c98a1631c96552d9dd40374f686511ce656dd8d00da63846340bb32abcb4b8bcc1af514d18c0e6d7bc598c4611f196e368b9dce7ad86bb1661aae08811aa69256096504d8441c0e7b280d08a83cdba584dce6a09d10bb,
  0x120b250cdb885ac7dc3ccdf5d460434983583902464a4652891023dc5a6e0104d5e150022f8200f866639cf540bc2fb430503a467de9b3a28bce6044f612999a854dd10768f050aa36c8e0c0b0454072d89595e441677959cd23a44f7b7cf99d183999972d3c3507a2d9925c0134e0bc463f6268a5a064868362e4d9c8b15e9e05d1f3386f8a2636fd6bd4f6dd6e591421859d1daf0df54098d35d03604e2b3,
  0x1c64635cc4363a008c0029fa22114f39292e25408521e327a0e7e8b05dad8ed1ee8686df1d0e2c9a0814080549f44b72ca477b32291b51590ae4678d11515845c669d484c064452a0cf007a6bcda7a10382a930a50d457e1be38af841119c99a3540c3517e64d5f631cdd760108de014108b256868b5904b2e376836e487031a54c528b8bf1977396db2461e13e76d0e13c03e1713345875575bc82525ac719,
  0x17d015847730780e0111062fa02a527333a633624589413fd50e687411f439609c918bcb7d0864c298ac505521c40fe575c6168ddddf13a3a24e4ade2760244199824c04e0e4494e8ae61d048c811a383cfed1771a742b2c5eb73fdbe158ac5493d395b173a520088cda2b5a394380df611b265a19025654dc3d7194b2b553906ab474703500f58c90f4258bc0128d05b3652d0f6f6da07fb879c23d6e79004,
  0x1da43449aba1a09a6981110d87ab61fb5a349fd105d6fa315978a299a0e93fd21a432191372695224370cbbf5cfc2561b9015f8d796db4495f9e6bc09a13821c7e89448188b7dd57630d8ba56493bd83218a859280b25ddd5d96fe804a2bf069934186dc1a7caa569e8acd75a400f272dd7d551855f5c8208031dd6f62db208b2200b9a06d02a93c389610b25812890c58c41180c53c086ac5449c0355b5314,
  0x167a82c546d1db8e5f51361d61bb9155201c9974275dd433fdd334425c667e093b804bde330d91827191ca237011b9944fc966802c2677da4a027dca2eb241214e4bbcea44309564441d46347962560b6c41f653dac00d3dd583bf0d281c7d59c40fe0d021bcbd878888a6100c7bd5fe46fb82309f54995c6e027165d6cf0cef8894f710af5ba458ad5186d3e2230c1d075140d05c10608207bc98121ac1507,
  0x17b14e947f3c514053ff01432dd92e3044099c1f0dd012684f10897584b8a0409902b9c3d78c069a47be3240c4c41568d571768b5e550ba05566b3c8de6d55bfe2add2662fc547d8588e075129b7605f8dc124742415b39f446e344b458b62a36f44d3e63683ee836d3a188d1fd027c1033862552b28487a463c525f8a10e4f6fc47781910d224f31fac15414c14725eb1103d5616d845867bb12be254422f,
  0x420671965a7049360586c59b45bc9ea3971c7470d1c11350808f70fdd4553be0cb3db9cbc371d6485425a2a06b9ada2aa5abc4aac8c274f8a9552b621c11f869407750944b20a81747988846c55e71148bcf2a28e3119808c43a75d665eb1f3029d45895549e903b094128084db44e78fcf5ce1f5c3ed421843e92b66c10efa6d48e8c17e82ac67220a211710e85ae0770504c89802c15535adcc0060107c8]
private def packet8x7CoeffsPage8 : Array ℕ := #[
  0x1614633c9cb81ce0a54475f815f7610e546d2ef66ce2805e5e0f676fdb985f7cd792ea221889e858811ee3b84d9dfd17a6851e634509c1e38a03457135014181b35d8d0056ab4ddd2a642867c796e816912b9179c92a8a2e05f1ba056276e1f9200e1de264a849e6699bd65f716791ac1f50656929238d211451787e047ac8553b900f253cd264076147505245222de539d8dc06d00354b6d57e412506897a3,
  0x4173b752f226e1da66169957687023142095ae115ca5042557ab5294c194ae5b987649f3267892bc17950be6c8013e5488d6989d09c117718116e1158854a58e84f58c7f32b818245022514094c657e0cda94ad099783a495739e43f21cacdb2577df9829b5c5d3e3931512ad31f4929528505c9ac61ed5e3860014e0ba53b169d9adc240c20659cc06f593d00d6de47d28d021782924fcb4bb1f5a8d9c1b6,
  0x1b9a0689a7e1b1d5245dcd2e77c4547c8bed5bc309168b5c4461505d5a5f394903004b40700bc4ad638c43f4265cff319253eb08bcdd4535d32f58d47e95228bca74f62037cf9d1562cc0e962481fd840d39c75791886de4f65423137050687818141cac2e954316e8ceec2b753f9294978d839c00d1234bbd37d03343e49ca33d35c761d3d45c33fdf5b0ff59e72590bdf2035bfe7a8052c3de582e6710b3e,
  0x9ca75195f74f28efa59e5c6c3bf0ae2892d3996118875581ca0507f073127e90e1773e2b300ddd8184e41fe7604e3c4e4585c6e519d38250de40f4db693494bc93d0c1d9404dc697108d1805bd0d26c45a9918ddad4610c8b0764d71418609b85830f8c794168a0180cdd0a402cf417d58f6fcd8b82fd89ea47bd97202e8e934ee41bc0bb45b33fb1b9d1a7587173b2201432d46472bd96c7b59b5a5764a8e,
  0x2f00a797565771393179482409115714a99ac064cd1aa252532c291e20314d45da2ccc4ef64f84f24f65b038eb1fc804cd8088b2422f3c091974ee9574385177d7c95d573bdd0bd52f116672dd0392af02fa12b2093388051e3bf10e26d2d0c42b1493820940dd57284238e823b510646961ab9faf39ad5f11da9a58036e2f2875c7dd55d50fb22ed81304415210288d3e818cb55540917c2250ba10f5c12b,
  0x3f3716dcc539d9ba1818c504002c6d388a49313f68dee017922d69d23505d840268ef959476f05c23488a80771d801225c87570b5e2989f07e67b7c3ec21a4c961f8cebe70802b368d19912d209d88dc924a39083990d05b5c895965863e62602e70a9160f05e820a200c5cd62dc83ad2345afe1500c0ccc684084f1400a1813f5ceb034444ac2d2db028b2da751ce4ff5296540e3379cfe6af9a3b522de79,
  0x1ea545f150f567cddb378db755b98e1454216a072250ed10cd99f7a54a993791ad785757b23c347ad2fa60548bc5c9f20d18f41ba19c02c59582296a2e183f40eb557837b43a56d416818d475a5f721e0d65566c409c14ca054524d092047887e0470e5b213a36a2ce9d454de615536f4f1702f0d8050290a86a44e7735481cf40909a1713d3d98da4ed40ed9f0c1299c710a6c3a4814d03562119286cf5e44,
  0x2081033123233b88371fdcd257ba0b4868ad4f76c5442f6f016fe053db78484962443b8d672758c0670cc01956751ab55e1f1181922bb7341b5b2aa972936b1f2923318675c6164a0c063545fc5daf6ac4e902769177287587d264e0fe56947765a10bed6a7c8da6108fa935f93214ac4c7b0e55af585cde153d69f5757442207bc0a6e528d2bd3760e0c7eba2c3863805d3da4a0c1e51e3d76f974633b41ac]
private def packet8x7CoeffsPage9 : Array ℕ := #[
  0x72f3ac92d72d2df7e7aa958055c18ed05b4c9a59a1a7a0cf879017e448821fc8fc71890327724f0668661b215796f23e9c38718349b68c74d18683593f8af88842f451c07e30a69417db8d0a052a079ce32c1d4e38e033566386f49620f5828c03642aa2d1911b4c0530326e13324bd050b06e4c101f6885829be09d5e21d701d9d72b8d6ca9f27b4764027ceab280997c0e1dac26a99d56762cbd55019448,
  0x113026f52533a8119002c57d348b12f10c5d4d128ed5ef8e28dc7653c45353b8fb36225a2a7ad5fcb26955074cf9c013b2cbc741b51b4816ca062931bfa011dab75b861410dac13846254953d2e2d86ea8535193605a8dadb866cc63394eec0ab40b9f6629663864264bd516a010153185c222781685afcb9818485101249d935cc22487d6d9b53b59abd3511b6a5429cd141a4e283a381cc1b844135ca8d3c,
  0xc5f65497780711b7967a8be667a91503185dba1cad82085580d87a25d2c1bd180b3f102fd8575b860b956ba580da377691edb2431c1850dd4ba1b255ab45787601c2a2415c3c7728c2d73921e194044e5bf41ff15ad6b2920f1bc14a2550cf051440a2c04d51271cb9f470cfd8076694e402ae095e66dc01c7c85c33498121802bdaea796e38850dce9081156212b5ce9b497539910f805549d187379407ec,
  0x13832b843e26df0a798ae5227330905c0ed996c7bedea614085202f61f7f56183bd1855c9259b1eb3348ceac577e32c39d134388840ad2cd802d263a0807bbc0b58a0a329299239f2b1d45662d53100b497f631bc67300c53d88d3c1b9413871d14892324929e7c7ef0a817804ba24398f6887bc638006552420407ad78f829c34b99b80708c1253604096df4ba049001c879e1a5f357589b0938ffe6b25930,
  0xe5b4e150f68b19333576c8d63c94c431ef51394d850f470aca4e33b0bf4481506683b1b97828d9b4777d51d1758b8d4b420ec28353666dfe01f8ee8f790d14cf8102166f8d4833104a540c6769b7b4408436164c43381b1c4e6bf602a0105749722dde907563625449e920888b2a44502801688825838cd658348fc65d6138223fce1452346f4746579077642d45dca1528db5f3e8ef024c66304b52294362,
  0x4941278e8158288ca10943e820c066c3341c24702e30d30ad6dd7ce5e5662299ac11d16d06e6e3976fd127f27b90f386440f32c5ceba31388b23b68e861ea939b2ee591d18dd074309635b3db892d6150e5805d0ccc66046620d3446c47f0193571e1870844afc0ea00338290d9b1c75ed37c1006338f102114599f47d41cd460d1eeb3475ef761f4ee51a71d93748500349919d96f8a36a8d1dac1133469a,
  0x135286a169925c1b2d66157e1367403a5cd502b73988e474d4a322f6da8b8c55e3a2cf025a22e5ee2447db99818514055ec4e61335dc845ca0f965021a714a8bdd73b4c0b18309241ae84aa0a85dc58b84f5f0c9972e43fc4763b6a0ac5e81969302057b3275d8b2464e4974962e525713b045a55db1ca4d0b6f463785c5848a2fb956053d11be0940cc16a60cc15f45eb7548de2c1c15ae60310aa2861407b,
  0x11e1637df4c291c5575cd91dd362626934bd8e26f05bd4697c8ef5a88fda60d218a61300da110918704787b74b8dafe568dcbb7ca9975834c39f80400297ef61091428eb2862c3713ce52f92070f9e81e5be088381326f8c4ce13400574310b560dc225367fc53860ac4f36471fe61fe447b342923c40b1b7e58d22fa296900a005dbd45c71d3d1dde2590348720055c455685a06b302597c520d6d64350b48]
private def packet8x7CoeffsPage10 : Array ℕ := #[
  0x1be75dd615f17f0c0f5618f330c8482e4d5981d739c7204da443b5ec97a4765e31a072c8761c515271251e4d75e431c30162366508a7035496496b941a76804c1271b4f9d6ab196145d4d005a0d4a51e513a73d562a4499cde418a0c454cf538e36cd70289e0bd74e847f04c454e573b8c351394305026966f0f59b764b28cb33a7d4a10560faf65f47538f116007d50885319c62168ccf2a20460db03f48ef,
  0x7a87c1c4212d6dac407f43e2574c6f20c551ec66fa35e58656644bd1246213000f51884e10f25f2f04ca2787b5c4e352b8e18008180d1999877278125979d409d71c8af275e84316f5d9630fd953d7f6e3955465eac4e60d1d6e199060125ead7fac89806412730b149725c5d5117e45a3413d9dbb8410ca91e04ca614fc1f65638c0f4b45ef74ad22080901fb476044478ec13b929d5dfb417178b6edd324,
  0x234464842406e5bab0648a3c36f899d7119a224b7443925e18808385f8159d45de8c0d19522b9e5338b530f7bb952251c59080005fa7421d1ba1bd93e038453f2554894d4924fdd6ef4bc636857f78479b8a7b6042e5509c9a6c35f2a4114cba27612b45ce56330c20d9755d83bc8760aff0878f1d1320a99137e1be86fc34801b9b488199d370971e8c0db9bba2c7e0698aa97cb640d5be4324dab6e9dfa1,
  0x107c39dd94171d43e15124ff779415585470fb85260e923f3dcac011d06712ac5af5e206d366005e63e7008c17449fe45c9a7b1834af876c9dfd400c37a11f83800e944415220ada3c7d1f745d120881897391488b6d0580b6a3b01df415751ae8d017d163d5d443d544614ca238c5184d9d2da23125e9d2b973893520ed45f25f556606a25ead8a79c031bdc18d1ec98b6157590086711b636dd54e375c685,
  0x3d633da3083e08d908b7a0c539e4e893514c78236a2c0558e06a4afa07127f16966a3932f85c127819a60b91f3092c67a472d760073123058e50c1d59c700d2306ec16b66e086875d517b28a3dcde20751e73d0c77f4fa8a5f889c55a6ef478b54c81ab845527709997b07838319209dd01898cc8b762e260368ce117499a697bd1f975c00a62111dc744b589f98d64fee639a2ee4b5c7a67ce0f586ff1077,
  0x16f5082d7c5707dd7d28cd29836086cf3a79e3e4b2e0eb0318f1466e57d571c168a687854c56c8cb25b3533b72250a5731d13e505cecc2ba623e31b229a473e1948a59f6179c8fbf0f98d8b55b48ca8a65f804655ef5633c61530fd0de6f919e656e003931ec2b67b01cfc138899455b52d325c05873f784c21a5d59f31e0b2127661a546f87023b2d2e28ce5730033d74a3120cbd2ff97cf085c6023bc0e95,
  0x39e69a5e6114e509464142dd75edf8931a82aa5b7c6fc106c8db7dacc260305d0e1435d45470083059d15503f3951314ed17b52253737308fe76adc9d176616dd6e4e16a17613501d21f543d198107350fec03bcf8838484365d8cff15eec1a682cc47983b17385ab948b40052ee6b348255c5c7fc34f81542fe069d84ac27075d16b511b62d91399f33368543043f8c5c16051353b85ef77a01ff42aac676,
  0xec8b18ba03d4ce928eb825b3650da967cc7341a3095b07756846c2c50078282ee3c062162d811e6615ddf65b4e3262c9d461463c8532d7e33d0ada3730931d1048ac2a52335fec67cc7b41a40bca255d21f7639ebf00d5865405cd3f26d4b0f3a4c3ee13b1b277fd94f4428cf690fba2ba563cad96be0cf563380bd325cdd86e8dd005ec216102ad36e1149cb7760026a560c84c86ac5844254db11191dbf]
private def packet8x7CoeffsPage11 : Array ℕ := #[
  0x2560dda02f822d7a4697df2478b13d5837d3b680b0f9b3b4e12a7c5437954fdf6668a8a53167ca0b004e3c1288193058ecbd85210cca6bc5d835fe45d1157a33b2c8c33d7f7c88624a215f468d9a73ab4d6e205d9f81324e50866c1ea3910cc43999d3064488cf1be859b32c1a5e3e7db0d76be38d27f4a7255a51be1ba8d3a39284c86fa0bef413911867f5be874759065ec5fa21cf1c280b3d92f62ccf90,
  0x4e66ea4fd684f412077922910a1010970f20ca4c08160856118f3be02794d4ca7c1471efc5cb07022284dee4a982673c321860289f411d3cee1305a1f156305ea2846092081d8832808d4147f0c796491a6966f8ceb1e2a39546d15c8639804a2a50c7528fcc11503c7fe296cf052389f924b3dc63225071732d903e6f0946f70a145e8540150587cd816df49b5609cb7132161e06cfcf5460f8e7c48fc483,
  0xa4f84c96037a9c7a7103cb498dc0e362c91578357466c60d5d91670564f22b1dfa62c4f18767d0cd8c112e1078c6997bcd3ef6d70385001548c7508b7e03e21201d98e1e0a6e02a3d58e711b39faf6bc42a844bdb9156219ac62515721c14afb271521a61c0ec56204e2c6128c951f2164a868c30d1a10c2b2aa4742027544f520d1bf89a138236c8fc25a9c78a0669c2906941d565e4a0861b9410422d405,
  0x18e0375967d503a2c455c861701922190b44a3f018853609d9d081f4c5e23afde7461e40b4033219803e4e847c50c6e0e943fa22a04398c7562500756fb696025b8930a906ae44d6564c9e62fd998827e117e19c18dd1158720865cbc13a200902900a0f7f982452d0c3236a4895179c076573e18453aa5dbf2df9c588d3ddb22a986444e0087f55e531c325cc0e61223a20f6517b31619367bb62833e14156,
  0x13c381e16ae64d985e3dba27d114dd1c788e2440d7183c30823a77c99af1868979b09f1dca3b206a82e8cbbb63c55cd851a1de5c40bd540d411b6ffc49e82602fa3835e4a5c74ce71a11f63646822670960ac45ac48f2060ddb79d98b52348dcc46f811e61d1203634038a8eea1dd71c89f027e5abd3079efa45247441860eb037918f80104b491fe624449da168131d8dd2689afd83f416a69499891865194,
  0x875261412a4fe625a640969a6ec4f7b7f0098d2c3468f5f9809d15609cf021208b5f71d550319d953889d538bb83628ac83cf03dd5985315c6858acdc118a9a5603a0b32422811c70650711b81e3d29b546c5f450cb587a2247bdc6b44de5d83369c9d521142d673d206785f5a910d6db444b149244668cb07e6453e275583853c84d9547c1c06d3d1df4da206077c0958829c58555599398b417970ea967c,
  0x53d1dae025231049d845183468b8f76302e0046131b2e2f2c17d80343707a00c688290f6c480e04f0351951856a3794e7d26a419c76b0e3224776c225343d0cba82ee02b5badc38459e30c093d564044115302ad6ae62fc0d751ed84b6a1d8103ac469c41bc8cb2c1cef9140d56d498d38157d9c803d5636f0ad56ef7020c7c706856b701090638ac723346960b59fc1a138e87825b5067e0bd61ee37c8409,
  0x23b45dd9577308855276494cb42a4bb466042346c998603bdda838ec22aa79ed6c62c48eda4fd4c5b36fd0b06a5819265462d70af211629a82e6390a0196cc5caf7c103d572197d77664d2c152449e830da4813085a91d281545aa9fac424cec1035490a21a818a7c8e1b764918064a7cfc1737c203142832e2add43579c20bc1c4d06472e58a95b040a546f0ffb6425920456214a36c07778625cf05b1d142]
private def packet8x7CoeffsPages : Array (Array ℕ) := #[packet8x7CoeffsPage0,packet8x7CoeffsPage1,packet8x7CoeffsPage2,packet8x7CoeffsPage3,packet8x7CoeffsPage4,packet8x7CoeffsPage5,packet8x7CoeffsPage6,packet8x7CoeffsPage7,packet8x7CoeffsPage8,packet8x7CoeffsPage9,packet8x7CoeffsPage10,packet8x7CoeffsPage11]
private def packet8x7Coeffs (i : ℕ) : ℕ := ((packet8x7CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet8x7InvPage0 : Array ℕ := #[
  0x6de5ba8ae94d04e220d20afd8ed98f76bd9dda81f0bca8709076708414f53d1a963119b3325001d46de9efd48c810f3f31ace7c061a932600ac5b3612e7534d647d848256b5097f6f59bf8247c8ab7fe52fb5fa845a34f0238305c414175224018ad94f6ef99e356c47e927a0b3f6239119642d63d08f0d6d2b98cec2c512643ac62a7449a0d703c21be72a1d4b45143da48c85f9243933665a9cd8898d971,
  0x74f3a64282263585b4f7010e75cde15749d6567315c4b6261a3f53e5be2226a33c004440b529c90c6f440b2800439982c1a7c289931889a56ed01b8322269051d89050442d7e06300cd60d35cd5548891c98370021c66a116c87b4f128afc01f1115b0b8db0e6536da2106770b813521a9107a01ce8e19a886231c0e8dd9e4b5f700ec3d191248afa00d5435bdc4aa052369842120325ab43af53771da93d2,
  0x6ac17354be08b80c53abdf778c8508913d193345e8ca8371573f46d812741bcca755c51644b519648bce1961e3d9f183b8ef564cda3e5fed4bd448d5068cb02974c4199763d595171bcd3e714d63c2a19e3909f5cbd7394d92706154962c966d44921005ee205a81d8526850937e69ec5230154e3d4edc6d45941c343b24b466ffa01750b634313dd75f0b38e620fa4ac163b04f8528a1cb7eac0e889f1ff3,
  0x1f45497c9293105aa066e51ac1c958626571fab51fd8296c88f838740747079879d2a105422d3220c2d18e108c5c15724bdc9374422988609ae844dcca219d01bf5abcb786579a6b3a8057a730cd87413034965ac26a081874d88f026b8bf477517d11180c9ca794a905a21609a3e39f514f3c4caa38c142107d6a04b4721c39379d8e077b461e0d8c5fb67b53be4e955062f44dec890565e4b15f3f0f9190b,
  0x1654607239068049097bf192e375de333f622070fa1f0c4f90e6157884e31ec19a27efcf2a08b8759475dfa00a85da856758e56f7cd6a3664a586ee002f643c1bf4545526179d8433af9d2f4a8222d855e32389e456d812a2262f6d9300be51705ad5f3d1bd9bc60b71b3f83d9303171168e0db18c93370e1f39ccfba74994043dbd2b704c60e451a85cd398ce6a78316494e1cdb02fc1c6873e014709ec30a,
  0x1d472009165650df7b00b8e993ab0f1773150b77f302353d7e2fc0740dae6dbde2d78a463612e0a831a589ad58512e422cc0b50b09e8287fc4414a2d22372420da39d8cf367c1c5538948d36126221263536a0a4865d237c2158a4080514782a215b85e131655fe30ed6ac8ad88125dce1a27f589d7040dfa2337db116700d3618a154348586e91ce487474a073137654e2552068e2361da505b551b7029dc5,
  0x18773eb4a4f6becf0336fc60c37d9386860a1d30215eeb75e1aef609520c89f562d7fac6857f75dbe126997d8600d5f5265d42598411d0cac5847ba04ff1bf1754208d2690d3449a6860abd5be94491b380811f48a6161c8fa62c554098aad20a4a3df2a16498da7da9e55674c32d48e52f18cf8a918e514b447892216718b8a2ac823d6bbd1dd27a8c1e8350a0d346c3ce44e019d15ec3b90c885a16a349eb,
  0x3f54060c2907a062a5a70206580932502f45b35e41bdd5930eeb47bc5fa07745e16fd1aa500880454a4866238c14f60051bc438d4fb72c249a01fac97735bc55c5a963422be12566bddc774dd081d7a9c10f60c91dd0e5587b3bbcd6f48a54730e5520e3a954415849a8d6a08dd35d4c19549da06d10b9d1301d1d9026813066d0219667116543320a326edc5b569fd16628ac1261f7088d37296c2657cc91]
private def packet8x7InvPage1 : Array ℕ := #[
  0x105a2588a8c12a5fd534858c27c68bbe093969c4b2d97641656681ade043521867e06c1e61506d9e67eb58c266c634d0e0d34761b1c7e26dd365454db03187c06a89aa2b42f80eb350fc51d70ddfbf0404ec8785c55d1830594217c0ed10f83881858b490575b048e48a4423f446a21a916458491d31669be117450cf3b3cce312c8c935f3195837cc994172c0724ecd46a75c949414a566850f571c38d167c,
  0xe80419e0a18b923371fd28d84d0867859560e3b2d74550191433a201fe5d090573ccc3e3695e13623e04595e9145372057902684c075004d7a707d2356278fc16f5db6155b8c821608d1a276170f41258607b314651c8d85c401185c8de52121f64acd0ca438b29e84e841603033c2ce8f8b4534701d99f383360d94ba57f4747118b8cd81e2188ce3a11d445910b0a7920c8c8d11688b937612c51ee15b5,
  0x9aa55b5cf7723072f2300c05220c6e21dac1a127621b485555ba30cdf6318e1d3674a033b416101a6ed0d82563da373468d63456c4ed0add4372efd3723a0d51d24d5ed134bc2eb33ad9341ac407e38287fc105884d5af1736368602c404d30e2cc4e2a7dc863d6a356a14f31bde1130a381ae107a40f0c0542b8ce72f9615901ad5f38170db20e011d98e60ef91344ee7282dcb3745d890297808457782ed,
  0xad533c8dae896a060599a2fc833dc890d95bac1fed18904f435954316a32e703394e4981c7f541bf43050db560208e1cd83032edd67502363524a88d6200294305549dee843d93d5c054aa29ec3c120690fe726885c61594af85dd37961d9aa964aa3bd6cddb9b767cdd012c0b8d46f1c275a486056db5d0f661dfc954ec56a48a8e1d7191d6826a8fd48a45754232006857780424289b8765a9a18561109e,
  0x9a97c2d2105114d783ea98fd80cdbe9041874851f99884380789195c0325b3123625d60f8402d52f421090e5f4d64b22e5ea757822d73a68f174d2e3bf3c356c80eb09f15659e98191c0a62aedc5e6648c9f1e5046b6f5069a1fdc96676d426c0bb10fb19287c03a20eec11e9cf48a314f925f22544081daf1d89a67690e0f645be02579e41905d710f53e692b24a0d22174a213d0f0403d5c78c707210562,
  0xf463e9d9b25dc134765dd1cc455c83d5a999ca6ff10c449482b45b9e27643a86458bf89de564c517753220275141e374c5cf1319c5e24640c572a1ccb6184d8cf2a91ca3863cd501fea3bb803d60a6b3c0df7334cf247e223f196200983c222813849774c107a65b64e2542e50914d0dc6d8e1964f8cccbfa2eb453e73b9da118f9c44009d9fb67f02f2695d78d21b49d069c844416604ca4e7024a38b034e,
  0x1e6915108a64390d2a09587138c801b9251480e451c4f384e51330434e1e74b0cb65da54f34c4dfab67c5f2f05ee1c94a05bff1a24b5e7dac0775ad895923ee2083e998b97b6005308a4617511c1f15015f604820440150dce88af8e72406c210662901932a49bf841e3b462493317dd478b29e5e57250e01936ae119533e12d100c5950ea83386b8137f4f383771075ee23b682a558d17cb21dc79f8e5c348,
  0x20a201f84d8317959e14191ad37348eb06393386158925767464f51e223651edf1111f8ec25659ec02ed9ca443f865b8b25b9d54ee09f65fdb81392412a1311f000ab61e10638ffd840126f5594d7d5cf0bf74744392657d241407228679b9b3b2b383604c3c3216b904ca7269c57192e1ef159999755ed700462455807c434b7f00f2c31f21280f70de31dc471872402be8a092b55becb568069535270a09d]
private def packet8x7InvPage2 : Array ℕ := #[
  0x1df87a7d5445df566346ccb1b21ec90a03e96e86b9818e70413cf829073b0174fe16eb60934b44b7d3a6e27b4c919f3741859b74e61702b6d39e2a4c04a39edc366cb15f86704a75753c8d213b163718e136f44e83452baa1d28078fa4309da22594c506724938868f040f49647807c21052427de3221847683b813a373b9bbc5b6206b21ad5e36f59b6904d12073ab1ae345adafb740a07b343cc037b6c3da,
  0x89b7f2595269b5e7d15ee0fe56f488e21785fd7a2d67b0aba32609cc670111171033058c20e88a7466ddc39321d9f25565f7e64edee372659b109849088ce8a6a1f2a2b6009c14e74ac08a8b58b3d4ad0c0861ac0d70c848592329a6d7f017df5f8960a68dd1631358c5876396812d8d9153518bde44adca84634d9386b48d70eea0e12f7516529c9e9b48157162065da502ddb93236d9783fac9758ec8e92,
  0xdc2046070d13517745c4dd3352504908c5c14066c83063ae1a2a397d3a87e88825673848422240f20761005490c2ce1d90f306e106006ecdeb985e1dec5fa217a0851e306a850436e4c7d220a21f530fd7a57c519604c2e2d71e4080d43044aa0e0998207655fa1dc999a51b86ab6d614b568498387519ae634fd103475d87226a0c4463a96ad6a30d3d634098f8ea60634c6e2a87e008ab63112a64f2c090,
  0x16e55259e7b41823955814fdc1fb02c78e76117407049259ac9f06a999cc4c2c75c5f841a1552c749103c6be376c5b51ce8f4e0f3db80889c4fd086cb213a05aed42de3a68b0a22133d0b671df5f313479b90221009978c20f20381a855d6236836117bd76cc04c2756354622d0392ea41297ff85c3288801f44509de1cac31a401064989a535d6b45a4f62e40068dc0bd77c00f48428222088d58042f59168,
  0x47c695db0455540048e1d0c9506d7c01d513b8757c5cb3d9a1cb5c18c7d4e2929825f0cc28cb88e51820fc307146524575e4f71a4c2d641817f6580e56753621a0d71440663cfe3754dd9b27023b22cd945672460fc8a118691570b611fec74d2e9e0266d6023389a60154c1618480d9f217d9104c89a4f7e5c496f673c61e54a0c0ea40a8201629217f480d41146b590c25b98d072418a48150f9d8c804e0,
  0x171170e1c3309512be72810510bf02985ddce9c0acc05e6e6e1e51b0e0a4018d18c4f68cc82b7925f3788c467de8afc8bd1da283a879a7f0ced22245eb14b31f853e8602f70e8d445fb839a683416720b9ede62c0c1d28511d858a411e36d22426b30c563d1d6aa8c2daf68a5113360357338d7dc4a217dca74c5600c76f954b6f800b6888dc9252f83c732951260e641cb60386b858686f28bc5ab86d74a1c,
  0x1a833e2d268671636853300432b5152b14e193e1dcdc73791dfc650a508511162c370d085c25e158a5a941423e5ca2e58cc2f9655debc56211b436c4e1c0d6d1583860ca3292c5918e8c2a359f9b2e0a3e11880dd5b07f747063a6dc8e7e9c0b4147d8b10148ee203ea2df696cb9f2a81abe519c4512b9889b4b0d8227f7de185761ab60455bd483949d2446ccca77f41941cd957a075451e02be0d106dd476,
  0x20eb1f0d93b4761b5355487147c6808d82554d7430d53a8431a2b75841f278b88ae73a517b6f9e30486c5e0637ba15a32b17bf0925068197cff08a4092506c820640b938e6ef1482162947a079c07e8c89f598bc50d56ee451b2325123084d3c56d04b6a2e00e578e91fdd0318bd5258ce02050c7ca73395f268510e337acb173aa573f25a96e777743a621b4b667a4141b64aa09f3f4894c1cb11e16b5d632]
private def packet8x7InvPage3 : Array ℕ := #[
  0x16882244c0e7825b4824ddf0662bd08145241551d4db4f1568c796e6dfa026ed4c511cc6600df01f41e2c3f269599de09405260cc959a15820382b1cc654019d826e957fb64b82c2701076943fd3d28ed94096635c300c159fd2664b243eb4cba4ba91cc25095cc79044972699d104db0e663f01c6b456c24557707e08d388fe6b340a63139ec35450e125fb48c87e889f71a55b740e71819534d1c617b1243,
  0x11e01779cfc82d1878188993f79d623a270ceca1999b508cd08ff8d9c5324484565323cd591c194c8877926744e1f4737b1a5a5c215d78e6df650ccc9a86e002d571b8c1074ed9136c50ae5782937b7bac3b352bd8ae33596216289e3b2df97e74db1e900f2a3226a086343fd51eb3f046494a4015381cdefa71a1d2078b405f78294a714d18776ddcf8a0a14c657aa4c362abe2e36cbd5430ea1d02821846b,
  0x229f7e9c31e8068f53160c5cc813da634e58491601e35c3f98db7262467d68c9b952504c0117990d14848deb72f4bea6c8d71e3f642f25fa47d07da868b4c8989305343732f7d0f3746c02d6371d740798ee321154a870b0ffb3de03d02b91cbf0f65af325312c231c0cfa415150a121070e54d1a1b2ae1c88521d6f96ef8800595e00e4cd09e604de1d337386695258d71123d7482d948e75d212101d4c1de,
  0xc4f7cb485f38a142045fdf1b54311994231bf00028748195ddb05f881e1801cf071321b3f426407441d0074463d54202de2ee3edd5d8604d82d4df48826d49b8b18f41770bd92655d51a6929256127b599c28e249af00a635b754d37a4e7205d5f8c6481f01a4a424ddd04dbd58f8338d4f66e0b72055055954189805ed933264c9b2a6a117f727aa043428c50f4ec8ed363ee16f17654b02309371203d99b,
  0xfa95c30a64064c2f43000e87197d8dc35514d83eccac179347db3ba903b72d4b0a7d8223e67222e11c155de31a8a4161d23135ca9c321f9ce4e57203f21e7cf3c6b1c2824aa40650935af6130013e51447594625e7e07743fc889211f22144a63611e502c91e7c536e3728611a9310c10fa7cb20958d7cb9d6fc5a7a49fcee42cad48e7c4c08c8d7c1c70228fe96134de454dc138396c3c43f010e87ac0369,
  0x18164f7d76731340f76e9cb3b32923057fa8bfe17547cf532d2772a9d8b0308db9a4e21332301553735a9ddb4eb401c0cc01cb3a0815819fc2b076f509906744cd4a19c49136560f04b60ee1d80fe17768b41660cfde2c3ce422814fe13e162960dbc33681000275a718b28ade0af5a806bd2d75f592f90bbf220c0698c415e1046d39241158c54a41978126cb5403d067d5e2e24e3b5c04e1b4cf46374d385,
  0xc4e7f5522786e842d6bce3754618d04115c4b55ff119418609383420af77d14fde0adc6eb7b1850373498a6339958e57191a200d8f858ba151c62fc2293a2ded7799908b14e8e9d0a9ddd75b94fb415088bc1da0a101e961627bbc7bc5b2865530655c145e8b558718fd331be22966155255a2db1168956622e9c14d5f89ab6384ca212c88c2d2df0d9422cc69a42dd4a686a055062e99730e6556624e8c90,
  0xff543619ad72754290af90c18bc48c90731cc370363b2754568881ee10744e977b3b6c0e282d186055f997d7a8082c17b1c277131fc360e1b221259a813d422ff6cac68d8e7e1de527a18f6e1555b5c484a45914f488a18e4f40c43277d42335178cf0a874d26f6985d001f4cc5774e17a206646b00704f3b4d9a16253d0e5988d46625b9cea3155a33a6d704f3448152745d425328eccfc62b9a5f15e4b58]
private def packet8x7InvPage4 : Array ℕ := #[
  0x167c0a5129005d975888cc15f681c71e104420f2ca9eba77587ae43cc39f686d509715430d124e296210138a3f35e9b150d6890d092727cccfe529347977479ab323b8e325cac69048f946c7de15ef23c62ba589e38811213c219f17ca34699c842480854070f838e1c96e4b21f4e23613a97861d7844fe2655fd96b78534b821091c6c8f0cfca8cc0a756f691e9787a0e701a51df6294f1f8b24dde7550d21,
  0x1d816f01200182c6b815a8aba0119042030d8904876042891c64822e8a0752c04a827e5e3b44c9d64510c14c4ef16ea5ee5f251eac98f2d0a23905ccbcf218c9735fe887a2518bb210f58778a3d58c121438f253c6cd469912839b9015152dee54b84ba14ffa0f64a15c616ed9c8a10ac56e4d89edc503c330533423f0c4461e0f35da967110627fa57f8844430573f4822186158d70bc1a5058ddd98380638,
  0xe7850fde056ec42b2315044059345e9380443146a1ba414318c32024fd546aa2f14c01e1760793493ca16ab140d55973c0dba4aee0e82c452840bd994e76560b988a0cbd78a54aa7a7c8a12fb88242a78b3a4f78acb8cfdd822f3cecd7f09b130ca16ac52218df8a44a3c4e60b33227599e356d95b156414910c09af8368a674f2602d02b46242d81f4a3cd637369c9e1b309147c696111f017cec64bc57c0,
  0x15ff8c7a2885711c458b8928b32a98a40e79cbc84c150744850a52a88dcc4999a8638662ea33d114281588dc7490cc753ace353841b1b8c4deaf84a5efa4d19d5f7f4dca20a0ccba7b4daa13319e2b7c58521039500b11a56426475a060bb9eb31bc05fc51f5fc6583922857c45ee1d7de92630558662d84c90ddd881608d5342c18df43a3d18a208cc015134e0a7ff58d77b549c40b1c49f68f1660867c120,
  0x70336394a81629d1639ace63038daf006a4a2b69e4c5d56688651a3a0fd6765e4d218d02d7bec1571f2c3b2764d04b55cd9f82398bb5707e00023b421d678187402b1c3408e993e19150990c4dece0fa5917275522427a0a6785eceb323509845bc4c34204a126579604109d54085f50a6955904e4823ccca16590f550ae13020d4d81580d414351dd84768d3de4474e85313dc331a79277597635d88288d9,
  0x1ba074c604f3f8011406a23887d240f806b42a86b00d416fc591b33916495c5029f5c25a8112d5f5a6cf1da37cf8470699d2d637160b44f4957986252b91248a5c24f851b7d80d7d78805e885f5d6100f964069f113b73a0d5700b049c5058b6d8c500d924983563fc93ec7bc53217b401c137794ad12dcf3724122bb63c842b319cd828b6c17f6f09fc16ace0187fee2221d7e31c7d1dcfa40cc89b2de0517,
  0x1b1459dc8667e6577944362b67940a0d75ddd508eb4d0e235892256e0c290be56b84e01fac58288f74b74ae60ffe0660ac450530109464b25b785bf017c60a507487aa0574c7a14e415e2312a3c58e6a98c8601712da2cbdecf388952082a93fc79613bf0a108304f54d9e17c44bb8e8c3ba2e80af28188305089d61a5dea2c826f60c67858ced8959b53861e0e430011621ec42207510192721dfd13531f8e,
  0x104d4e8de4738b6052354844a2b9a0990b384b62a05d6886b80d931d16c60ccd4440e3433c4aad16d3b25209166c6f807642a119546f219655693d34f6e19615883e9580530813b58794f7f77487f90f8568606a859525716397a3df4187651995a0c3a77dd87c501244d8350458a576ce8d1554d4815a62d075251961f05e5f2aa1e777ce9d50841c17c65c5f2936ad2e776b09460cdcfea445cd2d4b30623]
private def packet8x7InvPage5 : Array ℕ := #[
  0x157d48cc70e808a1574b5633621699b8718025181d553d56edf5a05e226f1a242c68785d716094b891eae38336ad7784afc50558bca0132f46fe86fc0c158b92662c71c111de439531a8e7a4f48c1157d80695b189e338a1f5a893571129c19131a19590714e1a11be412053d87ea7235c4988845d3498ddd563b887f0f51a993921f808b0e37224b04de283888659a62f1769df0d2200bfe6a0950e2025703,
  0x202173d491662e4af11ea033a2bda07527a19091d49994112dd448cdca6d55e9cb46950326712a106139602d42587bb2849d378a020381decd52355ddec591c29a06a426d7fc0d182d6c1fc8a6573921195255e8ca916bf89e37af5da708da09458a93290ce5ad943d09813d3c6ac425cb2e3f4447d8e056e20468410030558b260d187162467f144c0a848361cd75bd9e5279102737c1a835ad5b6a6024956,
  0x61b6e5832b2a28f823d40950004482228213ac6249ea13baddac4b8c41a676d46e5e64d632fd471280d44bb5d720723fba10c17c02eb26c43aa36ec91683ecf1482f628275244a84c2449109845f110c00e539698fb6e8e11f26953721db8c4d5e2a20688e54d357c54455a6def456ede776e4484c8138bcd2318a0b31915236769eb16de58c03a31cb51264d57712507c79bc54647898071621adb294903c,
  0x239179b835261dc6de2c5500165dd5465ec585f018c54d24aa18a7b74bda2e1a07002b890a7a121fb78cd7a91cc08438ecc89d1894b9936fcd3a09449fa44ad3f72089e203e5e1a00e31a57072e35e39047044c95e738c6cdf124d853e19eda8c1f8dd3765dd228063a1466a5df0d0cd607d5fb49d448c224a5cf43992ae50504b68a6f3834d9e49fe00c36b5844775c08b01e542771bdb6a45fd6593411389,
  0x2cb53f904429961c38014bb80a88bd95e91dc458dcdae592165a0e0866c83ad43973f55395dd1b2e72f945e0c79ffd5b2d7bc659009819304406ec964448e9806235de295c9c1198cc03ea64c4a59671c233154e0562941a93892d4d28c94c293500cd9355db30327d9815c75547885637a7fd018252597406870ac17a4001982819eb5f5126e3e290f548843554c752ee11504f45e5c48f390c96c578c882,
  0x3265fa9ff378c8a006cd14621506393088dd6087a8356375066f60dda98467e3142ea608609b8e6211e4e1e4f7210a3a4532a3e0d5d38d860c7686877e68ededd8de12548e8481a5ad1e2571812112c7238044283c773989d452e54e542113940fe5182267cb7225e56820a3408959dd3f5488049a56f03f51e7c3233d44b2502195b437d0e9e162c6a3169a0442ea506f55fc07f051de8379ee06e2a21f56,
  0x11341624f9d5ea61c41ab5b180c6818a13be0681dbca990914adf03540de4580b18010616c2e8a0e9317ca7166acdb31eddc5e05ce23d66d0b0f0504a584e2a0258e10f693dad766174418d8bd108986b0a9b30944ba8cd44856c1100e48a50792695ddb174025354cd545765d0ef441df120684ad950aa1528e9d4c12b44fb1609d50233b87593a195202ffdb327fc076858612a08a252b518a8b3d723d553,
  0x10296df207308148c07b817fb5515f8d5d25de71f4ca090cadce92e4c540821c00c4014afd521636773e8309463d2bf421ce4d3cb63a54880bbc36251618d0dc26155122b790d21c5b9d78129b9dad38cc08989604c005141a550705a31e989e659be08e4a20cd878c137601a96e65ab1fe8743567b10e9e983d2ccbe1f15fc376a43e34110b2677c455b70e211f37a1f93059559b6e01def369d2c786f5047]
private def packet8x7InvPage6 : Array ℕ := #[
  0x1e3b7a996ec5f34ee950a093a16848c16599e6079245d56c84c4d8a690565375ad34f8c04b50246847c38087018425c0c9620a6b2e26c8b6231c3dd48730af13e473b561d29862b625d5ab117298fe7a2d0002484e412b20307556d0c547fd4441364c9980d4d100abcb6e1f68c632604939246caa400808af5b9c6598afd08c8aba0f84d4d2d63f9d0752500b91308dc878e61d6c0478b936f962d43fd8a31,
  0x9a077f5b8c1a64a05250c8d93dedbec1630a3c204014d0b0da1d5c414b60d252072d684a50f88a7543ccd167f2d9f20aad8d660d8d808561a2356eda4d050e2c328252ce302e3c05e7d6f30135b054c1db6e1eb4ec23689f456c2175e7c557bd888c2006d002c630f16513f8c929194d5bf35e4497459cb4a42fc40b3ead0de5a855930b2dc114660bc15560ae55f0d7264c1591a10162cb47313de461020e,
  0x1c56710cdfa27a21a5281c0ad6961d4a5eae2d443556428621ec461759074275b125d948af25497ca3c1961a791088854614128e29157687225e1881b974db6361273554483948b2853598f1a4d1006d1049884358d74bd517e8d508911834c142a8603c29591d23e4471a73d9a9d87595dc68b41287c2db4773b84530178f1f441e2c35e01aa9144d03f4c2823659948ba7c81d97409dd482e223853d44e6c,
  0x167320141965b6068d6a2cfed389507e6578dab400980e54ac82e76c56c5400931752f9a752c922898b951f3470e09d4f706f872a48fb4c40a5f11f4ab97fba18343596e767c58475438cd4001c7588c604de4f05ac110941852bfd2b803381aa44a45ff131a00f7c9454f2219ff58cb9fb50b40d9288bc92965e423685f967516cd86601b972c2cf53ad310ca96773d3003d24a791539e9a20c0ec57251c9e,
  0x1ad551de298567d60d328c59d16f03cd8988db258d0d800311326848567825b18b088160e21865bc1446c48c04747a985ae0101c3d56b555d9711c0035c17ac82d56193143a4961e56d9aa002c8f208699a7801163ac6cadc430f3c5716929fbf30dd4de262d4770d6025f091488f5b784232fe89c17b7814a1dd96460c75507791d99d737073737d901e7808bd1501dae44144da2600cbb758fc8ea023190f,
  0x33649ba2fd844cf397930f6f3cd9f6111c0bf70af0ad025f116a79d06028d1ce688ad8d1b88f1060879d4da2bed3c7848608873d89d276905951fe935372f406d134d8724c7014939cd7d41f082416a8cfe851c5aa66cd861e6c34d675a41eea530e24b2e2d2b462fcc35388612918f83ea8aad87e293207835c45231b712dd87d42742460f462d2568541d1e7430b497c863463481903b760a85c6056cddc,
  0x2379659d77e2d1c9f6135196a4968f041c4895675e96b588555bc4b58b5d77ad12e621c86e68c540081cdad06f982a50f2cfb95a7d3bf21dc415359cb0158d190c05dce24216128a5f7809a07d61815a1de56873c0523270c692bad16e7274d74112906a6011b4574c576579944af2ac4b9765f07ac80a9e486ff215e07ad7d87185ffd3c222938d0576d56017f901350ea2495dc45635da42d6171c739db9d,
  0x173270fc0fa07c218f8079de7805c7ea7ccd41e184221c63e40801da1e833d942d3655c73f476d82c5608bb43a4d9482d4501c6390e7101d51f865a4730341088e2365e6a5d28ed1636442b71887857685a4c153018562507c91764c628c6c006043c9328a1c8e9674a2f083a162e56cd6d789d8ed18bfc03d38c993d41909540ba0e008e70c9f6e910aa7f99f4420cdb136c28e8e23880961a288cb4d747ab]
private def packet8x7InvPage7 : Array ℕ := #[
  0x8084bf56a43bc9a8a7ccc769538dc9b4eecb1831207544f90ffc30549865c1c35f1e65099567599033b19695139de442d92fa1f287fb05e5c33613d574398522475218332fa0f2f0a9cd666c00bd1047c1fa030919a5494d33621a24d4930d7e124a360759c30c6699a7015ec11f5591c8e638084b68a032940482ea660430a2fa558b5e219be44f127e109021a60d932138dca523d10a2c3535af24ad09f7,
  0x88f2928fa5660412085ac4a22488c740708c0609c89c7787cbb842cdf803e218282ba07922a78b4c2df056a7f412500f7ce9c1e2c5225be9e3f0fc085c49e5e232fc5e646a1486444fdbdc389d8cc3b84d2e46946fc1c3d975102954013b1d41098948e76dcdf777b19684f6490806ec88a2fd8cde54ac97e4e346f35505ad31d3502b5399ddd497810d4ec1b7e18dc2a480fd7ab36ac1ea2a718d1230571b,
  0x1f0473bcbfe7e1818112a5b835b199e544d9d4376a1ce7760033943c14157cae1fa6d5e1fe31c529f3c196de46f8aff89496916085f753ee81e65980b263b184a8461953a06e8c220009c156c342aa0f299e71950b2f6b0d64c08894b71bb88530a056a6029d92b05e8c290a52093087d3472ecdf596625d2d297cba984a81b08d601611ae5e3d6a55a7075793ba6ce0f475229a317c4c3e06ea4db40e2d919,
  0xadf1d39a4d4cc102c4674a117d45063115e22a5ae9d2371e8d9937093d160a07720d246a26ada16c5e154f5799040a5f78607749cbc865c0b143d08bc41a8939e3c39b1403fc8e046c9f7c44f8ffd52d5a546cd58ca7cb43b24a258f96f7c8e01005c1f069d350650422e459cdca7051fc74c9cc8d72ed3ea756434c6b4054e0e5c8772e744cb6070e39451902d09e93d877da2c24920bdc0ebca735ce98a6,
  0x1ae784ea1175ebda3b3d2ceb402303b37ee067103dc795695c8686cfe18e190d6746a05a7b3acd7587e958cb5a444407404bd95b1d15b79990e37a0e3261f5d5c430cdf783d207018175da24ca078d080885523715d77e58c854e1d1a74d60e390cb9e047d392ce200c33a7754e4e7a4c5e24bf219b85b819859910d730d8784418e15d2c1d5130394f9b54f8d1e044809485a95352d851531af930a19310be,
  0x1da1815d60614f9c2a4a0125e34d4333648117b644d2814b39e1e5af50124aa5fc54fc8f2142d0150487962e2ef481c4d813c1597404c53418524cb18e483c4bb340fc6ea264ca03497c4c61a9cc5067fdb9113548135e512335a2cf4e512e36d6ec8713758234d1761f747ffd4ed034d576562128e40d899980b523d283033e70a8b164f0900b8d988a50b757587e31f6c5dc06978c0129c13fcff38288cbf,
  0x112905247532241be81d451c01f48f951b0507657213b82ac828b4f443c93789e994b7e10962422484bbca9c51a5ddb2d0dfe51b74d482e8cef08c64d423ee624b0da5a450f71f290ff4d008a253ea29f43747045a3b7c9cbe61e29acd37ddf8155116851a1d31b523080a05c52d14a241866d399913f41d8413321b9846539f06ec0df21bd88d48c622750f5e376d79e1120b82820421c155c600a545b5a3b,
  0x158e3a24dac18344005d396fb8e4c07b3cacb4d43615ed3f9025f18d06a957e143d6db4f1a0569fa21058f565c3101719b495d4d9da61279d305149a28214ed2396318f473376276537d9e653ce327430815705e60d616ccb0a83385ca1ad06047fb96618e0d3d55fc1b857e907670ae19e02ec925752b13682dbc0fc3488b9109116b25641cb95fc5a6b2fd5733712c9da2b8c0b154e922242b903b8775ed6]
private def packet8x7InvPage8 : Array ℕ := #[
  0x454615c6795efe339141213d1e4945f2c5075c67416c80eeda155d08e4f13f8dab86c5cdc245984568e8db854952584e785b13eec4fe71308374e0410335dcb8764408c98c755e504ac1375f10b42781a0ce08ccd28226c8414609b2874390316f3606582c9c1a324dd9f41d4b385ffd1ee5e780484d5877743358360d18a3e2a78e6743d637b63b0f643f8477216200174d9a02c0b8195a6898e5673c5059,
  0x1fe7e549ff17e4ecb23192ef7ba61ca062c1021a2cefa4cfdf9e8ac9ea90bdda19259916e52d1d43114158f348d27d1b1d35f0d8032685ec0d328700bf145d37a5fddc5b53843197e80e937141fc258c852d4ff9a9846653cb2c0d0c560fde467fec04b22386f44f8c62910447ca4dd97f545715cb4a688477a300a8670c4a95a4039e243cc92083806229a1c6c25b017254c10cb0855f317b1443d1514ec8,
  0x3c10f642fc52a87055cfc98543e4b447781f232bdd3511c4550a703422e037c9205d7de857600e3408c4ee81f8cdbf6cd1f7905442123a7498a587e1953cf5e7231c98af19c89662ee8e4666a454562c02f339e5f402804b8b71d84ee25f609709c87366168adb220c9f447c0ccb5f182350f1a39a77959c32711b5f75ecfdc54082826134bd309113680e84c625c29777122c3898ce88ea4cd9e522835e80,
  0x70318e949d3f6e1e407285a28130f6f6bd52bb4b000cc87b541148883d94a5840530523b32488b5a52d59ab5740d770345e8763d917d7e6627e1b9996110f4b82651052f23c219137cd8cd85b45b788c9f5b845c1e188188dd3a69f6583758593fd99195f80e4b1218f872fa847d79292a085d5d750ed143634914d00c6901e366d2115a54b6e66b4c7a05587ec039dede2ca9b97355440e36bce3543182a7,
  0xcc60e355541298da71f393fe7b50ec153a880766917d117f441605ee20a3c41c8e4a9c84e2fc5f143dd8fe82a2c97185bc6d61904ab852e86298ef01e8314d3b7418deea6a30eda2a88e434ae89814d993eb81e63bb74bc6dc16d1756185d168686622e1b5d9782fd463f8c41bb54cfa371048d5a16e6c9ce005e1164c9873965c438c8d4ce13156075145e821a5fb962581a16bc12060ca52e5c590219561,
  0x147132c96117720162702cc3d88ad8fa3fad48d5f7c157452c31f79c89d269a8da873363a25234baa0f496124d41e452efc2aa6751e366b116fa55b555f130c12259997774a38ae312b874588a0fd661516606859d5520d14dd2649df9180048158206740824f2820492c61c2d29b7ca548648dc3cc25b608a74c49492cf05d90bfc4796d5902715e86a514d519c69b13c02721f6a1b483e24e982f868a1921,
  0x1c6219804b35cd116c08706f87ab500f38c5d601bec5cf6514c0966f0cf10a5866721651bd82bdade2651d5a3af859d7cce39e6fc424646cd3de0ba591577a4b9e7ae9750264928b6a9d1d03d25d8e346deee88d432457e96ea3b4632a0cddf633ebcbec04104db398a38b282a0e21cddcb144dd26436fd1784ac42925f14ae72720aa880988e932c5a4887ec0050e3c4dc72f226e1e94b06661dd9921a22ff,
  0xcbb81419c05a64c584de982b3be216b347a1106a3c76a07c1e76631893a22ddb956f115a2395155d3e2d5c97e1c77d8ac88f881dc45236da26b859da7189b12aa73cdeb541683d42da52c92291b9e14c9c6b187145261212e8163cf1f06056207c9cfd0370058735e061742ac0932b4058c3709fde8a29ade51cc212041993817fc8613cb1a702ea1cfd537600f848da9c26ec1af22d40357fb838844bc0f3]
private def packet8x7InvPage9 : Array ℕ := #[
  0x9e135bc5261fa4f9d2d7215f03ba1585189bfc34460ab650c4235f3c93f7eac2c82109971874196758fdfb583e11821eb16c68d780d052d0bce1ed81247f707da33297e717f1b2b350cfd386d532a3b99e1346a09b304f4d132290c8a46e97f6157c0041514cfa03ecef479bd167731170c8e708af73319de5250b764b30f2e8b4d5e80b39d096b5564510d497c21d55cb5ee1641011d2886bee16f447919c,
  0x112847c11d057e5feb8571c8d3120dd73169d6372a43363bb9db72b0970120103f50ecc57d4384dce6de018508b9cc33795c796ebd7468600dfc3a987284f4806580257ac8c8da97093d0f489951fb7f223b8305220480d0009824d21939114172ea1927375d094401589e841c5a08c502af42ed5a807062e876899cd6539ec3502c30832b059a54605e122c83dd4e0e2666aca2084d7084415d0ba04041203,
  0x13924ef975e563c6be0a38d173b383ba6b210d45de889b55c8c3a438d36b54182098130450158474474e919d05c5754665d22a3eec11f3e9c0564b78080235d79646f54f5286cab713ed91d826626f76f0e4470fe2be75f5961323445b4bd599776a4668589568c49bdbd01590bbb24dc6f44dbde12698a3b93a7085e09e038245b072339a837f3951bba26c5df53b0df7f0b80e5f7a0c85f40cd8360819571,
  0xb747c21c5f516d5b91f450c34dd9a8c08ba2a7676ca4d413186144ec5f2117d236314c2c90e1d4844a2595f6bec0a103e1f2f3ea06f25ee87b88364a8d1ec20a784b467d654172404e9e83178206e63ecbaa48f1098504887389a0d9c4f1544a1dda11e759c031571d09c51b10753e7d4926d59526653532d6294a9b425c24c21cde752a05ff137000ff6630ba05af851c59d939e70c4d44337927e24f4e17,
  0x1433766cf573824a9c3ae5ce741b80b44b800987755f6b492489f0bf200b3f2908d0b24ce926d89ee063956322f4a9c04a5c166e3d0c50455a757dd4f8d8acc93752e09c5768cb9a73840553a41daa2d41c8a766dc640dc894d7fc463426960e613f867454791ea334618009716e54cc0b2878d99ea1319f5a1e90e4e395a108456936b02c06f004982186e79cea5ebd56b53386ae8b7df996fd1c8e2af1b0f,
  0x2e45484b9c406cb166eb8f5d31e02140fa8593544c8fa2f688ca6451e480ea8e4c31f507883fc9041f0d2a959749496f9d65f89f450d583168858de088385e3a33b60e4913a490b6a602c076a997a14b178227a1cb66b202cd7b9c8bb5d3456488ac2be88c04794174185536dfea2035aca06484de77adb033040f788eece7b7521e9e453939d60e1d6313bdfe234a0f6f53557b10ea9d704681f7e43f97ea,
  0x1e545269c972a41bf84f4a37921e55450871a440134f21833e2663daa3310611ee926c12fa2cd232c1a420483e75be263ad7a638a93d205e0f981aa4f6e415917531cc8972f11b667899ef651249cb68d9cb50e4887a383203c7bb1c2c6d293171ca1f6b5f59d0e72cc5746224b44733992231a8adb6fad24d8959c4320706755bac6068a5c0a14f8159873d0afd5b260d67f1d7057dc0e4e38b55cb33b1fe5,
  0x2716b18c5233a046060803643ae8be16fe97a13d559893d00e1504a410703b4c491ad112a0de0d1745ccb6902595df7f34596087c748006c84680ac8661421eef17c1dda284433531c82210b1ca1340141b182913546d262490898a9211d574804d874f24d5be087b971738b5b25152c9bd7f11d2c0e5c97e1328c257410ee984bca4312151ac6f2127f6e04f6a3bddd9e2b2499771f5aa22c921be7114c86]
private def packet8x7InvPage10 : Array ℕ := #[
  0xf3467884d07df632c8e14c767d0984a79d8c6c727d6da23c9f2210b8afb5998f331b8c1ce31e1877012d948582d45b5df83716ec9f725ba43f9596061e7be8e783984c57254117a50e809523f506a351480a2b288f53a15a0b0718b906e057a31604873016cb2c4c50bf023bc1d91db4b6c8c9e31481982c05cf58db78f053a52d48b93d105e342320414d7060122283963875e7d7864f8e7971aa318b5611,
  0xdbe88b98336a7c7f6649c2d170298c038780e0711c87731d800d40c50ef868044589042d4578d4ee6ff90844439bdb783120558ba302889d30975fc01a87e1cf10a41c266ec63c137ac7f41ce5bc1422446011d17f216316e94ca1a9d395168a45dd384503502e8e406cc76d618b851e23976dd6fd5e4ded231e5d83199cb8961d5deb2245c9d62196895be07f904683dd18cdd2e1331c475ec81132f885ce,
  0x16df3d48fd11ea18841dd52365250c1a20bcaa6292d50575ec6d01804b7c0f21f4080421b435e8bd937558ff58190192ef045925ba1ac0d2a0d0190d94d226cb1a4f910792cedcef5c6d0bb290981b600421450fc10d64693d03f842272dc4577539086553ad73e068df570e255e57e7ca5963049b77edd3e3327912264b4f48889c4f16cd190f130195a33b0091661c33387857c53da1b08537407d293dff4,
  0x50b7be579e89ca3527f483ad20487172115bcb79c56562d59f8503659407cc5405754d29b5fe2200640c8ee29503278d0d7098a70a8a17c83285c7c0d5426e30b89981cf49a0bc46acc1151244a7e05101a15c6a3b74e0163e7068e880b5c62024dc3a056a8c677eb86994c0035a07b218953d6189462c9790960cc014d09cc0ce9ae68eed07b6add5522bc099d2db18177e797f3803db32504107c63a843a,
  0x21ed3e461cf17e14c40620da348287f50e9502101c047771ae19e8c71b1747f148775703fc6c287c852b85c2391ddfd6e7d961312cbc543905921c85b1223556367b3476f36d528d05a597a2e582bc03add217fc12c02fc53ca6e2d1557fc1b5158e4bae5ca0b0a45484e715c4ff784dc2ce0d08b721f6e14d602cb962cc8f0e041a07217a5b0637d8a798ecc0a15d844468594fd07e71e7288752708e9dc73,
  0x6fd3ad8ac58335036193c0955beda3c68309f771d8a6d53ad7046a6df5206a5d7a452d8ae52ae38019e58756364ba753792340624d744eb0d6b23a633263adf2b1801dab6c692d60750f7673542db400863b7b2197b2dea2df39280a56cb4f29470529e50911626a6054a893a0be3aec1d523d59808b418b7479c57431f196641d4db80c7196786515183d0440d1ab223f0ad6353772510d3d5c82d039a335,
  0x4b501e05cb76d5e368efda3e848d0053acc8be88f544302d5ba585544866fd128810fda537e4e2e7017614838e63a46a317238e6616040817f228f4acf851554b14d9a0b8c5a0493e002d541148584d4468f705d81786e460b498d62d702de266edda0538f89276820c2b211c2d90b3d3ac70902804aa4371499821d44bd29415b86ce68592b31468a7984b1f0b1cc554b810607d1bb4dc3204158a25ed1a9,
  0x212505f09cc225061b52c607f422470a42c177f462883849bd43126311966408c8047ec0315f0c77324402b96ac9ffb7dd0d12648d2c782a49010cfc68c653c2cc26f140418c912f4a2432d8cd47c2835e2265220f497c0a1148ebc49676fd39e5bcdc071a216bd01bd81972d96f621d9d1e0d9106c4734ec92670963803838c1791a0b1e605e213cc0626d1c497846d8744c5cf046041eb01e2967e41294f5]
private def packet8x7InvPage11 : Array ℕ := #[
  0x45a3a1cc35431824c8d7ceec5de0d0e5e160785541deb85f57378675dae6821d7b1384a045c8dfa950c5c3b1a51b631cf412285e8d460c94fdb8c20d8e2cb4add2ac54bc0a40a881a64a73420dec77f9dd3940c8afd29859b44738b7d3b6581a8034e9b1e84525017c23c09681fd8e660154bc164a5821be76cb461713044107bfdb4f21a570885e225205416247e7cc80271805a5e59e411111f935759ca5,
  0x211c718d59169b423810d4f3043a030b1c31c235d354286099f737cac8d862ee2cc598600f5ed0b4152293414ed1d2c4558fa8277226c44d83e88d5031f5f60dcf0f00cff0d7ca41632d4575e112150429703170d6143ac178008a86e13bda0376858dd273c546576cc28b47e161c20162b25b71ff945f436a183c8c16e8a21b2265bf72434aa58eb41072bed0854d0d7ce4ad8b111e99673076e216286d917,
  0x126b8752304460c104007220814880b87bc08fb3ff5f573b194353b2e14504a506e4e816f3459020c3d91b3b7b8d5f7801ca50827ddef07386481ad99db045cafb7e98c9d28aa06321ac4d7160576c2762198131e222324e1a0458985b08b01056ba846047bdd906ab22d36dfda336c3dc2c2478ab87eea1e700089540dbe21984d02213b5c19618b118a5f295771a4232908814b23988f49628134e888e255]
private def packet8x7InvPages : Array (Array ℕ) := #[packet8x7InvPage0,packet8x7InvPage1,packet8x7InvPage2,packet8x7InvPage3,packet8x7InvPage4,packet8x7InvPage5,packet8x7InvPage6,packet8x7InvPage7,packet8x7InvPage8,packet8x7InvPage9,packet8x7InvPage10,packet8x7InvPage11]
private def packet8x7Inv (i : ℕ) : ℕ := ((packet8x7InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet8x7 : Packet data 8 7 where
  shareDepth := 3
  quotientDepth := 7
  phases := fun i => packPowers (nodeAt i) 7 (data.inversePower (320*data.colors i))
  weights := fun _ => 0x1000400100040010004001
  rawRows := packet8x7Coeffs
  quotientRows := packet8x7Coeffs
  leftRows := packet8x7Inv
private def packet8x7SAt (index : ℕ) : Prop := packet8x7.sharedWide index=encode data.radix 91 (data.scalarRow 320 index)
private theorem packet8x7SFrom0 : RowRange packet8x7SAt 0 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom24 : RowRange packet8x7SAt 24 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom48 : RowRange packet8x7SAt 48 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom72 : RowRange packet8x7SAt 72 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom96 : RowRange packet8x7SAt 96 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom120 : RowRange packet8x7SAt 120 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom144 : RowRange packet8x7SAt 144 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom168 : RowRange packet8x7SAt 168 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom192 : RowRange packet8x7SAt 192 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom216 : RowRange packet8x7SAt 216 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom240 : RowRange packet8x7SAt 240 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom264 : RowRange packet8x7SAt 264 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom288 : RowRange packet8x7SAt 288 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom312 : RowRange packet8x7SAt 312 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom336 : RowRange packet8x7SAt 336 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom360 : RowRange packet8x7SAt 360 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom384 : RowRange packet8x7SAt 384 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom408 : RowRange packet8x7SAt 408 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom432 : RowRange packet8x7SAt 432 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom456 : RowRange packet8x7SAt 456 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom480 : RowRange packet8x7SAt 480 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom504 : RowRange packet8x7SAt 504 24 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7SFrom528 : RowRange packet8x7SAt 528 4 := by
  unfold RowRange packet8x7SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7S (i : Fin 532) : packet8x7.sharedWide i.val=encode data.radix 91 (data.scalarRow 320 i.val) := by
  simpa only [packet8x7SAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet8x7SFrom0 packet8x7SFrom24) (rowRange_append packet8x7SFrom48 packet8x7SFrom72)) (rowRange_append (rowRange_append packet8x7SFrom96 packet8x7SFrom120) (rowRange_append packet8x7SFrom144 packet8x7SFrom168))) (rowRange_append (rowRange_append (rowRange_append packet8x7SFrom192 packet8x7SFrom216) (rowRange_append packet8x7SFrom240 packet8x7SFrom264)) (rowRange_append (rowRange_append packet8x7SFrom288 packet8x7SFrom312) (rowRange_append packet8x7SFrom336 packet8x7SFrom360)))) (rowRange_append (rowRange_append (rowRange_append packet8x7SFrom384 packet8x7SFrom408) (rowRange_append packet8x7SFrom432 packet8x7SFrom456)) (rowRange_append (rowRange_append packet8x7SFrom480 packet8x7SFrom504) packet8x7SFrom528))) i)
private def packet8x7QAt (index : ℕ) : Prop := packet8x7.quotientWide index=encode data.radix 91 (packet8x7.quotientAt index)
private theorem packet8x7QFrom0 : RowRange packet8x7QAt 0 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom12 : RowRange packet8x7QAt 12 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom24 : RowRange packet8x7QAt 24 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom36 : RowRange packet8x7QAt 36 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom48 : RowRange packet8x7QAt 48 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom60 : RowRange packet8x7QAt 60 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom72 : RowRange packet8x7QAt 72 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7QFrom84 : RowRange packet8x7QAt 84 12 := by
  unfold RowRange packet8x7QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7Q (i : Fin 96) : packet8x7.quotientWide i.val=encode data.radix 91 (packet8x7.quotientAt i.val) := by
  simpa only [packet8x7QAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet8x7QFrom0 packet8x7QFrom12) (rowRange_append packet8x7QFrom24 packet8x7QFrom36)) (rowRange_append (rowRange_append packet8x7QFrom48 packet8x7QFrom60) (rowRange_append packet8x7QFrom72 packet8x7QFrom84))) i)
private def packet8x7RAt (index : ℕ) : Prop := rowOK data.radix 9157 532 91 (Packet.scaledAt data index) packet8x7.sharedWide (data.digit (packet8x7.rawRows index))=true
private theorem packet8x7RFrom0 : RowRange packet8x7RAt 0 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom6 : RowRange packet8x7RAt 6 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom12 : RowRange packet8x7RAt 12 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom18 : RowRange packet8x7RAt 18 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom24 : RowRange packet8x7RAt 24 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom30 : RowRange packet8x7RAt 30 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom36 : RowRange packet8x7RAt 36 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom42 : RowRange packet8x7RAt 42 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom48 : RowRange packet8x7RAt 48 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom54 : RowRange packet8x7RAt 54 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom60 : RowRange packet8x7RAt 60 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom66 : RowRange packet8x7RAt 66 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom72 : RowRange packet8x7RAt 72 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom78 : RowRange packet8x7RAt 78 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom84 : RowRange packet8x7RAt 84 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7RFrom90 : RowRange packet8x7RAt 90 6 := by
  unfold RowRange packet8x7RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7R (i : Fin 96) : rowOK data.radix 9157 532 91 (Packet.scaledAt data i.val) packet8x7.sharedWide (data.digit (packet8x7.rawRows i.val))=true := by
  simpa only [packet8x7RAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet8x7RFrom0 packet8x7RFrom6) (rowRange_append packet8x7RFrom12 packet8x7RFrom18)) (rowRange_append (rowRange_append packet8x7RFrom24 packet8x7RFrom30) (rowRange_append packet8x7RFrom36 packet8x7RFrom42))) (rowRange_append (rowRange_append (rowRange_append packet8x7RFrom48 packet8x7RFrom54) (rowRange_append packet8x7RFrom60 packet8x7RFrom66)) (rowRange_append (rowRange_append packet8x7RFrom72 packet8x7RFrom78) (rowRange_append packet8x7RFrom84 packet8x7RFrom90)))) i)
private def packet8x7IAt (index : ℕ) : Prop := rowOK data.radix 9157 96 91 (data.digit (packet8x7.leftRows index)) packet8x7.quotientWide (oneAt index)=true
private theorem packet8x7IFrom0 : RowRange packet8x7IAt 0 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom12 : RowRange packet8x7IAt 12 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom24 : RowRange packet8x7IAt 24 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom36 : RowRange packet8x7IAt 36 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom48 : RowRange packet8x7IAt 48 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom60 : RowRange packet8x7IAt 60 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom72 : RowRange packet8x7IAt 72 12 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7IFrom84 : RowRange packet8x7IAt 84 7 := by
  unfold RowRange packet8x7IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet8x7I (i : Fin 91) : rowOK data.radix 9157 96 91 (data.digit (packet8x7.leftRows i.val)) packet8x7.quotientWide (oneAt i.val)=true := by
  simpa only [packet8x7IAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet8x7IFrom0 packet8x7IFrom12) (rowRange_append packet8x7IFrom24 packet8x7IFrom36)) (rowRange_append (rowRange_append packet8x7IFrom48 packet8x7IFrom60) (rowRange_append packet8x7IFrom72 packet8x7IFrom84))) i)
private theorem packet8x7Good : packet8x7.Good := ⟨by decide +kernel,packet8x7S,packet8x7Q,packet8x7R,packet8x7I⟩
theorem rank_from_chart (chart : Chart 9157 10 511 4578 13 532)
    (colors : ∀ d,data.color d=(colour (r:=4578) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,511,4466] 4578 := by
  have W8x7 := chart.marked_light data packet8x7 colors normals (36 : ZMod 9157) rootChecks.2 rootChecks.1 light ordinaryInjective packet8x7Good (by decide)
  let mark (_ : Fin 14) := 327
  let width (_ : Fin 14) := 319
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  exact W8x7
end B511Numbers

end

section

namespace B511Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 9157) := ⟨by norm_num⟩
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 11 0x23200800e0180280400600800800
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x47663a11c78df46d63591a38cd464631117f8bb45b62c915b8a945262811378974496239114885c40a1f30f0873c37a1ab0cc861c2ea1630a884fc25a11b08483dc1ca0d306082bc13a08b03c819c0aa043018807c019ffaff47f5bf89fb2fd07e3bef9f6afac7d1be69f22f887bfbdd9edaf647adbd49e92f4079bbcb9e4af1c789bc2de04ef97783b9ddbced57663b0dd74eb2754ba81d2ee8e74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b5bc8ddb6e93725b80db76d73699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a62d2868fb459a1ad0467db3c99d2ce066bb33998ccbd65a32ad944c99648321d8fcc75636318d8b4c51624310186ec2e612b071826c0b6012fe57e0be75ef2f55798bc35dd2ec5750b9f5cb2e35708b7b5b92da56c0b575a72d15678b335952c85630b0f5832bf55e8aeb5712b655a0ac755f2ad5558aa354d2a45510a7f53b29b54c8a5b5292925480a375172895438a1350528053f09ef4f327753a89cb4e126e53629a84cfa65931a9844bda5c92d29604aba53928a93c499a4a9242918487a4191fa8f4475a3891b28d0463a2f916a8ac451a26912288843fa1d90da86442da14909284041ba0b904a81c409a0290027f83f79f98fba7d43e59f08f727b03d39e78f2a78c3c19de8ee27693b01d5ce9c74539e1ccce5472138c1c3ce0c6fd37a1bacdc46d93681b20d7e6b63569a90d366923449a04cf066f3331974ca864b32118e4c6062730f1854c186032fd17c4bd05df2eb1734b885bb2d916a4b405972c71614af85732b51584ab054f2a314f4a6852b2911464a2050727f13d49d84e326d13449904bf25b12b494849b249122490247823791988ba4542259108872430213907882a40c2018fe87e23e81ef8f5879a3c51de0ecc7543a11cc0e3c70c37d1ba0dac6c43591a80d1c67c3351960c8c6343111840bfc5ec2ed1720b6c5a42c91600adc55c2a514e0a4c51428113c09bc4cc25d12a092c484239118089c43c215106080c3f41f10f4077c3ac1cd0e206ec3641a90d0066031e1860be85d02d81630ad854829214109c04bc24c11d08a042c2040f9078039c1bc0d5066030c1740b1054027c12c08d04281f00e806b03101640a204801f80d805a02400d8048012000
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x23ecff76fc2fe53f47fb2fe0ff43fd1f57fb37dd7f09f93fd17ec7f81fd8fa3fd5becbf74fc1fe4bf43fb0fe47cdfe8df55fb27dcff05f91fd07ee3e4ff36fa2fd53ec7f72fc0fe43f51f17f937cd7e89f53fb17dc7f01f98f83fc5be4bf34fa1fd4bec3f70fc47bdfe0df15f927ccfe85f51fb07de3dcfef6f82fc53e47f32fa0fd43ed1ed7f737bd7e09f13f917cc7e81f58f63fb5bdcbef4f81fc4be43f30fa47adfd8ded5f727bcfe05f11f907ce3d4feb6f62fb53dc7ef2f80fc43e51e97f537ad7d89ed3f717bc7e01f18f43fa5bd4beb4f61fb4bdc3ef0f8479dfd0de95f527acfd85ed1f707be3ccfe76f42fa53d47eb2f60fb43dd1e57f3379d7d09e93f517ac7d81ed8f23f95bccbe74f41fa4bd43eb0f6478dfc8de55f3279cfd05e91f507ae3c4fe36f22f953cc7e72f40fa43d51e17f1378d7c89e53f3179c7d01e97f0b7897c69e43f297987ce1e88efbf81bc2be24f19f90bca3e60f3c779fbede05f0a788fc65e41f2879a3bafde6efaf813c27e22f18f903cb1dc7eeb7797be9e03f097887c61e48edbf71bbabde4ef9f80bc23e20f1c769fb6ddc5eea778fbe5e01f0878a3b2fda6edaf713ba7de2ef8f803c31d87ecb7697b69dc3ee97787be1e08ebbf61bb2bda4ed9f70bba3de0efc759faedd85eca768fb65dc1ee877a3aafd66ebaf613b27da2ed8f703bb1d47eab7597ae9d83ec97687b61dc8e9bf51baabd64eb9f60bb23da0edc749fa6dd45eaa758fae5d81ec876a3a2fd26e9af513aa7d62eb8f603b31d07e8b7497a69d43ea97587ae1d88e7bf41ba2bd24e99f50baa3d60ebc739f9edd05e8a748fa65d41ea875a39afce6e7af413a27d22e98f503ab1cc7e6b73979e9d03e897487a61d48e5bf31b9abce4e79f40ba23d20e9c729f96dcc5e6a738f9e5d01e8874a392fca6e5af3139a7ce2e78f403a31c87e4b7297969cc3e6973879e1d08e3bf21b92bca4e59f30b9a3ce0e7c719f8edc85e4a728f965cc1e6873a38afc66e3af213927ca2e58f3039b1c47e2b71978e9c83e497287961cc8e1bf11b8abc64e39f20b923ca0e5c709f86dc45e2a718f8e5c81e4872a382fc26e1af1138a7c62e38f203931c07e0b7097869c43e2971878e1c88dfbf01b82bc24e19f10b8a3c60e3c6f9f7edc05e0a708f865c41e2871a37afbe6dfaf013827c22e18f1038b1bc7deb6f977e9c03e097087861c48ddbef1b7abbe4df9f00b823c20e1c6e9f76dbc5dea6f8f7e5c01e0870a372fba6ddaef137a7be2df8f003831b87dcb6e97769bc3de96f877e1c08dbbee1b72bba4dd9ef0b7a3be0dfc6d9f6edb85dca6e8f765bc1de86fa36afb66dbaee13727ba2dd8ef037b1b47dab6d976e9b83dc96e87761bc8d9bed1b6abb64db9ee0b723ba0ddc6c9f66db45daa6d8f6e5b81dc86ea362fb26d9aed136a7b62db8ee03731b07d8b6c97669b43da96d876e1b88d7bec1b62bb24d99ed0b6a3b60dbc6b9f5edb05d8a6c8f665b41da86da35afae6d7aec13627b22d98ed036b1ac7d6b6b975e9b03d896c87661b48d5beb1b5abae4d79ec0b623b20d9c6a9f56dac5d6a6b8f5e5b01d886ca352faa6d5aeb135a7ae2d78ec03631a87d4b6a97569ac3d696b875e1b08d3bea1b52baa4d59eb0b5a3ae0d7be9db50ba94d51eacb583ad0d74695f4cda75d426a4f545ab1d606b6348fa56d32e9d3507a92d50eac3591a37d2369574c9a73d416a47541ab8d13e8db48ba54d31e9cb503a90d54685f44da35d22694f4c5a71d406a6340fa16d12e8d3487a52d30e9c35119f7d036857449a33d2169474c1a78cf3e7db40ba14d11e8cb483a50d34675f3cd9f5d02684f445a31d20695f3ad9e5cfa680f425a21d18692336f9c6ceae7933e7a02d08e8834719a7cdb67173a99e3cf96807421a28ccbe69b36b9c4ce9e78b3e3a00d0c661f32d9a5cda670f3a59e1cf8681f30d995cd266cf3859d1cf067e32cf976cc2e6533479b2ce0e7433d1957cb365d7309993cd166c73819d8ca3e55b2cb974cc1e64b3439b0ce464df28d955cb265cf305991cd066e324f936ca2e5532c7972cc0e643351917c9364d7289953cb165c7301998c83e45b24b934ca1e54b2c3970cc463df20d915c9264cf285951cb065e31cf8f6c82e453247932ca0e5432d18d7c7363d7209913c9164c7281958c63e35b1cb8f4c81e44b243930ca462df18d8d5c7263cf205911c9064e314f8b6c62e3531c78f2c80e443251897c5362d71898d3c7163c7201918c43e25b14b8b4c61e34b1c38f0c8461df10d895c5262cf1858d1c7063e30cf876c42e2531478b2c60e3431d1857c3361d7109893c5162c71818d8c23e15b0cb874c41e24b1438b0c6460df08d855c3261cf105891c5062e304f836c22e1530c7872c40e243151817c1360d7089853c3161c7101898c03e05b04b834c21e14b0c3870c445fdf00d815c1260cf085851c3061defed805c0a608f065841c2861a2faf7e6bfae013027822c18e1030b17c7beb5f96fe9803c096087061848bdbdf1afab7e4bf9e00b023820c1c5e9ef6d7c5bea5f8efe5801c0860a2f2f7a6bdadf12fa77e2bf8e003031787bcb5e96f697c3be95f86fe1808bbbde1af2b7a4bd9df0afa37e0bfc5d9eeed785bca5e8ef657c1be85fa2eaf766bbade12f277a2bd8df02fb1747bab5d96ee9783bc95e86f617c8b9bdd1aeab764bb9de0af237a0bdc5c9ee6d745baa5d8eee5781bc85ea2e2f726b9add12ea7762bb8de02f31707b8b5c96e69743ba95d86ee1788b7bdc1ae2b724b99dd0aea3760bbc5b9eded705b8a5c8ee65741ba85da2daf6e6b7adc12e27722b98dd02eb16c7b6b5b96de9703b895c86e61748b5bdb1adab6e4b79dc0ae23720b9c5a9ed6d6c5b6a5b8ede5701b885ca2d2f6a6b5adb12da76e2b78dc02e31687b4b5a96d696c3b695b86de1708b3bda1ad2b6a4b59db0ada36e0b7c599eced685b4a5a8ed656c1b685b9eccd675b425a4ed456b1b605b62c8f656b32d9d2d07692b50dac2d91637b235956cc9673b415a46d416b8b13d8dac8b654b31d9cad03690b54585ec4d635b22594ecc5671b405a62c0f616b12d8d2c87652b30d9c2d115f7b035856c49633b215946cc1678af3d7dac0b614b11d8cac83650b34575ebcd5f5b02584ec45631b205962b8f5d6af2d7d2c07612b10d8c2c915b7ae35756bc95f3b015846c41638ad3d6dab8b5d4af1d7cac03610b14565eb4d5b5ae2574ebc55f1b005862b0f596ad2d6d2b875d2af0d7c2c11577ac35656b495b3ae15746bc15f7abb5616b295a3ad95706ba15e8aabd59aaeb584ac9d68ab635c0aec551eaad565aba560eb255a1ad85722a6f546aaad592ae7582ac8d682b71527a9b5516aa9563ab95606b215a8a8bd49aa6b544aa9d58aae3580acbd45aa4b534aa1d54aac3570ac453dea0d515a9254cea85551ab055e29cf4f6a82d452a47532aa0d542ad14d7a7353d6a09513a9154c6a81558a63d35a9cb4f4a81d44aa43530aa452de98d4d5a7253cea05511a9054e294f4b6a62d3529c74f2a80d442a51497a5352d69894d3a7153c6a01518a43d25a94b4b4a61d34a9c34f0a8451de90d495a5252ce9854d1a7053e28cf476a42d2529474b2a60d3429d1457a3351d6909493a5152c69814d8a23d15a8cb474a41d24a9434b0a6450de88d455a3251ce905491a5052e284f436a22d1528c7472a40d242951417a1350d6889453a3151c6901498a03d05a84b434a21d14a8c3470a444fde80d415a1250ce885451a3051e27cf3f6a02d052847432a20d1428d13d79f34fd6809413a1150c68814589e3cf5a7cb3f4a01d04a843430a244ede78d3d59f24fce805411a1050e274f3b69e2cf527c73f2a00d0428513979d34ed67893d39f14fc68014189c3ce5a74b3b49e1cf4a7c33f0a044dde70d3959d24ece7853d19f04fe26cf3769c2ce527473b29e0cf427d13579b34dd67093939d14ec67813d89a3cd5a6cb3749c1ce4a7433b09e44cde68d3559b24dce7053919d04ee264f3369a2cd526c73729c0ce427513179934cd66893539b14dc6701398983cc5a64b3349a1cd4a6c33709c44bde60d3159924cce6853519b04de25cf2f6982cc526473329a0cd426d12d79734bd66093139914cc6681358963cb5a5cb2f4981cc4a6433309a44ade58d2d59724bce6053119904ce254f2b6962cb525c72f2980cc426512979534ad65892d39714bc6601318943ca5a54b2b4961cb4a5c32f098449de50d2959524ace5852d19704be24cf276942ca525472b2960cb425d125793349d65092939514ac65812d8923c95a4cb274941ca4a5432b096448de48d25593249ce5052919504ae244f236922c9524c7272940ca4255121791348d648925393149c6501298903c85a44b234921c94a4c327094447de40d21591248ce48525193049e23cf1f6902c852447232920c9424d11d78f347d640921391148c64812588e3c75a3cb1f4901c84a44323092446de38d1d58f247ce40521191048e234f1b68e2c7523c71f2900c8424511978d346d63891d38f147c64012188c3c65a34b1b48e1c74a3c31f090445de30d1958d246ce3851d18f047e22cf1768c2c6523471b28e0c7423d11578b345d63091938d146c63811d88a3c55a2cb1748c1c64a3431b08e444de28d1558b245ce3051918d046e224f1368a2c5522c71728c0c64235111789344d62891538b145c6301198883c45a24b1348a1c54a2c31708c443de20d11589244ce2851518b045e21cf0f6882c4522471328a0c5422cf0e687ac412227122898c5022b10c786b43961e9103889448626114885bc31a1ab0e4879c40a22312089c429e16d0c586a438e1e510188844a212f0a685ac3121a70e2878c40223108784b42961690c386943861e110883bc21a12b0a4859c30a1a30e087c419e0ed08584a428e1650c186843a20af06683ac2121270a2858c3021b104782b41960e908384942861610c881bc11a0ab064839c20a1230a085c409e06d04582a418e0e508184842a202f02681ac1120a7062838c20213100780b409606904382941860e10887fbc01a02b024819c10a0a306083c3f9dfed00580a408e06504182841a1faefe67fac012027022818c1020b0fc77eb3f95fe900380940860610487dbbf19faafe47f9c00a02302081c3e9df6cfc57ea3f8dfe500180840a1f2efa67dabf11fa6fe27f8c002030f877cb3e95f68fc37e93f85fe10087bbbe19f2afa47d9bf09fa2fe07fc3d9deecf857ca3e8df64fc17e83fa1eaef667babe11f26fa27d8bf01fb0f477ab3d95ee8f837c93e85f60fc879bbd19eaaf647b9be09f22fa07dc3c9de6cf457aa3d8dee4f817c83ea1e2ef2679abd11ea6f627b8be01f30f0778b3c95e68f437a93d85ee0f8877bbc19e2af24799bd09ea2f607bc3b9ddecf0578a3c8de64f417a83da1daeee677abc11e26f22798bd01eb0ec776b3b95de8f037893c85e60f4875bbb19daaee4779bc09e22f2079c3a9dd6cec576a3b8dde4f017883ca1d2eea675abb11da6ee2778bc01e30e8774b3a95d68ec37693b85de0f0873bba19d2aea4759bb09da2ee077c399dcece8574a3a8dd64ec17683ba1caee6673aba11d26ea2758bb01db0e4772b3995ce8e837493a85d60ec871bb919caae64739ba09d22ea075c389dc6ce4572a398dce4e817483aa1c2ee2671ab911ca6e62738ba01d30e0770b3895c68e437293985ce0e886fbb819c2ae24719b909ca2e6073c379dbece0570a388dc64e4172839a1baede66fab811c26e22718b901cb0dc76eb3795be8e037093885c60e486dbb719baade46f9b809c22e2071c369db6cdc56ea378dbe4e0170838a1b2eda66dab711ba6de26f8b801c30d876cb3695b68dc36e93785be0e086bbb619b2ada46d9b709ba2de06fc359daecd856ca368db64dc16e837a1aaed666bab611b26da26d8b701bb0d476ab3595ae8d836c93685b60dc869bb519aaad646b9b609b22da06dc349da6cd456aa358dae4d816c836a1a2ed2669ab511aa6d626b8b601b30d0768b3495a68d436a93585ae0d8867bb419a2ad24699b509aa2d606bc339d9ecd0568a348da64d416a835a19aece667ab411a26d22698b501aaecd6672b3d1a06d12690b4c1a90cb766333559c8cf36813445a40d38653b2d998acd4671b3c9a02d10694325d94ccb5662334d9c4cf1680346190ec96652b2d1986cd2670b3c1a10c776433255948cb366133459c0cf8633b1d990ac94651b2c9982cd0674315d8ccc75642324d944cb1660336188ec56632b1d1906c92650b2c1990c3762331558c8c736413245940cb8613b0d988ac54631b1c9902c90654305d84cc35622314d8c4c71640326180ec16612b0d1886c52630b1c1910bf76033055848c3362131458c0c785f3afd980ac14611b0c9882c506342f5d7ccbf5602304d844c31620316178ebd65f2afd1806c12610b0c1890bb75e32f557c8bf36013045840c375db2f157a8be35f93005820c285cbae9976abc45e9af897e2c0060c2e1d72cba55da2f0d7a4be15f830216eeb865caae91766bc25e8af817f0b675bb2e15728ba35d92f057a0be85abad996eab845c9ae89762bc05ec2d1d6acb655ba2e0d724ba15d82f2166eb465aaad916e6b825c8ae8176eb365a2ad516c6b725c0ae41750b175932cd5688b535b12dc5700b98583ac5964ab345a1ad496c2b705c42bdd60cb155922ccd684b515b02de15ceaf6582ac51646b325a0ad416d0ad75732bd5608b135912cc5680b58563ab595caaf4581ac49642b305a42add58cad55722bcd604b115902ce154eab6562ab515c6af2580ac41650a975532ad5588ad35712bc5600b18543aa5954aab4561ab495c2af058429dd50ca955522acd584ad15702be14cea76542aa51546ab2560ab415d0a5753329d5508a935512ac5580ad8523a9594caa74541aa49542ab056428dd48ca5553229cd504a915502ae144ea36522a9514c6a72540aa41550a1751328d5488a5353129c5500a98503a85944aa34521a9494c2a7054427dd40ca1551228cd484a5153029e13ce9f6502a851446a32520a9414d09d74f327d5408a1351128c5480a584e3a7593ca9f4501a849442a3052426dd38c9d54f227cd404a1151028e134e9b64e2a7513c69f2500a8414509974d326d53889d34f127c5400a184c3a65934a9b44e1a7493c29f050425dd30c9954d226cd3849d14f027e12ce9764c2a6513469b24e0a7413d09574b325d53089934d126c53809d84a3a5592ca9744c1a6493429b04e424dd28c9554b225cd3049914d026e124e9364a2a5512c69724c0a64135091749324d52889534b125c5300998483a45924a9344a1a5492c29704c423dd20c91549224cd2849514b025e11ce8f6482a4512469324a0a5412d08d747323d520891349124c5280958463a3591ca8f4481a4492429304a422dd18c8d547223cd20491149024e114e8b6462a3511c68f2480a44125089745322d51888d347123c5200918443a25914a8b4461a3491c28f048421dd10c89545222cd1848d147023e10ce876442a2511468b2460a3411d085743321d510889345122c51808d8423a1590ca874441a2491428b046420dd08c85543221cd10489145022e104e836422a1510c6872440a24115081741320d508885343121c5100898403a05904a834421a1490c28704441fdd00c81541220cd08485143021e0fce7f6402a051046832420a1410d07d73f31fd500881341120c50808583e39f58fca7f4401a0490428304241edcf8c7d53f21fcd00481141020e0f4e7b63e29f50fc67f2400a04104e7a63da9f10fa67e23f8a0010307873cb1e94f687c33e91f84fe08083bb9e18f2a7a43d99f08fa27e03fc1d9ceec7853ca1e8cf647c13e81fa0eae7663ba9e10f267a23d89f00fb07473ab1d94ee87833c91e84f607c839b9d18eaa7643b99e08f227a03dc1c9ce6c7453aa1d8cee47813c81ea0e2e72639a9d10ea67623b89e00f3070738b1c94e687433a91d84ee078837b9c18e2a7243999d08ea27603bc1b9cdec70538a1c8ce647413a81da0dae6e637a9c10e267223989d00eb06c736b1b94de87033891c84e6074835b9b18daa6e43799c08e2272039c1a9cd6c6c536a1b8cde47013881ca0d2e6a635a9b10da66e23789c00e3068734b1a94d686c33691b84de070833b9a18d2a6a43599b08da26e037c199ccec68534a1a8cd646c13681ba0cae66633a9a10d266a23589b00dae65633299d0d066923509ac0d906373231954cc86733411a44d406b831398d8c8a65433199c8d02690354185cc4c635322194ccc46713401a60c0e61631298d0c8665233099c0d105f73031854c486333211944cc06782f397d8c0a61431198c8c82650334175cbcc5f5302184cc446313201960b8e5d62f297d0c0661231098c0c905b72e31754bc85f33011844c406382d396d8b8a5d42f197c8c02610314165cb4c5b52e2174cbc45f13001860b0e5962d296d0b865d22f097c0c105772c31654b485b32e11744bc05f82b395d8b0a5942d196c8b825d02f4155cacc5752c2164cb445b12e01760a8e5562b295d0b065922d096c0b905372a31554ac85732c11644b405b829394d8a8a5542b195c8b025902d4145ca4c5352a2154cac45712c01660a0e51629294d0a865522b095c0b104f72831454a485332a11544ac057827393d8a0a51429194c8a825502b4135c9cc4f5282144ca445312a0156098e4d627293d0a0651229094c0a904b726313549c84f32811444a4053825392d898a4d427193c8a02510294125c94c4b5262134c9c44f1280146090e49625292d09864d227093c0a1047724312549484b326113449c04f823391d890a49425192c89824d0274115c8cc475242124c9444b1260136088e45623291d090649225092c099043722311548c847324112449404b821390d888a45423191c8902490254105c84c435222114c8c4471240126080e41621290d088645223091c09103f7203105484843322111448c04781f38fd880a41421190c88824502340f5c7cc3f5202104c844431220116078e3d61f28fd080641221090c08903b71e30f547c83f320110448404381d38ed878a3d41f18fc88024102140e5c74c3b51e20f4c7c43f1200106070e3961d28ed07863d21f08fc08103771c30e547483b31e10f447c03f81b38dd870a3941d18ec87823d01f40d5c6cc3751c20e4c7443b11e00f6068e3561b28dd07063921d08ec07903371a30d546c83731c10e447403b81938cd868a3541b18dc87023901d40c5c64c3351a20d4c6c43711c00e6060e3161928cd06863521b08dc07102f71830c546483331a10d446c03781738bd860a3141918cc86823501b40b5c5cc2f51820c4c6443311a00d6058e2d61728bd06063121908cc06902b71630b545c82f31810c446403381538ad858a2d41718bc86023101940a5c54c2b51620b4c5c42f11800c6050e2961528ad05862d21708bc06102771430a545482b31610b445c02f713b0a145282a31590b045a02e812b89984ea2841498a885622c016c091c4ac26513a0a0c5242a11580b2046e24612a89904e62821488a8057022711b09144a82631390a045202a711308d448825313109c4500298103885844a23412189484c2270143881842a22411989084a226013c079c3ec20510a088c46424112809a03ae1e60fa881042622211889004ae1d60f287d040621211088c04901b70e307543c81f310108444402380d386d838a1d40f187c8402210114065c34c1b50e2074c3c41f1100086030e1960d286d03861d20f087c04101770c306543481b30e107443c01f80b385d830a1940d186c83821d00f4055c2cc1750c2064c3441b10e0076028e1560b285d03061920d086c03901370a305542c81730c106443401b809384d828a1540b185c83021900d4045c24c1350a2054c2c41710c0066020e11609284d02861520b085c03100f708304542481330a105442c017807383d820a11409184c82821500b4035c1cc0f5082044c2441310a0056018e0d607283d020611209084c02900b706303541c80f3081044424013805382d818a0d407183c8202110094025c14c0b5062034c1c40f1080046010e09605282d01860d207083c020e08604a82901660c206883801f006703b02141280a305903041a00e703301d410809305102c41800d802381580ca07404182481420b006400dc08c05503201cc10409105002e004e03602281500c6072040824014e02601a81100a6062038820013000700b009406804302901840e0087ffb801802a02401981080a206003bff9bfec00500a008c064041028019ffadfe5ffa801002602201881000affc6feaff93fe80030090084060047fdb7f17fa9fe3ff9800802202001bfe9bf6bfc4fe9ff8bfe4001008009ff2dfa5fda7f0ffa5fe1ff8800002ff86fcafe93f67fc2fe8ff83fe000
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x9facfd27e73f29f8cfc27df3ee9f6cfb27d73ea9f4cfa27cf3e69f2cf927c73e29f0cf827bf3de9eecf727b73da9eccf627af3d69eacf527a73d29e8cf4279f3ce9e6cf327973ca9e4cf2278f3c69e2cf127873c29e0cf0277f3be9decef27773ba9dccee276f3b69daced27673b29d8cec275f3ae9d6ceb27573aa9d4cea274f3a69d2ce927473a29d0ce8273f39e9cece7273739a9ccce6272f3969cace527273929c8ce4271f38e9c6ce3271738a9c4ce2270f3869c2ce127073829c0ce026ff37e9becdf26f737a9bccde26ef3769bacdd26e73729b8cdc26df36e9b6cdb26d736a9b4cda26cf3669b2cd926c73629b0cd826bf35e9aecd726b735a9accd626af3569aacd526a73529a8cd4269f34e9a6cd3269734a9a4cd2268f3469a2cd126873429a0cd0267f33e99eccf267733a99ccce266f33699accd2667332998ccc265f32e996ccb265732a994cca264f326992cc92647322990cc8263f31e98ecc7263731a98ccc6262f31698acc52627312988cc4261f30e986cc3261730a984cc2260f306982cc12607302980cc025ff2fe97ecbf25f72fa97ccbe25ef2f697acbd25e72f2978cbc25df2ee976cbb25d72ea974cba25cf2e6972cb925c72e2970cb825bf2de96ecb725b72da96ccb625af2d696acb525a72d2968cb4259f2ce966cb325972ca964cb2258f2c6962cb125872c2960cb0257f2be95ecaf25772ba95ccae256f2b695acad25672b2958cac255f2ae956cab25572aa954caa254f2a6952ca925472a2950ca8253f29e94eca7253729a94cca6252f29694aca52527292948ca4251f28e946ca3251728a944ca2250f286942ca12507282940ca024ff27e93ec9f24f727a93cc9e24ef27693ac9d24e7272938c9c24df26e936c9b24d726a934c9a24cf266932c9924c7262930c9824bf25e92ec9724b725a92cc9624af25692ac9524a7252928c94249f24e926c93249724a924c92248f246922c912487242920c90247f23e91ec8f247723a91cc8e246f23691ac8d2467232918c8c245f22e916c8b245722a914c8a244f226912c892447222910c88243f21e90ec87243721a90cc86242f21690ac852427212908c84241f20e906c83241720a904c82240f206902c812407202900c8023ff1fe8fec7f23f71fa8fcc7e23ef1e08d3467232f17e8b2c55a2a110d86642ea165079832409a04301f80e401e00b001
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x27eb3f49f9cfca7e33f09f7cfba7db3ec9f5cfaa7d33e89f3cf9a7cb3e49f1cf8a7c33e09efcf7a7bb3dc9edcf6a7b33d89ebcf5a7ab3d49e9cf4a7a33d09e7cf3a79b3cc9e5cf2a7933c89e3cf1a78b3c49e1cf0a7833c09dfcefa77b3bc9ddceea7733b89dbceda76b3b49d9ceca7633b09d7ceba75b3ac9d5ceaa7533a89d3ce9a74b3a49d1ce8a7433a09cfce7a73b39c9cdce6a7333989cbce5a72b3949c9ce4a7233909c7ce3a71b38c9c5ce2a7133889c3ce1a70b3849c1ce0a7033809bfcdfa6fb37c9bdcdea6f33789bbcdda6eb3749b9cdca6e33709b7cdba6db36c9b5cdaa6d33689b3cd9a6cb3649b1cd8a6c33609afcd7a6bb35c9adcd6a6b33589abcd5a6ab3549a9cd4a6a33509a7cd3a69b34c9a5cd2a6933489a3cd1a68b3449a1cd0a68334099fccfa67b33c99dccea67333899bccda66b334999ccca663330997ccba65b32c995ccaa653328993cc9a64b324991cc8a64332098fcc7a63b31c98dcc6a63331898bcc5a62b314989cc4a623310987cc3a61b30c985cc2a613308983cc1a60b304981cc0a60330097fcbfa5fb2fc97dcbea5f32f897bcbda5eb2f4979cbca5e32f0977cbba5db2ec975cbaa5d32e8973cb9a5cb2e4971cb8a5c32e096fcb7a5bb2dc96dcb6a5b32d896bcb5a5ab2d4969cb4a5a32d0967cb3a59b2cc965cb2a5932c8963cb1a58b2c4961cb0a5832c095fcafa57b2bc95dcaea5732b895bcada56b2b4959caca5632b0957caba55b2ac955caaa5532a8953ca9a54b2a4951ca8a5432a094fca7a53b29c94dca6a53329894bca5a52b294949ca4a523290947ca3a51b28c945ca2a513288943ca1a50b284941ca0a50328093fc9fa4fb27c93dc9ea4f327893bc9da4eb274939c9ca4e3270937c9ba4db26c935c9aa4d3268933c99a4cb264931c98a4c326092fc97a4bb25c92dc96a4b325892bc95a4ab254929c94a4a3250927c93a49b24c925c92a493248923c91a48b244921c90a48324091fc8fa47b23c91dc8ea47323891bc8da46b234919c8ca463230917c8ba45b22c915c8aa453228913c89a44b224911c88a44322090fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7863b11cf8e346f63691ab8d146663211878bf45d62d91638ad454629113f89b44b62491f6889c42a2030f8877c39a1bb0d4865c30a1730b0853c27a12b08c841c1ea0e306882fc15a09b04481dc0ca05302080bc03a00affc7f9bfa9fc2fd87e7bf19f7afb47d5be89f32f907c3bdf9eeaf6c7b1bd69ea2f4879fbcd9e5af2478dc7d5e14f0177c3bbddccedd76a3b2dd851f4758baa1d3ee968f9ba15cf8e737353985cb0e4f72338f5c68e2b7113865c20e076ff37d5bd8de36ed3745b90dbf6db47c9b4ad9c6c9b629b02d786b7b599abad546a5b509a72d30693b479a2ad0c681b3e99e2ce866fb35a3e2cc565e32cd954ca164c323d90cc7d63a31ad8c4c5962847c187ec36616b0918371ef60530057f0bef5f32f757a8bcb5e12ee5760ba75cf2e55718b835bd2dc56d0b5f5ab2d35688b3b5992ca5640b175872c155f8af35752b855b0acf5632af5568aab5512a65520a8753f29d54d8a6352d2945490a3f51b28b5448a1b50928254009f74f727953b89d34e527063dc9b04d3a67932a98c4c1a5e92e29684afa55929a94449da4c925292048ba43920a8fc479a3a91c28d8467a31917a8b4455a289132890443a1f90ea86c431a1690a284841fa0d905a82440da0490128003fb9fb8fca7dc3e99f28f827b83d79e98f3a7943c59e08ef31ed3b41d7ceac74d3a21cece647293901c5ce1c70537e1bccdd46e136c47b0d8e6be35a9ab0d4669a348c7acd006773371994cb86533251904c7062f3131874c2860b30117e4be05e72ef1754b985c32dd16c4b5059f2cb1634b0857b2b915a4ac05572a71514a785332951484a3050f28313f49e84eb27113649a04c725f12d49584a324d12463d448023b91b88ca45c2299128882438217909883a41420590087f23f01f38f787ab1e91e20eec7643a91d00e5c71c3851be0dcc6d43611ac0d3c68c33d19a0cac6443191880c1c5fc2f51760b8c5b42d11640afc56c2ad1520a6c52428914009dc4dc26512e094c49424111c08bc44c21d10a082c4041f90f8079c3bc1d50e6070c3741b10d447a032e18e0c285f23ce16b8f305682a31e50a004dc25c12508e044c21410107c03bc1cc0dd06a032c1840b9058029c13c0958f202123c607303501863c405002380f806a02c01180680220088f0475e39d1c58de46ce3551a18cc463e30d17d8ba45ae2c51598a8451e27d135896448e237112884c4021ef0ee872c3721a70ca860c2e215f0a684ec25211708283cc1c20cf05e82ac13208703a818c0a203f016806c011ff6ff27f4bf81faefce7e2bef1f66faa7d0be61f1ef867bebdd1ed6f627acbd41e8ef3e79abcb1e46f1a7893c25e00ef77773b95db8ed37653b05d72eb0753ba79d2ae8d74239edce4e69730395dc9ce4571e38cdc54e2170c383dc0cdfd6fa37adbc4dd96e8371db7cdb56d6b691b36d926c4b601aeed6e6b2b571aa6d4a6a0b4e1a5ed2668eb451a16d0267cb3c19cecde66ab335988cbb65932a5940c9764732158f8c7363531858b0c4f623b0f986ac2c611b069824c096002fdd7dcbe55ee2f4d794bc15dc2ebd74cb9d5ca2e2d704b795b82d9d6bcb555a62d0d674b315942c7d62cb0d5822bed5e4ae95702b5d59cac555e2acd554aa154c2a3d50ca7d53a29ad4c4a59528291d47ca35516288d434a1150427fd3ec9ed4f2276d3a49c94e026e135e9a64cea6513169824bca5c12ce95e4aaa53128693a498a4a123e916486a4111f68f2474a3811ae8ce462a2f11668aa450a26111e88643ea1d10d686242ca14108e83e41aa0b104681a408a020ffe7f63f69f90fb67d23e49f00f6e7ae3d29e70f2678a3c09de0ee07673af1d54e9874339d1cc4e5071f38b1c34e086fb3791ba4dc06d73679b18d7a6b43559a88d3269034419fccec66d332196cca464932018dcc5c62530e184cc146012fc17bcbcc5dd2ea172cb845b92d8169cb3c5952c6160caf45712b4157caac54d2a214eca64529290145ca1c50527e13cc9d44e126c133c98c4bd25a12ac94449924812208fe47623691908b6452224910086e42e212907082640a2008fe07de3e61ee8f507983c31dd0ec475039f1cb0e3470837b1b90da46c03571a70d146783331950c8463030f1830bf45e82eb1710b645a02c715f0ad45582a314d0a4451027f13b09b44c825b1290924480237117089443821310508043f01ef0f307743a81cb0e106e43601a70cf865831a1840bd85cc2d41620ac854029013f09b04b424811b08904242000f707703941b80d306503041700af053027412808c04181ec0e4069030016009e04601e80d005602200c804000f1df8eb47363891bb8d946a63411978c746162f91738b545862b114f8a344f626912b891446a22310887fc3da1db0e486dc34a1930c085bc2ba14b09c849c22a103078837c19a0bb054825c10a073030813c07a02b00c801bfe9fe2fe87efbf59f9afc47ddbec9f52fa07cbbe39f0af7c7b9bda9ec2f587a7bd19e7af34795bc89e32f117843bfddeceed7723b6dda4ec97603ae1d5eea674eba51d18e8373d39c5cd0e5f72b3935c88e3b71938a5c40e177073815bf8df36f53785bb0dcf6e336f5b68dac6d1b669b22d886bfb5d9adad646adb549a92d4069bb4b9a4ad1c689b429a02cf8677b3999bacd4666330d974cb1654327d92cc8d64231ed8e4c69630315d89cc4661eb0d1856c2260cb045810bff5fb2fb57c8bdb5e92f25780bb75d72e95738b935c52e056f0b6f5b32d756a8b4b5a12ce5660b2758f2c55618b0357d2bc55d0adf56b2b35588abb5592aa5540a975472a154f8a7353529854b0a4f52328f5468a2b5112865420a074ff27d53d89e34ed27453909bf4dba6b934a99c4c9a6293029784b7a5992ba9544a5a509272930493a47922a90c481a3e91e28e846fa35919a8c445da2c91528a044ba23910a87c439a1a90c2858427a11907a834415a0890328104039ff8fea7ec3f19f68fa27c83df9ed8f5a7a43cd9e48f127803bb9dbcecc75d3aa1d2ce847393981c9ce3c7153861c0cdf46f13741b7cdac6ce3629af0d666aa3509a60d1e68733f19d4cd866332d1944c9063f31b18b4c4861b3091824c005f72f71794bb85d32e51704b705af2d31674b2858b2c115e4ae05672af1554a9854329d14c4a5051f28b1434a084fb27913a49c04d726713149784b3255128493048f24391f88ea46c23191688a244821f90d885a42420d90488124001fb8fb87ca3dc1e98f2c7843b91d80e9c73c3951c60e0c6f43711b40d7c6ac34d1a20cec6643291900c5c61c30517e0bcc5d42e116c0b3c58c2bd15a0aac5442991480a1c4fc275136098c4b425112408fc46c22d112086c42420910007dc3dc1e50ee074c3941c10dc06bc34c19e0ca863030617a0b905a42c21580a7851c27c135096048c23411108403fc1ec0ed072036c1a40c906002dc15c0a504e024c11608203d01c40d005f02b813808a03c01980a8042018007801a3bd1d58e6470e3751b18d4467e32d18d8c245ee2e51698b0455e29d14589e44ce25512188cc44220f0fe87ac3b21c70da868c32217f0b6856c292137092844c2020ef06e832c1720a704a820c0e205f02680ec0520170027fcbfc1fcefde7eabf31f86fba7d8bea1f3ef967c6be11ef6f727b4bd81eaef4e7a2bcf1e66f2a790bc61e20f0777f3bd5dd8ee376d3b45d90ebf75bbab9d4ae9c749ba2dd04e79738399dcbce55726390dc74e31714387dc2ce0d70237edbe4de96f0375db9cdc56de36cdb56da26ccb641b0ed7e6bab5b1ac6d5a6a8b521a7ed36696b491a36d12684b4019eecee672b3719a6ccb66132e5960ca764f3255918c8363d31c58d0c5f62b313588ac3c619b0a9842c18608301d7fcbf55f62f8d7b4bd15e42efd76cbad5d22e6d724b895c02ddd6dcb655ae2d4d694b4159c2cbd64cb1d58a2c2d604af95782b9d5bcad55662b0d574ab15542a7d52ca8d54229ed4e4a69530295d49ca4551e28cd454a2150c283d40c9fd4fa27ad3c49d94e8271d37c9b64d6a6913369924c4a6012ee96e4b2a5712a694a4a0a4e125e92648ea45121690247ca3c11ce8de46aa3311868ba458a2a113e896446a2110f6872434a1810ae84e422a0f106682a410a06101e8063fe9fd0fd67e23ec9f40f8e7be3da9eb0f4679a3c89e20efe7763b71d94eb87533a51d04e7072f3931c74e2870b3811be4de06e736f1b54d9a6c435d9ac8d526a034b9a38d0c67d33a19accc4659328191cc7c635316188cc3461130417fcbec5ed2f2176cba45c92e016dcb5c5a52ce164cb145812bc15bcacc55d2aa152ca84539298149ca3c515286140c9f44f1274137c9ac4cd26212ec9644a9250125c91c48623e91d08d646222c914088e43e21a90b084641a20890207fe3f61f68f907b63d21e50f047703af1d30e7472838b1c10de46e03671af0d5469834319d0cc465031f18b0c346082fb1790ba45c02d71670b145782b31550a8453028f14309f44e826b13109644a024711f08d445822310d08444101ff0fb07b43c81db0e907243801b70d7069433a1940c586082f21710b405802ae14e0a304f426812b091046422010707f03d41d80e306d03441900bf05b02b414809b0490228102079038019c0bc0560268110076032014808002e00e002c7763a91cb8e146e63611a78cf46563191838bd45c62d115f8ab453628913b89944a6241118887c41a1fb0f4875c38a1b30d0863c2fa16b0ac851c26a12308883fc1da0db06482dc14a09304081bc0ba04b01c809c02a002ff87f7bf99fbafd47e5bf09f72fb07d3be79f2af8c7c1bde9ee2f687afbd59e9af4479dbcc9e52f2078bbc3de0cefd77a3baddc4ed97683b1dd7ceb6756ba91d36e927453a05cf0e6f7333975ca8e4b72138e5c60e2770f3855c18e036fd37c5bd0ddf6eb3735b88dbb6d936a9b42d986c7b619afad746b5b589ab2d506a3b4f9a6ad2c691b469a22d0867fb3d99dace466db349994cc165c32bd94cc9d64a322d904c79638319d8bcc556263111876c32614b08182ec0f6032ff57e8beb5f12f657a0bc75df2ed5758ba35cd2e45710b7f5bb2db56c8b5b5a92d25680b375972c95638b135852c055f0aef5732b755a8acb5612ae5560aa754f2a55518a8353d29c54d0a5f52b2935488a3b51928a5440a1750728153f89f34f527853b09cf4e326f536a9ac4d1a6693229884bfa5d92da9644ada54929294049ba4b924a91c489a4292028f8477a3991ba8d4465a3091728b0453a27912a88c441a1e90e286842fa15909a84441da0c905282040ba03900a7fc3f99fa8fc27d83e79f18f7a7b43d59e88f327903c39df8eea76d3b21d6cea47493a01cdce5c72538e1c4ce1470137c1bbcdcc6dd36a1b30d866ba3589aa0d3e6963469a14cf86733351984cb064f32318f4c6862b3111864c206072ff17d4bd85e32ed1744b905bf2db16b4b4859b2c91624b005772b71594ab85532a51504a7052f2931474a2850b28113e49e04e726f13549984c325d12c495049f24b123490a47c23991a88c2458227911887a43421590888324102038ff87ea3ec1f18f687a23c91e00edc75c3a51ce0e4c7143811bc0dbc6cc35d1aa0d2c6843391980c9c63c3151860c0c5f42f11740b7c5ac2cd1620aec5642a91500a5c51c28513e09cc4d426112c093c48c23d11a08ac444219108081c3fc1f50f6078c3b41d10e406fc36c1ad0d2067032618a0c085e02e01670af855829a14509e04cc25412108c043c20c0fd07a03ac1c40d9068031c17c0b5056028c13409104482000f006f03301740aa04c02180e806202800f805801a0048ee474e3951c18dc46be34d19d8ca462e3051798b8459e2bd1558a6450e275131894447e22f10e882c3f21e70ea870c36219f0c685ec2d21570a284cc24210f07e83ac1b20c705a828c12207f036816c092037012804c001feefee7f2bf71fa6fca7e0bee1f5efa67cebe51f16f827bcbdc1ecef5e7aabd31e86f3a798bca1e3ef167873c15df8ef37753b85db0ecf7633af5d6aeac751ba69d22e8974039ddcdce6572e394dc94e4171c38bdc4ce1d70a382dc04df96f8379dbbcdd56e6370db74db16d4b681b2ed8e6c2b5f1ae6d6a6b0b561a9ed4669eb4d1a56d2268cb441a0ecfe67ab3b19c6cda668b325980cb76573295938c9364532058f0c6f63331758a8c4b621b0e9862c2860fb05981cc055fe2fcd7d4be15ec2f3d78cbbd5da2ead744b995c82e1d6fcb755b62d8d6b4b515a42cfd66cb2d5922c6d624b095802bdd5dcae556e2b4d594ac155c2abd54ca9d54a2a2d504a79538299d4bca55526290d474a31514287d42ca0d50227ed3e49e94f0275d39c9c54de26d13569a24cca64130e97e4baa5b12c695a4a8a52127e936496a491236912484a4011ee8ee472a3711a68ca460a2e115e8a644ea25111688243ca1c10ce85e42aa13108683a418a0a103e816406a010ff67f23f49f80fae7ce3e29ef0f667aa3d09e60f1e7863be9dd0ed87633ad1d44e9073f39b1cb4e4871b3891c24e006f73771b94db86d33659b08d726b03539a78d2a68c34219ecce4669330195cc9c64531e18ccc5462130c183cc0c5fd2fa17acbc45d92e8171cb7c5b52d6168cb345912c415fcaec56d2b2156caa45492a014dca5c52528e144ca1450127c13bc9cc4dd26a132c9844b9258129c93c49524612108f647223491808ae44e22290f086642a210906081e4061fe8fd07d63e21ec8f407903bf1db0eb474839b1c90e247003771b70d946b83531a50d0467032f1930c7462830b1810be45e02e716f0b545982c315d0ac455029f14b0a3450827b13909a44c02571270914478233115088443020f10307f43e81eb0f107643a01c70df06d43581a30cd86483121800bb85bc2cc15e0aa853028813b09904a424011708704141f80f307503841b00cf06302f41680ab051026412008803f81dc0dc06502e015009604201c80c004e01e00a80300071db8e947263811b78d746963391938c546062f116f8b345762a914b8a144e626112788f445a21b10487dc3ca1d30e086bc33a18b0bc859c2aa143098847c21a0fb074835c18a0b3050823c0fa06b02c811c06a0230087ffbfd9fdafe47edbf49f92fc07dbbeb9f4af9c7c9be29f02f787b7bd99ebaf547a5bd09e72f30793bc79e2af0d7823bedde4ee97703b5dd9cec575e3ad1d56ea274cba41d10e7f73b39b5cc8e5b7293925c80e377173895c38e137053805bf0def6f33775ba8dcb6e136e5b60da86cfb659b1ad846bdb5c9ad2d606abb539a8ad3c699b4a9a42d18687b4199facf4675b3899b2cd066432fd96ccad652326d924c8964031dd8dcc6562e314d894c4261cb0c184ec1e60ab035808bfb5f92fa57c0bd75e72f15778bb35d52e85730b8f5c32df56e8b6b5b12d656a0b4759f2cd5658b2358d2c45610aff57b2bb55c8adb5692b25580ab75572a95538a935452a054f0a6f53329754a8a4b52128e5460a2750f2855418a034fd27c53d09df4eb27353889bb4d9a6a93429984c7a6192fa9744b5a5892b29504a3a4f926a92c491a46922290847fa3d91da8e446da3491928c045ba2b914a89c449a229102878437a1990ba854425a109072830413a07902a80c4019fe8fe27e83ef9f58f9a7c43dd9ec8f527a03cb9e38f0a77c3b99dacec47593a81d1ce7c7353961c8ce347113841bfcdec6ed3721b6cda46ca3609ae0d5e6a634e9a50d1668333d19c4cd065f32b1934c8863b31918a4c406173071814bf85f32f51784bb05cf2e316f4b685ab2d11664b205872bf15d4ad85632ad1544a9053f29b14b4a4851b2891424a004f727713949b84d326513049704af253127492848b24191e88e246822f915889a44421d90c885242020b903880a3fc1f98fa87c23d81e78f1c77c3b51d60e8c7343911c40dfc6ec36d1b20d6c6a43491a00cdc65c32518e0c4c61430117c0bbc5cc2dd16a0b2c5842b91580a9c53c2951460a0c4f4271134097c4ac24d12208ec464229110085c41c2050fe07cc3d41e10ec073c38c1bd0da06ac34419a0c886202fe1760b705942ba1540a5850c274131094047c22c10d08203ec1e40e9070035c19c0c505e02cc1540a104c023c10e07e03b01b40c805b0298128082038017809803a014005800a3b51d18e446fe36d1ad8d2466e3251898c045de2dd1658ae454e29514189c44be24d11d88ac4322070fa878c3a21bf0d6866c3121770b2854c28212f08e842c1f20e706a830c16209f04681ec0d205702280cc04200effe7fabfb1fc6fda7e8bf21f7efb67d6be91f36f927c4be01eeef6e7b2bd71ea6f4a7a0bce1e5ef2678ebc51e18f0377d3bc5dd0edf76b3b35d88ebb759baa9d42e98747ba1dcfce75736398dcb4e5172438fdc6ce2d712386dc24e0970037ddbdcde56ee374db94dc16dc36bdb4ed9e6cab631b06d7a6b8b5a1abed566a6b511a76d32694b481a2ed0e682b3f19e6cea670b36199ecc765f32d5958ca364d3245910c7f63b31b58c8c5b6293125882c38617b09983ac14606300d7f4bf15f42f7d7acbcd5e22eed764ba95d02e5d71cb855be2dcd6d4b615ac2d3d68cb3d59a2cad644b195882c1d5fcaf55762b8d5b4ad15642afd56caad5522a6d524a8954029dd4dca6552e294d494a4151c28bd44ca1d50a282d4049f94f8279d3bc9d54e6270d3749b24d4a68132e98e4c2a5f12e696a4b0a56129e94649ea4d125692248ca44120e8fe47aa3b11c68da468a32117e8b6456a291136892444a2010ee86e432a1710a684a420a0e105e82640ea0510168023fc9fc0fce7de3ea9f30f867ba3d89ea0f3e7963c69e10ef67723b51d84eb074f3a31cf4e6872b3911c64e2070737f1bd4dd86e336d1b44d926c035b9ab8d4a69c3499a28d04679338199ccbc655326190cc74631314187cc2c60d30217ecbe45e92f0175cb9c5c52de16ccb545a12cc163cb0c57d2ba15acac45592a8151ca7c535296148ca3451128413fc9ec4ed272136c9a44c926012dc95c4a524e124c91448223c91c08ce45e22a913088643a21890a083e41620690107f63f21f48f807ae3ce1e30ef47683ab1d10e647203871bf0dd46d83631ad0d4469033f19b0cb464831b1890c246002f71770b945b82d31650b045702af1530a7452828b14109e44e026712f095449824311d08c445021f10b08344081fb0f907a43c01d70e707143781b30d506843321900c385f82ea16d0b205702a614a0a104e426012708f045421810307d03c41d00df06b03341880bb05902a414009704702180fa075036018c0b4052024810006e02e012807002600a000c7663a11c78df46d63591a38cd464631117f8bb45b62c915b8a945262811378974496239114885c40a1f30f0873c37a1ab0cc861c2ea1630a884fc25a11b08483dc1ca0d306082bc13a08b03c819c0aa043018807c019ffaff47f5bf89fb2fd07e3bef9f6afac7d1be69f22f887bfbdd9edaf647adbd49e92f4079bbcb9e4af1c789bc2de04ef97783b9ddbced57663b0dd74eb2754ba81d2ee8e74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b5bc8ddb6e93725b80db76d73699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a62d2868fb459a1ad0467db3c99d2ce066bb33998ccbd65a32ad944c99648321d8fcc75636318d8b4c51624310186ec2e612b071826c0b6012fe57e0be75ef2f55798bc35dd2ec5750b9f5cb2e35708b7b5b92da56c0b575a72d15678b335952c85630b0f5832bf55e8aeb5712b655a0ac755f2ad5558aa354d2a45510a7f53b29b54c8a5b5292925480a375172895438a1350528053f09ef4f327753a89cb4e126e53629a84cfa65931a9844bda5c92d29604aba53928a93c499a4a9242918487a4191fa8f4475a3891b28d0463a2f916a8ac451a26912288843fa1d90da86442da14909284041ba0b904a81c409a0290027f83f79f98fba7d43e59f08f727b03d39e78f2a78c3c19de8ee27693b01d5ce9c74539e1ccce5472138c1c3ce0c6fd37a1bacdc46d93681b20d7e6b63569a90d366923449a04cf066f3331974ca864b32118e4c6062730f1854c186032fd17c4bd05df2eb1734b885bb2d916a4b405972c71614af85732b51584ab054f2a314f4a6852b2911464a2050727f13d49d84e326d13449904bf25b12b494849b249122490247823791988ba4542259108872430213907882a40c2018fe87e23e81ef8f5879a3c51de0ecc7543a11cc0e3c70c37d1ba0dac6c43591a80d1c67c3351960c8c6343111840bfc5ec2ed1720b6c5a42c91600adc55c2a514e0a4c51428113c09bc4cc25d12a092c484239118089c43c215106080c3f41f10f4077c3ac1cd0e206ec3641a90d0066031e1860be85d02d81630ad854829214109c04bc24c11d08a042c2040f9078039c1bc0d5066030c1740b1054027c12c08d04281f00e806b03101640a204801f80d805a02400d8048012000
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 8 0x1f1e1d1c1b8c491716736c4e45
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x8220781a058120380a017fdfd7f1fb7e9f87ddf67d5f47cdf27c1ef7b9ed7b1ea7a5e879de6795e3789e1781df779dd771db769d9761d7759d5751d3745d073dce735cc72dc9721c7719c5711c3709c1701bf6f9bd6f1ba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x84e128461083e0e8360c82e0a826007f9f97c5eb791d2729bb6711f
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x84e128461083e0e8360c82e0a825fd7f1fb7e9f97e1f77da087d6077d1f37c9f1819f07bdee7b5ec7adea815e97a1e7799e5811e478de2785e077e03779dd771db769d9761d7759d5751d3749d1741cf73a02735cc72dca725c871e01719c5711c3709c1701bf6f9bd6f1bb6e9b9801b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66dff66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811f7f91e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x34a0d53b067b9fd24df8be6043b0bc74f891c9e878ae16f4de6e158d9e9228dcff0d91dc96cd433133c1ff179de3b03b52b9990c227ebae2737b95f76253312083dfb73c3e676ebceb4c04e3f06beee385cbeef69d4f5c947a0b055bf0795d86cba5e9924844108b6d88bd5e2d742a750237cc0d6bb229557caac1569c48fa812d36653ab799e471d2dddf7015a305a957f3bcee8a6bc3f2019dc603b7cc925144c5eff7c70398b06ef590c728187c96e8b86b1409de3008c4f30782db160ce8711bf1d9149c5cefdb22a18d061ffe3a22134b7deb5c5f279fc37f8724326176b56abb04b3d85fe8e0844b2c566d3750904320049b8c35f2ed6da25328519e5073618f49ab2c962aa4ea43d20a6a32e9b5acc2bf8c95ee7b40cd082546bd9ce6f4133e0f8808f0311e3ea4b29a2e3381c3389d05a387b4823b41c464f765d360a468f280c667b84c7edcb26844091dced8ace6e97fd9954c884107f5d3119adc2f7af28941001cfcb961b31b65af57d9261f031f570c265b63b3e9faa47220fc26dd612fd74b7d1a95448bf203db2c6a4555679f54a791fe805b55954cace5d5dc54a76fd80767c0ea15dcdf2f9498effc00279190f5f7269551b1bc1e21c8ea2e1cbde3f1ea162729bc2f1b4543579c0a353ec2e43705a34a244aef7f45a7575c06d0ac6542887fcea894dae37cd8148c2810efe9cd0e995b6f1aced134fa19fb38a152eb25a351d6231147c146f30580b95c69148a34578c20da62d1ea8b4d02a13e8ef3831acc9a5d632cad5624d25eb043399b4fae66b99c94bf7bde00
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1359547e21097f3cdc8dd6931fade1f67e00e0e0c890663a22940be66389f117daf2fc3f80b0907450ed7135d90c15b2ad3fe2f6fefcdf1fe05412040987c34251873787ace8f1b75b7d46872d8bbe5d6d55fa85267d339247625077c3c5ccdb6631574af502651c833a1b4c7eafb004181b110b4704726697358fc05e6df58eaf2b7fb0d4e7b2784bedcacd63aa5368537944862d0b7e3ddace0a8d1a772c92c6a1f007cbb5d4df683257cb35233584b755fbbf4050807c4c311e12ca45d341dfe5fe04850462a1a9009e56309b0f1d9e770f69add165f1181bb5aeb955a54fe61298f44e08fd7939db0d1632ed59dde971f71e1eb72f7f92ceea369b1d366f1985bd5bec159a750e692d9145e11017b3adb8d5652fd67f7010343189bf5cec95f9f523cbdae7f0373aed1e531b82bbda2c355a951e71319346e19057d3bdc0d96730d68ad5125d10813b1acb855250fc67fb030443828138b8724429968ca703fa19229c54295348f419f912945027524873c1c4cc5a2b9285234200fc8c512e1ace47d4425122863d9b0ca5a2790fbde9fa8001e16108b070371f124a863351d5008cb4d7aa7449ecca4f1888c19f6ec72b699ec0f8f9bb7cce2eeb59c9df6cf4fa0cce3b0774b6d8aaf48a0cda571c8bbda019dc961ef171b356e99459d4be411986c29fef074b79a6c74d29560bc5cab946974927550b4f4f7ba7c4deecb4f98c8e1ee1edf175f91c1db6af3995c55faf76cb2d6a9f409ccba471486c09eee870b5996bf5c2c54c9b46214f46f301649c431a0b4441705f4bbbe8fa00
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x34e0f54b0e7fa1d34e78fe8053d0cc7cfc93cae8f8ee1f14e67a198f9f92395d1f1d95e297cf4341f3f2072ba3e3f2bc52f9e9143e7f40e5747bb6578a5f3d2287dff81cae8f76caf14c27a450fbff0395d1ef195e2f6cf48afa7fe072ba3d972bc5ed92bc7f4ffc0e0f54b0e578bd3edf8fe9ff81c1ea961cff17a7dbf1fd3ff0383d52c39fe4f4d39e3fa7fda707aa5873fd0e9a73c7f4029e8663e7e49e5747c770f8a733d0cc7cfc91cae8f8ecaf14be7a1a0f9f90395d1f1f95e297cf48a1f3fa072ba3ddb2bc52f9e9143effc0e5747bb6578a613d2287dff81cae8f78caf17b67a450fbff0395d1ecb95e2f6c948afa7fe0707a3d872bc5e9f6fc7f4ffc0e0f54b0e7f8bd3edf8fe9ff81c1ea961cfac3a69cf1fd3fed383d52c39fe874d39e3fa014f4331f3f24f2ba3e3b85c5399e8663e7e48e5747c76578a5f3d0cc7cfc81cae8f8ecaf14be7a450f9fd0395d1eed95e297cf48a1f7fe072ba3ddb2bc5309e9143effc0e5747bc6578bdb3d2287dff81cae8f65caf17b64a457d3ff0383d1ec395e2f4fb7e3fa7fe0707aa5872bc5e9f6fc7f4ffc0e0f54b0e7d61d34e78fe9ff69c1ea961cff43a69cf1fd00a7a198f9f92795d1f1dc2e29ccf4331f3f24f2ba3e3b2bc52f9e8663e7e40e5747c76578a5f3d2287cfc81cae8f76caf14be7a450fbff0395d1eed95e297cf48a1f7fe072ba3ddb2bc5ed9e9143effc0e5747b2e578bdb3d22be9ff81cae8f65caf17b7dbf1fd3ff0383d52c395e2f4fb7e3fa7fe0707aa5873fc5e9f6fc7f4ffc0e0f54b0e7f9bd34e78fe9ff
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x607017fbf5f6f97bbd5e6f177389c0de6e369b0d66ab71a3d06632990c76730980be5e2e970b75f2c960ae562ad64a652289409e4ea9130964a249208e46229108642209007e3e1e8f2803a1c8e06e361a8d27032188c05e2ed70b0562a148a04e2612ca7492710882499f91070371f0cc7638160ac6631178b042280e89444160a87436190bc342611078300209038140600ff7f3f5f8fb7d7cfe5f1f87bfddedf65b7d5e9f479fcde57578fc5e1f077fbdddaf76fb5d9ec75eb1d5ea74fa5d1e83579dcde672f95c9e471f8dc5e270f85c1e06ff7cc3de6ef75b9dc6df6cbbda6cf65b1d86bf5dadd66af55a9d469d59a55568f44a7d02973d9d5166d409fcc65d389b4d4572497c8255298dc6245208f47235188b45227048743215088341205007f3f1f6ed75ba5cee571b85bedd6db65aed569b41b6cd65b258ec561b057ebd5dae56eb559ac55ead55aa54da951a853e9d4da652e9549a451e8d45a250e8541614fe7d3d9e4ee75395d4de6d359a4ce6531984be5d2d964ae542f940b64d251548c5121900963c231146e341f0f0762d150d44c30178843c281309044200f0703419050502410070320408030100400f97c3ddecf57a3cde4f1783bddced763acd8e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad172af5ea9540a54c275228c48a1d2e913c9dd0e833e994c6712d9acca4d2596cae53260fc88371f8e44027178ac4e210586c2e130600
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x607017fbf5f6f97bbd5e6f177389c0de6ef21e0d66a3a1a3d06632990c76730980be5e2e970b67b2c960ae562a9d4a652289409e4ea9130964a249208e46229108642209007e3e1e8f2803a1c8e06e361a8d27032188c34c7cd70b057fd3bfec6626fc4a7492710882499f91070371f0cc7638160ac66311734c2a29f78944417fe87436190bc34261107837d209038140600ff7f3f5f8fb7d7cfe5f1f87bfddedf65b7d5e93979fcde57578fc5e1f077fbdddaf76fb5d9ec75eb1d5ea74fa5d1e81e79dcde672f95c9e471f8dc5e270f85c1e06ff7c67de6ef75b9dc6df6c54da6cf65b1d86bfebadd66af55a9d469d59a55568f44a7d02973d9d5166d409fcc65d389b4d4572497c8255298dc6245208f47235188b45227048743215088302fe5007f3f1f6ed75ba5cee571b85beddebb65aed569b41b6cd65b258ec561b057fb95dae56eb559eb55ead55aa54da951a853e9d4da652e9549a451e8d45a250e8541614fe7d3d9e4ee75395d4de6d359a4ce6531984be5d2d964ae542f940b64d251548c5121900963c231146e341f0f0762dfa0d44c30178843c2813090442073070ec19050518810070320408030100400f97c3ddecf57a3cde4f1783bddced763acd8e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd5e7b4da4d16833d9ccd6632d94c96431d8cc56230f7ac1602fd7cbd5e2ef6ab95c2dd6cb55a2cd64b1582bd5cad172acf4a9540a54c275228c48a12d7d93c9dd09dbf8994c6712d9acca4d2596cae53260fc88371f8e44027178ac4e210587c2e130600
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0xc500008000000000000000000000a00000000a0000000000000000000000000000000000000000000000000000000dd00001075014040000000000000000000000000000078200800000400000000000000400000000000000000000000000000000010000000000000000000000000000000000000d00000000000000000000000000d00000000000900000000058000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000200000000000000000000008000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000250120000210000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000c00000000000c00000000000000000000006c00000000000004d200001f380000000000000000000000000000000000001000000
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x3e7f2f8fc3dfeef6fb3d5e8f3f9bcbe3f1787c1dfef777b7daecf63afd5ea74fa5d1e873b9bcce5f2b93c8e3f1b8bc4e1f0b83c0dfefb79bbdd6e771b7db6d367b2d8ec05baed6eb357aad4ea34e231168f441f0f0773d9d0d66c3017cc65c281309047240fc8034198dc6024100703010060200e0bfdfdfe7eff5f9fc7dfedf5fa5daeb74b9dcae370b7faedb6cb5daad368f259acb64b1d8ac360ee57abb5cadd6bad58abd5aab54a9f3ea350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83bd9fcfa7b3c9dcea73b59bcda6b3499cca633097cba5b2c95cab4d28d249a4ba191e7e4320ce47b35998dc6b2d95ca64e2b9189e3f1d1087e2f1589c461b0b84c1c170380bfdfafb7cbddeaf378bbbe5f0f77b3d5e8f3793c5e0ef773b5d8ebb3ba5d0e773395c8e371385c0df6f375b8db6d365b0d76b549a8d369345a0cf6733598cb6532590c76331589406130580bf5f2f579385d2e570b75b2d568b3592c560af572b652ab93aa551245348948a38fa863b1c4f27633188ba6531144b44a22934943a1b0c85c2a130883c19110481c0a03007fbf9fafc7dbe8f87b3d1e4f0773b1d4e873391c4e06f373a8d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c460ac172a8582b538a54a271328848a04f884409c4da68381b4b8652a940b055229047a391a8c45a29120b43a190a844181502803f9f8fbe9d7e974187b757eb3166ab0d7682368bc5428128401c0a
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x6572993c9647218fc7637198bfeff3f7fafcfe3eff6c17d429f4f9fcbe37bf87bfddedf67afd573f4fa3cfe6f2db7c9e3f1787c1dfb377bbbdcedf6bb3d8ebf5babd4e9f4ba3d0e7f3aa9cde672f95c9e471e99c6e2f1387c209f037fbedeef377badccf4253bdb6d670119b6c76133d74c661abd54b6592b9569651a393497419f91486411f0847a3b1c8de5a33188bc5a2b1489c4a231087e2b1388c3e1b0b84c183f0380bfdfafb7c7fdeaf378bbddaeb74075cae370b7db81b6cb5daad368b3baacb64b1d8ac360afd7abb5cadd6ab358abd5aaad8a9d4aa350a7d3a9ad0a5d2a9348a3d1a8b44a1d0a83409fcf9833c5fcea72bc9baea6b345bcc96ab497cb962b05783252ac93aa9532491a994aa451a8942a04fa7a349c4da6932984ba592a9449a4a1d0d8642e15098441e0d058240e050180209fcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763ac16e97439dcce57238dc4e17037dbcdd6e36db4d90535dacd56a34da4d104b3d9ccd6632d94c96431d8cc56230d8444601097cbd1faec7ab95c0e96c381bacd6434198c95cad17aac5a2c5429c5228138984a2411888429d0f8783a1c0d82032180b8582a914823d1c8d4622d14894421d0c854220c0e81401fcfc7d3e1ecf4793c1dcec753a1cce471381bcdc6d361acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c450310f8241200147c041e0ec0639dc6dc6c35da6cf6431186bc5dadd60ac55a9d469f4c02d200745a1100033d9dce66c359acce632e00
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0x3ffffffffffffffdfe634c29804007fbf7f7dfbfffefefffd6b4c29804007fff7ffffbfffefefffd6b4c69802003fffbffffffffffffffeb5a634c0104000000
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000010000000005200000000000400004000048000010000000000040000000000100000000000000010000005000200000004000000000010000000000001000000000520000000000040000400004800000000000400014000008000010000000000000001000000500020000000400000000000000100000010102000000052000000000004000040000480000000000040001400000800000000000400010000108000050002000000040000000000000010000001010200000005200000000000400004000048000000000004000140000080000000000040001000010800005000200000004000000000000001000000101020000000520000000000000100400004002000000000400014000008000000000004000100001080000500020000000400000000000000004000010100080000052000000000000010040000400200000000040001400080840000000400000010000108000050002000000040000000000000000400001010008000005200000000000001000000000001054002000620000010000000000040000001000010800520000204000400000000001000000000a8550100800000052000005402a000400a80150009105400200062000001000000000004000000100001080052000020400040000000000100000000000400000000a81550008005402a000400a8015000910540020006200000100000000000400000010000108005200002040004000000000010000000000040000000000000000004001400000080001000000000004000000000010000000000040000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000001000000000520000000000400000400000000001000000000004000000000010000000000000001000000500020000000400000000001000000000000100000000052000000000004000040000480000000000040001400000800001000000000000000100000050002000000040000000000000010000001010200000005200000000000400004000048000000000004000140000080000000000040001000010800005000200000004000000000000001000000101020000000520000000000040000400004800000000000400014000008000000000004000100001080000500020000000400000000000000100000010102000000052000000000000010040000400200000000040001400000800000000000400010000108000050002000000040000000000000000400001010008000005200000000000001004000040020000000004000140000080000000000040001000010800005000200000004000000000000000040000101000800000520000000000000100000000000104000040422014000808400000004000000100001080052000020400a154000080054a80000400a8550100800000052000005402a000400a80150009105400200062000001000000000004000000100001080052000020400040000000000100000000000400000000a81550008005402a000400a8015000910540020006200000100000000000400000010000108005200002040004000000000010000000000040000000000000000001001400000020001000000000004000000000010000000000040000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000400000000001000000000004000000000010000000000000001000000500020000000400000000001000000000000100000000052000000000004000040000480000100000000000400000000001000000000000000100000050002000000040000000000100000000000010000000005200000000000400004000048000000000004000140000080000000000040001000010800005000200000004000000000000001000000101020000000520000000000040000400004800000000000400014000008000000000004000100001080000500020000000400000000000000100000010102000000052000000000000010040000400200000000040001400000800000000000400010000108000050002000000040000000000000000400001010008000005200000000000001004000040020000000004000140000080000000000040001000010800005000200000004000000000000000040000101000800000520000000000000100000000000104000040422014000808400000004000000100001080052000020400a154000080054a80000400a8550100800000052000005402a000400a801500091054002000620000010000000000040000001000010800520000204000400000000001000000000a8550100800000052000005402a000400a8015000910540020006200000100000000000400000010000108005200002040004000000000010000000000040000000000000000001001400000020001000000000004000000000010000000000040000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000000001000000000004000004000000000010000000000040000000000100000000000400000000001000000000004000000000010000000000040000000000100000000000400000400000000001000000000004000000000010000000000000001000000500020000000400000000001000000000000100000000052000000000004000040000480000100000000000400000000001000000000000000100000050002000000040000000000100000000000010000000005200000000000400004000048000000000004000140000080000100000000000000010000005000200000004000000000000001000000101020000000520000000000040000400004800000000000400014000008000000000004000100001080000500020000000400000000000000100000010102000000052000000000004000040000480000000000040001400000800000000000400010000108000050002000000040000000000000010000001010200000005200000000000001004000040020000000004000140000080000000000040001000010800005000200000004000000000000000040000101000800000520000000000000100000000000104000040422014000808400000004000000100001080052000020400a154000080054a80000400a8550100800000052000005402a000400a801500091054002000620000010000000000040000001000010800520000204000400000000001000000000a8550100800000052000005402a000400a80150009105400200062000001000000000004000000100001080052000020400040000000000100000000000400000000000000000010014000000200010000000000040000000000100000000000400000400000000001000000000004000000000010000000000040000000000000000004001400000080001000000000004000000000010000000000040000000000840000000008004001400280840056a8000040000000000006000081000002000000400000020001000542a020040002000000400000000801000000000204000100000008008000100008000080011052a0000040054a800004805402a000600542aa0004015400a00062042000020400
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 14 0xc40078ef23c18f063bc8eea3bc8f0e3bd00c40068efa3c08f063bc8eea3bc8f0e3bd00c40068efa3c08f063bc8ee63be8f0a3bd00b63c08ef63c08f063bd8eee3c08f0400400b63c08ef63c08f063bd8eee3c08f0400400b63c18ef63be8f0a3bc8ef23c08f0400400b63c18efa3bd8f0a3bc8eee3c18f0400400b63c18efa3bd8f063be8ee63c38f0000400b63c18ef63be8f023bf8eea3c28f0400300b63c18ef63be8efe3c08eee3c18f0400300b63c18eee3c18f023be8ef23be8f0c0030000000000000000063c48f100010000000000000000063c400000008f1000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f1000000023c40004000001000b000400000023c48f0e3c300063b9000000000000008f0c00200000028f0c000000000000023c4000400000063c40000000000000000000008f1000100000018f1000000023c4000400000000018f100000000000000000000000018f123c400040000000000
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 14 0x438014416509e438d12845b51b247dd0000000000000000000000000000000000000000000000000000000000000000000000000049062c179a5a1156e516134248b1116400000000000000000000000000000000000000830a1753f7620941c629e441a333466c000000000000000000000000000000000000000000000000000000000000000000000000024ec36053582874ff41af4c940d6493400088260f5853e1a9880e25d8ade3118dac0000000000000000000000000000000000000009e00c86e0d27825b80646c7d214242800076c600904d06242c5100553d59e57b540004d043d41f4cbd13f3d3cd5f2dbc97f1c0004d9412827d52c16e34094258522d6be4000
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x73ab9d1ce6e72738b9c1cdee6e736b9b1cd6e6a734b9a1ccee6663331958c8c636313185cbee5e72eb971cb6e5a72cb961caee5672ab951ca6e52728b941c9ee4e726b931c96e4a724b921c8ee46722b911c86e42720b901c7ee3e71eb8f1c76e3a71cb8e1c6ee3671ab8d1c66e32718b8c1c5ee2e716b8b1c56e2a714b8a1850c27712b891c46c236112889442a20410207d43aa1c50da869432c1760b3055828c136093045820c0f6073035818c0b6052829412809404201d00c6063029810c066024001ffcffc7fd3fe27e93f29f84fba7d93ea9f44f9a7c93e29f04f7a7b93da9ec4f5a7a93d29e84f3af957c89e44f1a7893c29e04efa7793ba9dc4eda7693b29d85eb2f557a8bd35e92f45b9edce6e6b731b96dca6e4b721b8edc66e2b711b86dc26e0b701b7edbe6deb6f1b76dba6dcb6e1b6edb66dab6d1b66db26d8b6c1b5edae6d6b6b1b56daa6d4aea5750ba75d32e95748ba35d12e857409a04cfa67933a99c3ce1e6cf347993cc1e5cf2c7953ca1e4cf247913c8263931a98c4c5a6293129884c3a61930a9844c19e0cf047813c01dfcefc77d3be1decef47793bc1ddceec7753ba1dccee47713b81dbcedc76d3b61dacad656a2b495a0ace5662b29590ac65622b09580abe55e2ae8d746b835b1ad0d646b01580ab85582aa1540a985486a034f1a70d3469834b1a50d246903471a30d146883431a10d0468033f29e94f0a7653a29c94e0a6e53639a1ccce647313981cbce5c72d3961cace547293941c9ce4c7253921c8ce447213901c7ce3c71d38e1c6ce3471938c1c5ce2c71538a1c4ca265122889440a1e50e2869430a1650a2849420a0e5062829410a0650228094009fe4fe27e9becdf46f937c1bdcdec6f537a1bccde46f13781bbcddc6ed3761bacdd46e93741b9d1ca8e4471a3891c28e046fa3791ba8dc46da3691b28d846ba3591aa8d4469a3491a26d13681b3cd9c6cd3661b2cd946c93641b1cd8c6c53621b0cd846c1360130097e4be25e92f09764ba25c8ae45702b715b0ad45682b31590ac45602af1570ab45582ab25492a094e4a62529a8cd448a044fa279538a9b54d2a65530a9754b2a55528a935492a45520a8f5472a35518a8b5452a25510c86642ba0dd04e8174041fa0fb07c83dc1e9cf4e7973c39ddcec1e90d786943401870b7057c2b211606a830c17608203680bc054028012804001c00a
def alpha (i : Fin 10) : ℕ := alphaCode i.val
def beta (j : Fin 511) : ℕ := betaCode j.val
def colour (e : Fin 10 × Fin 511) : Fin 4578 := Fin.ofNat 4578 (alpha e.1+beta e.2)
def pivotCell (g : Fin 4578) : Fin 10 × Fin 511 := finProdFinEquiv.symm (Fin.ofNat 5110 (pivotCode g.val))
def freeCell (d : Fin 532) : Fin 10 × Fin 511 := finProdFinEquiv.symm (Fin.ofNat 5110 (freeCode d.val))
private def opposite (d : Fin 532) : Fin 10 × Fin 511 := finProdFinEquiv.symm (Fin.ofNat 5110 (negativeCode d.val))
private def forward : Fin 4578 ⊕ Fin 532 → Fin 10 × Fin 511 := Sum.elim pivotCell freeCell
private def backward (e : Fin 10 × Fin 511) : Fin 4578 ⊕ Fin 532 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<4578 then .inl (Fin.ofNat 4578 i) else .inr (Fin.ofNat 532 (i-4578))
private abbrev pivotInversePred (i : Fin 4578) : Prop :=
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
private def pivotInverseUntil4550 : CriticalFifthIdentity.Read pivotInversePred 4550 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4480) 70 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotInverseUntil4578 : CriticalFifthIdentity.Read pivotInversePred 4578 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4550) 28 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 4578) : pivotInversePred i := pivotInverseUntil4578.holds i i.isLt
private abbrev freeInversePred (i : Fin 532) : Prop :=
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
private def freeInverseUntil532 : CriticalFifthIdentity.Read freeInversePred 532 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil512) 20 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem freeInverse (i : Fin 532) : freeInversePred i := freeInverseUntil532.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 4578 ⊕ Fin 532) ≃ (Fin 10 × Fin 511) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)
private abbrev pivotColourPred (i : Fin 4578) : Prop :=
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
private def pivotColourUntil4575 : CriticalFifthIdentity.Read pivotColourPred 4575 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4500) 75 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotColourUntil4578 : CriticalFifthIdentity.Read pivotColourPred 4578 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4575) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 4578) : pivotColourPred i := pivotColourUntil4578.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 4578) : colour (pos (.inl g))=g := pivotColour g
def norm (d : Fin 532) (l : Fin 13) : ZMod 9157 := B511Numbers.data.normal d l
def probe (l : Fin 13) : Fin 532 := Fin.ofNat 532 (probeCode l.val)
def ch (c : Fin 22) : Fin 532 := Fin.ofNat 532 (chordCode c.val)
def cycles (d : Fin 532) (c : Fin 22) : ZMod 9157 :=
  let v := cycleCode (d.val*22+c.val)
  if v=2 then -1 else (v : ZMod 9157)
def arm (i : Fin 10) (c : Fin 22) : ZMod 9157 := (armCode (c.val*10+i.val) : ZMod 9157)
def recov (c : Fin 22) (i : Fin 10) : ZMod 9157 := (recCode (c.val*10+i.val) : ZMod 9157)
private def tree (t : Fin 510) : Fin 532 := Fin.ofNat 532 (treeCode t.val)
private def forestForward : Fin 510 ⊕ Fin 22 → Fin 532 := Sum.elim tree ch
private def forestBack (e : Fin 532) : Fin 510 ⊕ Fin 22 :=
  let j := forestInverse e.val
  if j<510 then .inl (Fin.ofNat 510 j) else .inr (Fin.ofNat 22 (j-510))
private abbrev treeInversePred (i : Fin 510) : Prop :=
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
private def treeInverseUntil510 : CriticalFifthIdentity.Read treeInversePred 510 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil450) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 510) : treeInversePred i := treeInverseUntil510.holds i i.isLt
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
private def forest : (Fin 510 ⊕ Fin 22) ≃ Fin 532 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)
private def height (v : Fin 511) : ℕ := label v.val
private def stop (v : Fin 511) : ℕ := finish v.val
private def parent (v : Fin 511) : Fin 511 := Fin.ofNat 511 (parentCode v.val)
private def prev (v : Fin 511) : Fin 511 := Fin.ofNat 511 (prevCode v.val)
private def jumps (v : Fin 511) : ℕ := jumpCode v.val
private def child (t : Fin 510) : Fin 511 := Fin.ofNat 511 (childCode t.val)
private def down (t : Fin 510) : Bool := downCode t.val==1
private def head (d : Fin 532) : Fin 511 := (freeCell d).2
private def tail (d : Fin 532) : Fin 511 := (opposite d).2
private abbrev heightInvPred (v : Fin 511) : Prop :=
  Fin.ofNat 511 (dfsCode (height v))=v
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
private def heightInvUntil511 : CriticalFifthIdentity.Read heightInvPred 511 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil450) 61 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 511) : heightInvPred v := heightInvUntil511.holds v v.isLt
private abbrev childInvOkPred (t : Fin 510) : Prop :=
  Fin.ofNat 510 (childInv (child t).val)=t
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
private def childInvOkUntil510 : CriticalFifthIdentity.Read childInvOkPred 510 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil450) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 510) : childInvOkPred t := childInvOkUntil510.holds t t.isLt
private abbrev verticesPred (v : Fin 511) : Prop :=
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
private def verticesUntil511 : CriticalFifthIdentity.Read verticesPred 511 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil480) 31 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 511) : verticesPred v := verticesUntil511.holds v v.isLt
private abbrev edgesPred (t : Fin 510) : Prop :=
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
private def edgesUntil510 : CriticalFifthIdentity.Read edgesPred 510 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil480) 30 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 510) : edgesPred t := edgesUntil510.holds t t.isLt
private abbrev treeRowsPred (t : Fin 510) : Prop :=
  ∀ c : Fin 22, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 9157) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 9157) height stop child down t (tail (ch c)))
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
private def treeRowsUntil510 : CriticalFifthIdentity.Read treeRowsPred 510 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil504) 6 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 510) : treeRowsPred t := treeRowsUntil510.holds t t.isLt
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
private abbrev oppositeOkPred (d : Fin 532) : Prop :=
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
private def oppositeOkUntil532 : CriticalFifthIdentity.Read oppositeOkPred 532 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil480) 52 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 532) : oppositeOkPred d := oppositeOkUntil532.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 532 → ZMod 9157)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 9157)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 532) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 511 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 511 => Fin.ofNat 510 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 22, arm i c=CriticalFifthIdentity.fold 532 (fun k =>
    let d := Fin.ofNat 532 k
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
  ∀ j : Fin 22, (if c=j then (1:ZMod 9157) else 0)=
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
theorem chordEq (c j : Fin 22) : (if c=j then (1:ZMod 9157) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j
private abbrev normNumeralsPred (d : Fin 532) : Prop :=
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
private def normNumeralsUntil532 : CriticalFifthIdentity.Read normNumeralsPred 532 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil528) 4 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 532) : normNumeralsPred d := normNumeralsUntil532.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 532) (l : Fin 13) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 511 → ZMod 9157)
    (zero : ∀ g : Fin 4578,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 511) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 9157) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e
end B511Physical
namespace B511Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 511 → ZMod 9157)
    (zero : ∀ g : Fin 4578,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 13 → ZMod 9157,∀ d : Fin 532,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 9157) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col
end B511Physical

end

section

namespace B511Physical
open CriticalOrbitVerifier
def chart : Chart 9157 10 511 4578 13 532 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity
end B511Physical
namespace Friedland511
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
local instance : Fact (Nat.Prime 9157) := ⟨by norm_num⟩
private abbrev projectedColor (d : Fin 532) : Prop :=
  B511Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=4578) B511Physical.chart.α B511Physical.chart.β (B511Physical.chart.pos (.inr d))).val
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
private def colorThrough532 : CriticalFifthIdentity.Read projectedColor 532 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough512) 20 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private theorem colors (d : Fin 532) : projectedColor d := colorThrough532.holds d d.isLt
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,511,4466] 4578 :=
  B511Numbers.rank_from_chart B511Physical.chart colors (fun _ _ => rfl)
end Friedland511

end

end CaseTop511

namespace Friedland511

theorem rank : Arxiv.«0805.3777».IsGenericRank [10,511,4466] 4578 :=
  CaseTop511.Friedland511.rank

end Friedland511
