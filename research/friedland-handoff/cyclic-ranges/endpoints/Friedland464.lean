import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Complex generic rank of 10 by 464 by 4062 tensors

The first two factors use a cyclic orbit over the field of order 24943.
A spanning forest reduces the physical equations in 483 free matrix
cells to 11 independent normals. Leading-coefficient extraction proves
ordinary tangent injectivity for 43 successive marks. The explicit
short-packet inverse certificates give the necessary marked tangents,
and common specialization assembles them into a spanning witness at
the dimension-count ceiling 4157.
-/

namespace CaseTop464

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

namespace B464Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (oneAt flat flat_lt)
local instance : Fact (Nat.Prime 24943) := ⟨by norm_num⟩
private def normalWordsPage0 : Array ℕ := #[
  0x30b7616dc2db85bb0b7616ec2dc00000000000,
  0x8001000200040000000000000000000000,
  0x8002000400040000000000000000008001,
  0x30b70000000000000000000000000040000000,
  0x800000000000000616e,
  0x185b70b6e16e000000000010001000200030b70000,
  0x616e000000030b7616ec2dc00000000000,
  0x1000200040010002000200000000000]
private def normalWordsPage1 : Array ℕ := #[
  0xc2dd85bb0b7616e000000000000000,
  0x70b7616ec2dc00040008001,
  0x40008000c2dd85bb0b70000000185b8000616e,
  0x40008001000200040000001000000000008000,
  0x8001000200040000000000185b80000001,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x30b7616dc2db85b80000000000000030b7616e,
  0x40008001000200040008001000200000000000]
private def normalWordsPage2 : Array ℕ := #[
  0x30b7616ec2dd85b80000000000000000000000,
  0x8002000400000000000000000000000000,
  0x616ec2dd85b80000000000000030b70000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000]
private def normalWordsPage3 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x1000200000008001000200000000000,
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage4 : Array ℕ := #[
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200040008001000200000000000,
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000]
private def normalWordsPage5 : Array ℕ := #[
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage6 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x8001000385bb0b7616e,
  0x1000200040000000000000040008001,
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage7 : Array ℕ := #[
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x185bb0b70000000200040010001000200030b70000,
  0x40008001000000030b70000000000000008000]
private def normalWordsPage8 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage9 : Array ℕ := #[
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x30b7616ec2dd85bb0b7616ec2dc00000000000,
  0x200000000000]
private def normalWordsPage10 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x1000000000000000000000000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage11 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x1000200000008001000200000000000]
private def normalWordsPage12 : Array ℕ := #[
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x8002000400040000000000000000000000,
  0x30b7616dc2dc00000000000000000000000000]
private def normalWordsPage13 : Array ℕ := #[
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000,
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage14 : Array ℕ := #[
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x8001000385bb0b7616e,
  0x1000200040000000000000040008001]
private def normalWordsPage15 : Array ℕ := #[
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage16 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x185bb0b70000000200040010001000200030b70000,
  0x40008001000000030b70000000000000008000,
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage17 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage18 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage19 : Array ℕ := #[
  0x1000000000000000000000000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000]
private def normalWordsPage20 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x1000200000008001000200000000000,
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage21 : Array ℕ := #[
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x8002000400040000000000000000000000,
  0x30b7616dc2dc00000000000000000000000000,
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000]
private def normalWordsPage22 : Array ℕ := #[
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage23 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x8001000385bb0b7616e,
  0x1000200040000000000000040008001,
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage24 : Array ℕ := #[
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x185bb0b70000000200040010001000200030b70000,
  0x40008001000000030b70000000000000008000]
private def normalWordsPage25 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage26 : Array ℕ := #[
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000]
private def normalWordsPage27 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x1000000000000000000000000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage28 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x30b7616ec2dd85b80008001000200030b7616e]
private def normalWordsPage29 : Array ℕ := #[
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x8002000400040000000000000000000000,
  0x30b7616dc2dc00000000000000000000000000]
private def normalWordsPage30 : Array ℕ := #[
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000,
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage31 : Array ℕ := #[
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x8001000385bb0b7616e,
  0x1000200040000000000000040008001]
private def normalWordsPage32 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage33 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage34 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage35 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x1000200000008001000200000000000]
private def normalWordsPage36 : Array ℕ := #[
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200040008001000200000000000]
private def normalWordsPage37 : Array ℕ := #[
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000,
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage38 : Array ℕ := #[
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x8002000400040000000000000000000000,
  0x30b7616dc2dc00000000000000000000000000,
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000]
private def normalWordsPage39 : Array ℕ := #[
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage40 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x185bb0b70000000200040010001000200030b70000,
  0x40008001000000030b70000000000000008000,
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage41 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage42 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage43 : Array ℕ := #[
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000]
private def normalWordsPage44 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x1000200000008001000200000000000,
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage45 : Array ℕ := #[
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200040008001000200000000000,
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000]
private def normalWordsPage46 : Array ℕ := #[
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x800100000000000616e,
  0x1,
  0x8002000400040000000000000000000000,
  0x30b7616dc2dc00000000000000000000000000]
private def normalWordsPage47 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x8001000385bb0b7616e,
  0x1000200040000000000000040008001,
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage48 : Array ℕ := #[
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x185bb0b70000000200040010001000200030b70000,
  0x40008001000000030b70000000000000008000]
private def normalWordsPage49 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage50 : Array ℕ := #[
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000,
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x30b7616ec2dd85bb0b7616ec2dc00000000000,
  0x200000000000]
private def normalWordsPage51 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0xc2dd85b80000000000000030b70000,
  0x8001000200040000000000000000008000,
  0x40000000000000000000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage52 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x1000200000008001000200000000000]
private def normalWordsPage53 : Array ℕ := #[
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x8001000200040008001000185b80000000,
  0x30b7616ec2dd85b80000000000000040000000,
  0x30b7616ec2dc00000000000,
  0x200040008001000200000000000]
private def normalWordsPage54 : Array ℕ := #[
  0xc2dd85bb0b70000000000000000000,
  0x8000000000000000000,
  0x8001000385bb0b7616e,
  0x30b7616ec2dc00000000000000000040000000,
  0x8002000400070b7616ec2dc00000008001,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage55 : Array ℕ := #[
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x8001000385bb0b7616e,
  0x1000200040000000000000040008001]
private def normalWordsPage56 : Array ℕ := #[
  0x30b7616ec2dc00000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000,
  0x800100000000000616e,
  0x1,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage57 : Array ℕ := #[
  0x40008001000000000000001000000000000000,
  0x185bb0b7616ec2dd85b8000616e000000000000000,
  0x185bb0b70000000200040010001000200030b70000,
  0x40008001000000030b70000000000000008000,
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x40000000000000000000000000000000000000,
  0x185bb0b7616ec2dd85bb0b7616e000000000000000]
private def normalWordsPage58 : Array ℕ := #[
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000,
  0xc2dd85b80000000000000030b70000,
  0x8000,
  0x40008001000200040000000000000000000000,
  0x185bb0b70000000000000008001000200000000000]
private def normalWordsPage59 : Array ℕ := #[
  0x8000000000030b7616ec2dd85b80000000,
  0x40000000,
  0x30b7616ec2dd85bb0b7616ec2dc00000000000,
  0x200000000000,
  0x1000000000000000,
  0x8000000000000000000,
  0x40000000000000000000000,
  0x200000000000000000000000000]
private def normalWordsPage60 : Array ℕ := #[
  0x1000000000000000000000000000000,
  0x8000000000000000000000000000000000,
  0x40000000000000000000000000000000000000]
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55,normalWordsPage56,normalWordsPage57,normalWordsPage58,normalWordsPage59,normalWordsPage60]
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def annWordsPage0 : Array ℕ := #[
  0x8fdf74a345b2ad2af6d5b3d71a16a48468161cb150219506f5b2b83c6b118aba2d528189062a1d2316e698e203d5f326ca7ede14534729a6c2ee04735bb182514866e8e444002092ae8e938ead2eda74b13a3159e459a27848a2bca7311234791b34c1e366d84f42c6b4b748dd4ce97a8b8043823027517fb35069689102cca324658d260919ebb2a37f4cf49425dd54b8b78ffb5fa11453b82ca734117954c4b38a4d104ba91b5bed2438b5b040015166bf120fd2a00d982f4009e44e8a3f6e6497681c03b5dccf527bbcb7ea9f5260eca797fd59c9846ab24c8d0a06b2700f330a31bed748c2ad122e362b3393dd8fdd3d39bc2ee2e8f8381b77c3001928529d99fab5e709cc27395113a60c1d086b334510e2e6218a034e455be271b22c0e585e3e16642871ad0bd9c80544382b21192aac590aa21dca022958408f7a074168bd1ac520e043e7273cc10370360f09a9745418082c991276ca3768fe1db13021b0d08172f157eb1c874510135292350966a841646a3ee057555e49087c35942ab064cfa85c1619276262640b1d471961ac6b193b94954f3ca1b2ae80631513a8b8246ab37b0c6255925a923677ea14e189d8da0e1ab15b281fbc0c9ae6a233908ad3b9365a1eb8b791ca43bfc32666894bd704aacb718038bcf292703e971086d4a8389bba3601ab2908a9e06fab36c829511ac412a15a54cca072147113ad4514a570d783b3f019914f41f8cb7a40eb5a26c16474a48678542cad60b60be71aeed2cbf9e0fe12b981983ff60bd4745e77e3d7723f27da60a034e005b881c6277470212a6d6f110c28328f2c006af571a8493213bc80820dc37a345f4e1350d6f42e109de47e0e8c03e737eee0a25884bc0c84a7572474a662c1e153680f127228fe469988c445ecb13180448ca8d3ee535ace3ec29228ce32db2ad186c5eace986206e720a95cb4963dec13488157143dbb3aa20d050993b2b1746e28855cd436d93e0c6810f506024481e783cb0e0c61381ab2f88cd5f41b6897c302e8440e94c67ad40535c2d48b50dfa7e29e112c4512f142eb5351c5cc3819753d0d1ee40c4e8a743057c32b4fe08315836ca74ecaa1922d672994fc61af582c6b3e969c7740bee148e299a75dda8c0a3f5410f022f450820af85d3ec1b90cc0bdc12114eea648c77dab80d9d1a362a5684d2d1f84e586ac9ae6223e911825c0f7f017a1beaba20aa1d105a2be13f92d38b1013dc6ed262e8462,
  0x400022c19fdf1fcc509ad94381f2956ede124323f380f55113ecb971705cc8e41cc722ecf4d6569a2223647333dfe54b71a3c8c78499b568d205ec9aa2063aa6370d1b28d519392ad3e2ffe16816e045c0e744224bda47c17148e44dc592588e94d30b31344467c4b8a818b57823654b31f3a094261a290cefea06e64f4b6e42fef22a5116c82594abb38012c1294ac1e1add50e33d62ed0ba1b392a68f899ea5785d5cb60d025b4d3542536353542fae6cfedd26e17b25caf9e27d2b951a122e64c771c530bc489f699bcee1b357521af0d101f08a77e0e49904ab1d379e2049a0b4a55f329bb431a433cece2f4cf317097bb0bb3166c5ab03b2b82ccb2eb18e4c0952350786e8e2be785a7efc983badec12c66251252dbbd686869ac490ed92159070a3e6c1034b5dca8a94fc95b85118b434cf6f3f6b30100ef66ff2197766a0c84826489eafbf4c460f1ab3ea7b74839e6cd6fd54e2fa756abdc6b5c24673e5d08b3875cb28ec99c11510ad4be526c8372b4f9d603d0429bcba92c9e9c2a24779485933097e6225e94694d24f7e900075dd493ec44cb662b547e0ccd54d68147a68f1094608e911a600c86aaf41780b397cd1e87f82e358241685b243081642b24af56b99ee9207d062bbef5ee65d65a528d2a1da6cd7a853423f6122d8bce8b546874e646685b34f58022983569d745a444b8ed1e5efd14c4d2b0f66cbac83c419f28b0c8316664eff6a7cd8bcc596c7a454d6b7c45b4774c9dae4eb68fbf4aaf7425959f7c204a02613833527a190350f91a7ae36a133ef0022ffe4f3771cf033d43102e89d38607e0053bfaba484603f5c2a686a580dc2f2b9986338ea4eb7aea60285d90ce012031e648567f1055781e3513d57941658e1b3f4dab9be95311486f83690878b5c12cf4de63956bd98687abe2368794251cbdebd576ca044e02e9b8bd642cbd13c8f79bd5163871ba4246423f1ac2842a814a9112514b8ae7bb15008ec07f75e43a4e81c1038f104996fb586c4745b4b8637791abf614d6cb386a5b549068bca3339bb859afb83fb435bea91140e443a7bc54f0236447195b534b6257f853d347e2f10600afdfba6c40913fabf8ba808bde6732214ca398bce8dd388ec379e1f0aac1b9cb1cf4504df5c8e9c3af61e30d3fa06cb3c02b2a910974f52faf821e8639f243b70fee6883fdd1cea4cae83ad7e36cb1652e6e6b7dd319f4e9186148d591406936ae01c94842e9c98caba875,
  0x200000001f8a4a132a8d8c58120464c4bace1c23fe59caf488a2ed14f27e6f55de1c350c15ef52f4b08c012187056e4fb949be98d24626ce8d9775c528b2e0bcb39a26a406cade38bf9b90b252148b81d61e755d3208e1fd9a2b2c671f7221925122fdfd28b2cd3b8326529eb287e5b88eb7ee07fbd2291d42b96ec28c61b91c883d0fbc20754d54a6cd6b4d472e2a0c5828c03bc83a4fe0dfee8ba11526906a079492c645a7819c58587e61ab560651f2ca044a975d53f9c9c967dd6465b1e5ac622693fa95904c6133e44aa44bbd688222b78e2d130e705acea7c18c105179864bac60733ca3c1e83b169d98cd53e9d0f0d78e39a157845f0c6a5905e4c1af300deed7ce494aa2ecbfe21d1226e292d53b97221a472a8a2ca2de936e234e0e001bf52662176185755660d7066ae8053ae56a62ab366175d4b68ca684ceff486a2456ad76ed4b23808254e10cefc6afc19a03d85cd2832bda08f42a06c5b7996b430d687ac185b849cae8ac2e6d4c0a50bab27b7914056fbe61fac664b504841ec1fbfc1437088f2225b69d7d2d7a8a0eb129b07854ce155d3b951ca8801699bab4d8a7ef2dc16ac0deaa18fc6e63eb51d63c921e8f09ca298a8af44597d560f6c1368b6b3fb1942588f27a30a257095f6718292d3eb0a5ca20ed649cba8269371a8671b4002a8a5fbe8a65bbc14088e997cdc547428b84bca1b8dc2a06e0058a3dd3257f933e3ea1ecc4e7e90fd7adca3a1018fb116040d5bf769da9b412573faa83f76e9ddbd0da5a31f4a4e0409b413f78878dbd297485e723946155baa55cb177cc00744a57f636a79a6918362e167239feeaeab3cb4e1e8ade017609b887010ec97f38998711c53a2c7aa5a23b0805d54b85edae9484cd8fb8025ce7cebf101368a7867863ba560f6994d346f3ab62d208c39c52f4a52a823b4ce18214e5398d50efc7ffa327898a8e3a845a4984490fffc2ddab5a00a658568c288ee3d460e127969c7c99be2b5d76a3b1782df69a41291881aa9498f5fdb30612d7978628014c065ed325e1cd74f021d240402ebc976f486951667c2bc36616abd1c6a1001c6296e3457de9eda086a04cd0409e95908c04e20a827967130cf8b09545e28d6121a5054c7ce340af2f1f14b44b88ad7958be2bfd9091ec7e2130bc2eb182dbe86e701f13cf56a7977ca5b48a6cf48cd4b29e55e82c9a608bc26525ee268da8306d04a394231daead34806a66f478d499662e69fb2726dbde,
  0x1000000000001fc74142c09214d999d1f3b4704557dc392f2115f80fe3c5da6e01ca1187ba8a180e9f2c83fd033727ef3d8f449949b533571aedb04cfa73f4fca94e1261bef6f6c2f64c3b07b9b69145572443a2af6ae412b10009b5d7a7876b56841dec17d25040e4262d86510e19063f50a757f5d4293bd2e120e1064350b27b51447849b95ca72524f8afa42c4e7046bf98080a22b8d9911dd821c50e8382d5eac1bc4ea57d181e09fc539b91d4abbcc953c89656350f40e2029a02887e328d11509ba161b48a50960b34ea8a79e8f33d8a3b8665db4ecf89a384c552221167e2a50058028fdd6c5da449222b9b2fc11dafc70623be245bf6ba7def541fb598264d287a9998699082a549c038904d404f41e414237ecf0ebd7ff1839c200e5970291f5d24b62f7ee3f26c296413c7e2e8bd887750aa20938d9b694527a1e97756b8adc5854cfb5cd220be63232f8d1dcf811834f42e9182f49b178f99e980a9256a2c691dfd0e0841d2abcc2027f512af047c0bdc3411bae6b82c04a8753c1a5202e9a2a5618ce2575987a1d789cabae69f1906e8260c1d8eb6ad6ab8b0a02a4dc32592867226ef2411eb6f7cd375857afab8daa89a9c0d34758ad10e0c553a254905e6cd4acd2132b8550cd8bf01a040330faa6f6b03a532ec971f00ecb267c4d248ce4c96b71624102da68c78429b2d824232158b14f8712a0a00c63b72b1dcacb1967c9cf09a763fb40861126ecbe29e07e8552b2666e6b0ca342fd4d0803725ddc0ee4578089d95029741584534a6894781653c20a56d1ac20cdda26b1cdb7f62663849ba2b14ded62716429a5f954e2b5271280db2bd816ccddf2550be3895c299a850eadecba2478917b841faecde1fb0442b4003c44e845028273c3c76d7a5e763aba890d0965d3609646440a76c0da634e244d0fec9546af41c99d73bd31986e5f4a4275f9e8f355e2d464c74e788375e104e264c1b9af1357835d3f8cba6aa029e4b6a888d1d52412e02253314aea6d651086a19548305d9b36a0bafe66d6e220cb01d5491354dee4a7e746b429b1b022a60f239dd6da34342521e983ba7076a36c5cda53dc270bde5e450c851d8a291386afe7602a1df429183b737294dbd011e08f85806991243d5268ec57cb96b21b000923971aa21c29b96f794bd0d12935d62e4ad04865a66cd4bb24c89387c75b63523c85c6e71d0002511230278d16fc61e6c85ce3192af6a647bd0e82cf2853e8817905caba7,
  0x800000000000000425a66080a65e8cab9c9eb6595c18735ec6a0aadec74abd87afc8447c0ea16d937bf1e026fa46168b24396891ca739b5ba885ea479361a487240c3523aaa22c8b632c6a120fb2935dcd5c2176702dd676f0ac8b9f8f105f9437d85876aca5df64472f372f76426252da0c94206201e9a1aaad5746a4811b8d9a4b310b509c5f25f8633949c551a2ab5bbb55edc7e65b6f0f682224dfdb1b62dbc9fdc9e8995496b25b10f285c862f9f7a3c9e792a696f438d5af8b8331bcc745d5920b828142fca501aa26867928df6cdbbc95b0f2f676ac95ae98ade11de1081dfb96e0ab6c9d5ac15976e27e8c4452e372501f3d30d954952d0e811fb6299b9dc2662ebc312a569f06aa1363082082f16cb643cb2f176b95c45d5e4e67332d0244bc35c9531c674f5d240aae78d00c917a88c6117708b9cc2a1502128d29070269796ad4b3936146d084a04ec930ac2039a57969708aeb51d58928a3218b98a0bbe4d4ea2dac1311b096166e64e949d635ac21ddc308e5c11349ee092b420bbe6f1aa76810f23ac2d775ea2bfcda36a8df5a97b33f4824d5a1f2380e9a04ab754f32cc9a35002b6ce0b44923af68e2e3108c19495046d53e4604a172ed5a52d203f8091eca9659aae9daafd5948bdd107553d0c0ddc71d9281bec5f495abcd6335062b58458d6a298329b90f28c52b716313102c2da8864b058ae5f5384c46963aa86e2c61d2788a62a75a16835c923f00af1d300810b1cd16364029c218f42dd91c0c08d2351aef1abbf6304144e2a9029476818982adfb60d2b258a8e63054f9599516d120c1abf68c743c0cad919a560ca6b056195571391f44c4d35a1e3478655eac3e987e130ae720fdddc3ea62e58b099922df347cfcbd94fdd6262e129655645e77006a4e7531eb450505a3ce1e30120f2b952c6c3d215a393428cf284b247f79d5143440d41eb92d322e9ae5cf5a84beb0ed94a826babe16306b48276ac0087fbef92a51a6ad72160b4d34268efa67a0b63500253ecee32c7f854fb200d6744370340b1697de15a13f31b2904674ca9913868be3afec0041243c5a86520f801b22ca01010915080987b03ccd86c1f9910cf3a829ebcfb4039c490d318a9dbc1aaf4fd12814809646b5ddda75b407aaa89c62a74c270fe32c4da401d27ba030e8a830a98a4d830a1c5e787fbba4867a62c5ba5c306c8e68484ce7395549d7a3c0d7a1b72e7a59ec29059468d2d0eb78339b3ed6c005dd6aa95,
  0x400000000000000000005be6d00710a4a4236570bcaa5d22a112075248e80c7a1920077ee0691fca4ee366e1d989a5cbe10985609879bcb0ab4d35b881403e1a35aa35e495f9b99501ec6d25df57354410b7c29cb17ee3fbe8e1d8c24ccf03b6be852e8a56548965dae264daccbf7f1708ad33a5aaa9819d42b217d562ce1da6eded6ab19b34f784fc91fd242af851f0c4354aee54fe0fe122b2a9ff57da0301bd152bd2d729670716bca2ef4530d40915aa32658e072b7cbfd72a5181e20ce886a4bc6ac052905cda9a74d1931f1a0e2c29dce39af090ac479df63542f0dae6525377045e9317428e56a55e88a1af8a300c0bffa3f03ca9584a3794cd0751a3fe3a41b51c67d1f01a582171f5cd9319bc4da83238e4d400b307794299629f9ee22c2c8e12a6e05905be6124e6b1cb53718636a301e0a7b6eec2f02a7db79272d74970817198d7f64447d2109b44bc6e9cb29fb00be0c6375dd16aa952a7a8dc9089640092bc066c1bdf526c79d037ade9b429c66fd0b8a33a17154e5778163e5380470734e624c709acb7d2c9b9cae58cc4ebb36384f73cca004b0a3824f82b33e74750e06cd90aafdc4da59f61865c08a9ecd367999f1e18983128034692fa4d6582f0548b9fce037c006a8e80fec4e390ab1068614883d04a9c09452faf0b5365af76620725d2b53c25a1c163535b4314608f0e829cda7bcdd93fb3b424ba95833003638c7161fc353565269b33231d2002391dff35e7a6de110c991d08a52b52d33d8d291e71a686c741b388ca393c86c92a80a18a7754f8659e0b3b4668e14e8ed5b1e09fef57127a1cff4b6321b923626f365e4a11aeb6227914923f906a18e7f86930ecaf4c219144ef1c4182cda25741cb6265215ef6b0b05f88ed9928652be8a40c8c2f76abd422b4b344de793bd30a10b043fbbe5ea95074336f9be26cf21e15b1d5216e13f6fa94998700c8211aa346d52b6f35b703c3841555d5e4e2ef1a1342d57d2a3145e123d2122365acb921be72734da435b376267578e5898cf39e96ad2420b8dca2ce06b69323d05b6c805e9aaa797b1695aaa4e2bddc794570b47dbc4060e029506feeef14710e774be709a073888fd46259323722ae9ed2f66a74fe10ccc74c5fe8d0b42f1b082cb75adfc7e8cf2e1f414d9f736ec76e8b5939403873fd4492323b11f33654ca19b3272850028d798cf67d562bfca25ae9e4f8d01cd75c1e4c6996619c6df1ae767b0b240c8abf05457644bd51d8aed,
  0x2000000000000000000000010939b8acd5eb823d4d0d6038d99f1b4dd85b496e816320ea6398a9bd3a9a623251a2725f2c28f79687168d41a2372a4ccd2a13dd2646305ec5c5d0fc2392750c5fc50c51be0a7f835eddaa93801d23fc29015790b721676682c92e07a5877d971d4bd96fb83f0618ab9dc8cf914229c293eb535376ee1a095a315aa7b0c02cbd576c10e7d5f67b8cd05221d54da9478b652f24e15233314bb9800288b6964eb8a34e45f49c9629dac38829b4aa94bcae682c57c42639dec737d612bce860288d7dca3cc40469abbedb32809b0a50b240f223d41624781c077b88b86586b591091ca54533ef2269b13f72726b47d6a2259af34c23a0f0305ad473385d914df53f9230d7309c3f0b748ec8d77ddfe4ed02ede7f4edfd510cbb7f2e762893f4d0e28e6b0c3cc11b7ae00d3437f3701c0b2dd14f321815a15a79d095019744ed40f1cb52899887c6d9d6b56424a0a8f3c38400292242661126fc20985b108493642d90ac3e446f109abd84a6e2898a9b2647f7ac6efdec44b57e62b372a38406cc455196f29132648bc96c1854a28eae6f25ced4fcd0e9d2da2f655666a1baf34f5b75cab34bc19bb246d58f09cb62589ee34c2ce13fb1b1d18088651b5ab362931a5b3d3ab636f3dc40b5b8b34296707ecb91d842084a882f81c7c55a623d553070a7324d0a998228389ab6ea3e985c51967076291b8dac49026f66a25060c5004263b4b85b4d4766c0aabf5444c8ea3529631d9dbc49f17b6a1bb0d2558f69350b74c811509d0d2371cee7b058a784034880e8b856b15960799f9a2c419f0f86a9853f2ab2fc421dcfb350b8c38cd84e2a3e385170c8c9372cbc647ec33586bd50df32d52bd402b15d69bec1f286fa31462e01124042f27b484108531e1109f259e7550a9c00037018c4a4d878bc6a7cdf2daa365c66e886e1fb5b79b49264193b88d3ca1da7a6660627444514587c326ef88101f55e0fd981d6dfd69c8f20de55c3b7da9c713cc66718c8c14319f8168bbed9c632b46ca0c83190550d951c6cd87afa72a7a43f500f0b7a26387d0c6a664ab17dce9a22944cc85be9c56d0409806568c1761f401b74f782270aaa94c531daa6cf129072d6f9b40a4d234768b3a183aa9a5eb47555fea47185a91a8dc754ca310251d67aa9875e03d1498a343008b22347b360ea6459ea78d7e6ac6b954ba20d0c76bea9ed5577ab031b63f02c3b8e736ceab369c7d9a22b0a094c1cee7fc3847816d26d2,
  0x1000000000000000000000000005fae40ec943cb7a19993c84f27513203845002e30afc89251b73f13521dfd1492ed6af16fe0313e9fa16380834c8fb40023c1c9181562534a4f68f0041744a7d5463030ac682edee86e1e84cdc82bb48f5e58b786a9741dd4636d1298f08c2ae55735159e0b5486a20b41d5a8761a273b8e81bc86e53011f523cbac81cb46fc5932b5516d6144411b4b1a42fd43938d715414bc4dde2a5d704db4d815eea7b8351d0435b82b9d1354863042335a2884476661eeabdd8650363417dd81e134085f5eb2424645ece2ba456b172d1864c9fe169556420de2b3092f8aeeaf00b07b03c0cb840c933e9e8fae2e266ceac1de5176c22656e30c1e41a2bb05208d8c69aa35ecb779f05408847be60e57041a03c9b7e674abdd39e02c929cd48e8d701c16702ad611a0a96d9c01e431cd68c9099665d7adba76523c73b025d51c1b38f58c019dd1b169a2932dad5832ec10120fec40c2623f829dd8f112141367c025654a46c9776c79c00fdd745283e31e5f2f1f0e7fac90ada01124b23653600b32dcf6b052a6f98dd1369c28c4e29322440cbed68250b4bb04a14fb5a7544faf0db7909b24437550cb606d5a4ca5c830288321a412b949406eb1346bb431fe73753800a2b4d517ebcdf000a914819024650dbf4b576bb301d923a34ecfaa9f3f7dc4e87c8bab529fa862c6a30ed0035c51d576e78be354e28a236b48e33eb63993281187053026063fadc2ab715d9c7cbd7089b5e162765d181da7753c59b36526297686dd2390353f576ec267205510fc2f681f430aceaa5765e2dbe045e4b1d0c355dfc2e87dcee10d5744354ac0753b5c03c2af7af26a74ee6ba645954f41ab8215643a3767919d5baa8410848c638caaf86b3e9c75e5b56e809c85d7c3e70a25211b1bf68f1a5d6871804acab24f6bb943677ef00891121ae18360a781c230fc67f62e4d8e9af1c0c01fa2c81f5dfa84482778b3663984e223c11d813e3d3d51e20a07db8e217e195f15535d52522481d37fcc02c1446a24b05b446942ecc445fa262f4eba2be8c2d34c4f8239fa54ba81776b7ea56d2df85ad96060da4a21baa552fc8a78415d97a8b5a5acd077194d27890c52a901a49ece30dc7ddd768e63dfa7332f6f89b5783618c324c1470107d8715512984e30d1c46c3266cdd70cc2d560b3547ae02621d8c9d910a759d1c7826b7dc81fee1f69893328f67f891eaf44c0e344269bd08240cca16157b9cd1f04b89202fa31ef5]
private def annWordsPage1 : Array ℕ := #[
  0x8000000000000000000000000000005ae53312254666d1619365d4915583210584893f0cf68dc467c28cf2af0a1e5199db374902b0b139e8176ce0f3d508917f076c57a1b8e81baa256e8da9bc45a40d88d56de590564d856e209bb14ad41b3670532c513e0a09d7e9027761502f10c308aaa51605ae85ba075f65e89888a86d4fd110cd6f6270804929e918102fd4d2183a821807ae97eb7392ebea1cdb5fc0d5081fe1be38b4b88688fe405b67b8e916c25c44dbd2af1c0ff865dab101c2408adfd63a1216d6b121cb4d4bea862c79999ec35f225cc369a17d425a8b64ab0d4692e0425006760dfcd711b76b4da956060641ac5384bbb144c0b4f01f1bf4a54262fc6fb43a2ae479482ee5d8f9c8f803e8355a23b538943ec20b0203b73e028cda64d96c7be8f1a558ce394903bbf02c4a4368eb5968e93987990f85b396c4f9829be8730593e86491169cbfacfd74610b5b965949a113358c1874ec14e6e612d3819023d9150b1c5c675d6a71ae2a2b08b0f20f5b6e44ba649c560d43f3045023a9248bee806395a667b91c24a123836fe6edb359b87e3f3c481221a374abf34643af109e5c6d82de4f7307f91dc5a068cc8cb47252b8c0706394486684d7d03ea3a6b082a399a07d29bbba8fad1e0d28c2a74eb7960c33a9d019b02887e85f93c12c9b58559da555dd31ba098785223f6362d263f1f209e98befc7c703a17791540ac955e2e024940b0a93d541bb1a1a8c851358148d91b661ac11e5be2ef5e6d5bc41f7f672a6caad5b8c4ade9d9d85611fe0daf5d1c0e959da3d9950a10c0858f056a0bc2c26d8e5224347edab52eb74b4d3d84925333b49fcb5e29b0006ea00084687f612b81f20e050374c2b893a84a1aef24bb45bb618e914503ce62db1e022b8345667e76a48f68ae604a909122b699830171e6a09d9524cbc0b28ac9e48024a3570124492dc446270c5f193218c4cb7ee199601793f78e757984936800869f5806c4c2c9efbd730194fc2cf3e9bde6b00e83d13a10bb22b064b32710c1407dcc1dc4e35d095b702d08bb66d881682a1bd4a61ed0c8e84cf5df752614e70b079d6cafa012dd22086537f241cfa369d604c0d225524d95be791293db1cd400ba70a80645d33840ca9f938523fe2cf6047a04111581ff33cd942f0b5c42843d686b65f40bc58a2d65e78afac2254d9d84111cb3ea053f2c145b003d896b6ad139d2da4894632dd41fe15f0d3055718a011d47783f090593a0af7445fe136ca8e2993,
  0x40000000000000000000000000000000004bf1bc41181e44d819a0bd6c9d8051be3b547e8fa0ffc8f144866c718e11aa462b86f8be927cb306b944f36cd43879adf53b4b09b07b03274ed304545575784215dd8ed249d6c404238dde58cf4b72aa6d4f543e89c1638623dd93af6bc6ebc4e0d20ff3e760236dab4cb07600ea09a32a591b4243241fa102dabb1ce16831c2b477e128164479d2eea30ec84558b28c31fd8e0f01a42d8e499b45ad0dcdc601beaede17e81993192e18bce732530b77379049b4ce4aa9f8ac7ce6e14d823926deae638c0346a236ba62395fc77e05d7287e0e3eb1a175ee21c43c21c16e73e5cfc4193f856e6d03dc77c25c97c49a0a0ddd2b39443eddda6fd103948f154da95a022e8d85a3f0e3c1f5b0e685eb81e56a790e700feaba3010554a2d62a42786772c3d1e28961072c71ce9fbe1145ba45e5cdfad9868ede6e0673edddc7d316198dd83f735bf651ecab22b5a4898d645212164467595e5a998e0716338ac69368273895ad32252c72fdd9d0b81fc173a2fa048d3aaa98e139f528c85c18d2890c716a959e1614880362e6aad8b61881a7aa6cb886821932460f286a252530043d6e3ef0314ce04becce0f9aa9ae4cb5426060f5b0bbd78634251524ca50aad92ccf94cf34c0956fa060ce60adb55ac653bbd2970e88f3cec629ad5b861f684e5822723070e281c8c53521acf3fc1d61b102efcef86bc6d2426394f38573ad791115036c154a1c6e494edf1d3e100b42a6e3ded3c0d1044766096a242cecb813d440df82d8e09c7178f86efde1a5ccaaa01b14cb52ae5cdc8103c13731c26ec3ab5219b16d52e0daec337c54b551e1adacbea1497622281962aaa02f10abeb3dad3454b6e108a01a32287a935ec8273e9f67e348d52e729d59b417c3aa20a2298e6b2de8b169af7085e0d36c7a5f702ff6fe229c6d0788fe41d3a15d2a973689348ad95141002cea4c1dd4af7c14215f150a0c70805265859ec825d02ad2087a36a01c9374ce0812a9201572c927b59c091a75c4ebdd0c52ab91b58f3be5dc5b7cf96cac219436b79f89b356712225f03126c2c9ab53387990e6501a1439e771c4113454bba4627834c55e38f006614fe0fb4642bef54d385b6e923368b40855828dd1a8db420931c88d118b12e477830535580409b114c401dc96e5895841e35a3c0616d36f5252395850b9a7601f05c79c9d82595a988a75205997b3a6f0ab1f7b232e1c861c2478082c0ced8406c35840f109b83212b]
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0,annWordsPage1]
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def nodeAt (i : ℕ) : ℕ := CriticalCyclicPacked.digitB 15 0xd6edf44cd18b80408a9511a1c55886700e6e343f534464f3dbca8dd1bc0ed0dc83f0d588bc1125467d97ef366c5639f5653cd56c61dd5a41c4b4ba8014feca7c999579f321af2291e3991b085d21b41f258401a2266f84224f570902178af841a36a32ab3fa35e327ee82c55d8cd63fb304edb26bc465d32204915da1c71dbd5a1a76fcef41bcb7189a5d9920966b69221dec5b74bb47da5b7a5a6317dc7dc006533987f575cc58fb44cf4ae3019da1fddc8690d255116f37421f8ad3aa08da572890d5d28bc650400c2af7e0095977137a8972c424b69146655d4d2b6592c683caba06598a5e80a95fa64e75d0a26dd11b9925037176300ce93a101cf8078cba5ad9d2ae2e489c2256417c433c13ba2e6a219d5f1a6bede410fe0bd146b50031152c5300a93408b065f5c4862da5172e2c04d631bd1b9179a751e4d76559d8d359a45480b8050f7baae20e8fb8a2cf40443d8af942b1156dd23cd7dbdbbbbd7ca829e17ab9e9437475a7f034f323f64079e1b56e3364a6f4c1e31bbf0ad66ceef1c3ecd4a7d4cda335970d481a8cddf47258d553aceb7005c43f149ea4d2bc3141502383e7cd67d42052dec2493cfafc01058a95877b1a17029f78fc451dfe24b0872f641cb54411fa9f113eb4396132e4571fa5a4a07eef1feebcc2e5d1a0284bc3f098251a0ea9beafd9abc79a20444f922e038a3e7b7613bd6c761df5642c8fe1080732df3822138863835430450bd4c810456f8075a15c62631070a1c7bfc1704e2e3a72711cd14513a0e184327f6958080256947a934454ce6585be1aac20ec714efbad907138060baab19ebf117688d35a16024eeb396972aafa50e6c73a40ca4695e4667d26a1dd58547e2fee9faa81910fb171cc2952675730e2c2e6d2add3870764856e804c686d3fa106714ba793c4f818a848b7694d68bef13c512978e6ca1039aad39b84754034612152f72a594056a75d56de67d46ecc9e2b6ca4fca6880eb878d78212e335b60596f33bdea39498925183c9151de36b86530aa92cb67d49af5b3ce651b4fb926fd456f02fa43bec0a901705f60c1d8658c80e599b38c069205f291909d0381b6cb5b3cfa7036270c7e13b55ff4828a96727ff01c562629e3001e5c800318679ac14aaee486b031a986671b3cc047b5dee9d423f659a2c19f5c28fb6ace1991636a074a55eddf066f365c4655936ce809115a4784d7dc2a9337e692904d870527ea1e5fc970a83733848efde098ebf1bb565fbed5a417679406f99fe i
private def packPowers (node : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packPowers node n (x*node%24943)) <<< 15)
def data : Basis 24943 4157 11 483 43 10 where
  bits := 15
  lane := 54
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x4a991dbd7a7e4840d5298a87e91ba6ddbb246c871d1c5a9a94d6c886471e5b9105e93cd915d914a806c89fcbb0311510c2680ceaa8812987e601d1b2375c56fcb96ac833b3e5d3239b8ac54047480b45000a2d0b5732ef119d65aa067504d2b567cbf1f9115044db26ddb7183f1ef9765a9d6a5ba545a945413b2388197af3ec5fcb8e12a168ed59943fb238cc26540040e2eedf2e233b4b5410335a934a7591ca206fcb6e942612e612dc55d90ea1efb1300089b54dbb6618206233a0b54067654409b5694dca8250f7ab8d0327e5cec88e2ae54148dd44131cdae2d0e8d7af78b3b97e74a24a660cbcc26e93de2b3f983092e94140cce9431651d1b4a69d28ca81287dd5c694d0269ee2df2dc33b481a3706aed6c8f1f8f950440cb0311d291ebe1036a87b8aac0c836ed30a991bbd7a6e178b349af287f44102d0b8ad081dc592dc24002135b2d53b22287adc5919d19857a4f5769c59d3d48a828677c8defc7fd8b44108818e2aad59a208e5f3a5024701ec04a66fc8c19779721d23b221031c8dcc8e2206881890317e3df97f571694036f0f5fdc5840c5a1ed5dac9b06473206509a143db707c8e37e05b85f15936f1b8c213425321d21b220f5f74a150f8a1eefc0ca85e940dc21778d0f75de2bbc5104ee2ac8dc94c8dbc206750f6d58c81b2206f2dafc8fb23c737b221a503b24000120617e01ab39b7916914a7584a4f5140cd6ac8dbb20674a6433b0c2662ca2a05d91c2681503065ce2bcf5fc26a84d2612ae2b370736ef2a17093323b6ac440d90312532065e5aa4a8135653d84bbc2207f96da1f29b6426938adcc29f96ebb45c5ae5f633ad511103140c46dd4002eae16ac9716b5715f83309e40c7d896940f62e19e040d1ebd30981340f6004d20cedf974dba7648d27b985cf5e935e103bab87238935ce2b4f5fbe5e576a3d84e2b639ca535612df976d59081b26b710467a79b78b56cfc8440e71557afdcbfea2072fab21fb8bb8aae129a539cbf081a543db8ac7465ebefb180008c248e8d35659ea909b3643d7696acdb22e541081a646e7463f2fdf8126c240d8f5ed0f68e74dc2b1669033ec87984d50f6124c8e4612b715e612f624a88afc0184f1687f981ab15ab626bbec5e0639ebfe5f95dacf613a5236e984a881ab092fcbb4a66d598002cc24a1e85a25441f96f71608190ce830996ac730a867409a1b8b797d323ab8ac5a97165c739c2526de0748f96fa8854a652997159d284207591ba206f6244d7d91e26d6168c33b206348de5443d90e1344a8184d31ce0e8e8004749e7af8196aef236ee819d36b6127a88309a239c1b785a9d7169f8fd0f8168d43e2c87eae591bda5009b00e9191bb0319510c73719d88827236e2caaed4e953571529bc8e019d5d288001440c3a30a80fb1610396ac433b3d7b6ace40d950fa6d5a1edd91b6438b44dc5f6ac56a5cf541d22c251b8416a88e726de1779b095f628c259ebdf4a4441150f4268000340c2fc7efc213612d53e5c026a66159849c556614f155aed943e529a3096f97219da61332376ac4207797d135f065fc5671672ef0b8b20caf23926d6ec8cb527cb94411f96df2e639cbd7e74aa4d71c57fb14c8e3e5bca82c0c6f62a4d7dc580002c248b535ab33566cc2fc55591e135c0cf24d74002ba4f40c55da35737b15a5392a095103f1eb8b37e0433cdc572a0240d2fc03d7f91c2746e94e5769bf0a9b6ce8dc73b0009d90c40cb5619854206419564724a64882b8aa984e6ac4dc2d91d7e5c440f103136aaa21c8dc4d7357362cc91bcdc255114c251686a88e061b708e944f5f0676ad4c8e778b3797e72fda1ef1ce9c57b70898515d9fb244f50103b3d3d91e0674a534206b164b0954daef5f3b24796e84da818c9ae54425a93c568b54eae3f97481916a535665de633acdbb9360f9786dd9ab3867950f764378ac9ec22d4ee94723772fb6aca40d936afe5eb21adc2840e4267f970a1f2bb49ec26e11cbf74a050f89850dc19f91287e5440dc19778cc2850f4dc1f1668b45f62e40d45a1ca84f2dee953a4fd43f646f984c9adb566a1f26133e5bf2fc8e7509b1c561b762a0b3d4c197d910b2206ddee2d903226b7cbfc7480675f627c565511ec86881c94c2d5aaef054446dd0002e93cc25281985a22d4de9471ce481acf4fc59c6ddac88e6168e6dd91f6438ce984d65a986750003a879ec4bf2fd299bf0419e6fc0c73c9852fc7b7178e8ccc28f5e78ad76486ac4a88ff2df49fc596e9496a51035e2abb8bfe5bb8ad6129b8b3d895f83f2e6e2c143e473884d8d58b97f9d1c1d210314819e613168619e3093184daed10322063000319cee94b23774a01035b8ac33a3093f972000b97cdc592a02540f238d769103c0001ebcc8e120687af6613c0c37e42882a7a78ceca537e5bf4a135663d84c254c25b562612f643943f032c5de46133715eae200071030f5e7cb9a5364d76208d29884d3d27ff2eec87715943d929a2a23440d4a616a59d1d4db3309fcb70005b8aab528b54ca82881c74616a69d1d5445d27b8abc0c83d7fd2855107cb736eca89136adab3f2e0613b571473a1d21f2e3d8a764750f5d281031f96ef2e63a47716749f09a3103dd27b562716019d9d28832ba8832a03a502d4b5a9c0cbe7a9d76c98547af5c56bd7c4418133cf60032d647709a1d2866138818fc79ab2d76ce2b5716abb45ab63d7f43da541df81b56d43d9c572ef03a37c565d2a48dc8e740cbd36cf1586e167b03d8a867809a1d919031440db8aaf5eb97fcc288819a4f3717ca80a1eb30a1849646fe9402d1503342692064bbb929a1b784a6cbbc96a650f8c8e3031294da87c3a342073164b5645a9cd599b85ba535a944d81105cc24b8abab8aa2038ab84d46dd481b47376e157165b83a0658e70541294e287c3d7d7160f5f1502bf07644800225308e76a88d8495ab2e5f8f5f60646ae474a57e03cb9b23c9e9fc569105c0c30ced8498a822ef191be000df8f220a91b6c8e8f5ed90ee945237716637090cefb21f6440ce9881fab8646f6127c8e47afa46f1b76f2e67b0a541764509a040cfe5bc0c5bf057e16c8904d354438493572f2fd441419cf71638ab36ec4d83d8bc73af2e49b6bb2335624db55daad5b2208f2db09b4f5f3f21309b309709272fe40cad58b239950191be8193b2248dc4db12a0d104135b3d846dda0645c5864706127d89984d6126bbbf30b032abf08a1ff71650f44a689b67d8ab8aed9116acafc138b08e72a88d6a4b23bf625f2ebf2f220791b6b531105a530a88350f7b21fb1319d76ad1299a6d9f2e191cd849fb145a9a5413e5d62cbe2b06de3645ee2cd27abbc9d297b13544584936454738bf091049030dc56c8ddf2e1b845f83c8e75da467686776ac62077a4f6614c24943e0a81d29c4daf2a0d031bf1fc59ae949849b8acd27ebbc9f9100048818818687a8e8fe5f7d91bb220ce87afa613c2682533bf08e954f5f0e8f09a294cf0948e90b565b8b5b8348df5443e5b7a520676440fe5b60644a830658e2bcdbb1b7950ff6437cb8cc2a50f4e9445a2032f74a7d27e94d5f82103cc8dd298ad4d9ea84d81b85aef1aed62078267c26ac59543db09415046475c557cb95c5b0cea40ca39baef25de294d1033206309a1309f30972f9f975309dd27e46edc58bbb8c2666137af3b8c2206796d950b309a87a184ce5f5c563cb962cec24f1043309440c7af384a8dbc1036984ac8dd91bd7682a0ac8eb97d4c28749f984e133eae2f2e1d923092b8af19d44d7b16738adbf04bbce207fe5b984bf2dd299ad4da53ae94687a6e2e749fcbebb23749f715a000ad58529b0004dc1797ee2ccec8c6128b52ca827af730a9ebd1d1e09a709ab5717e5ee5f6540ec88000440c3031191cf155ec90a87e54030942a042d1b2395c570cea2068c24bf1f5de3f97c8191b7440ce818c33aa063440f4a61777f158c59cb53040ec73709a7d28694d62cb612aa883237103271569b5f4a004d40cee0cb1033103250f52a0730a26d574a50310a816ae55de22d1a13650f54a68a1fa7a874a3984e33a0197032f1d21985220640c31036d58687c8e8ff62894d330b8ce7c5992a0c5a266175a926de27aa6941fcc0c24ea1f9b7474a9f972bb45f854a6d23805a32066881b91b757184d2984fab87cb874a419d3f2e96a5e1297e45b8bcb5295025a99c568e8ec410a5310315032426919d219dd6a55ab5c5979855d27c0c41d1e40cbd896ae59ea509b349f2ef27afab53b30bc0c33d7fab9143eaeef74a5d27e87b0b4698534a6397e081c4dab2a0ce8d16a8d5c7ec566147155a8847af749fd0f895078b2c196c8dff2e1c56b23984d0d9127afbb22fcb7c8e0fc7fe5d984c00026124674473a36f0c260268b7092069b8add27ec873a347b04c260ce898505a9433b253254467af5510b561b8b591bc2686470e2ad91cbe5c3f2119d7d91abb4323c7156e947643a0638e7040d6612b092bf03e5cdab380059e9e0cbe87c2a22543df96f5716127d915309ad589b763d8543da87bb8ae6129c55d6a71b78b223ab9661410315a933d505a4081d7e3d5daf167529b7af7f9852990004c8db6436a208e8d1689ec5c74837081d20612d50fd0f4168d2381510fb1291bf09ac196081d0ce85406541f4a06472a1eac86ee2ed90d6acad59b2399e9fab9a46f6ae4cc2bb21943df2fb9ea5b8bfb21df80b56d3d4723972fb7afafc90b547e5dfcb9a4f874884d150fa206943d1b75612ff976e2b5c569ea094d6fc23f244a6a19e2207081895008820673c40fcc25099f49f253574a8000543ce93e91c06ddbe5e473984d8dc1e39d5910dc5dcbe9ab28e91a53509a7cb784d4c8e1e5bc9b06c8b7e40c8ed43d5c572d4b91c0dba9d1df62d031ce8d9ec136ecfc9040e764371572377a50e614cc253093570f2fd36eedc2ee2cb8abe9420cb3a5184d1984fa4f529ab8af5a972a1440d38aaec8b50f7f2e287b3d7d6ace541590dfcbf2372e2c5ab1fcbc40c8c24ee2bc8dc9b5b716fe5c1033984abb3ca858189ec547483239103281875716c8984d35da3cb98330309bab8a207dc5581886dda20904cf54436431ebee12a44158491ebf1036b2199859ebcf4a43d7eb52f57340c67af9510b643832c818f23796a6287efcbaa87fa4f6ae3cc2bab86a203706dc5d7e0184c150226be4d8261506745ddea1f6207135b5447c5565429d1a36efc56b97f8ceb6474fc7c81a9b744db5ec55d29c0c42d4efc83572eae4e943d283716935bd28433b1c571b76309dd910e8c984d7af58b3b8ac2066d27c882c40c440c91b6dc2529a50f86aca2d21511ca80715909a8e8ce47206585aa47475ab2d5c83a3e87aeae52a06b53397f7159000ac8db97d441019cf5102134440dd279c567e5e0cea5a99032040dbf1ea539715ed58fcb97af8e954746b239065694d4a824c289e9f2381ebe881e50f488200001030b8ac0caefc22a2484d033a4269590f3d820cb5ab2f4a3ec8b1cdea20e2c9fcbd03116a5f4a384d42d11ab3220bb21840d3a4f950240caf5ec9b084d491bd1ce833c4f50d283d920195c26c36ea541661450f43a37e5c74a138af8e72a1fac86f64736e92a16d59590ebf07c56c5a416a98e7274741976c8ab5658b2f093bf22d5cbb8b8e8c6c8a5ddf510294ca063d5c5c5624704f52715f98541955c59ec88c8df8aaf2ff065cc25b8abb09784d3cbed5113092b21c7b04001832a715e5a9ca8130963096dc1c26995031038d58694ee2cb6e12134cc2630935a964d8129afe6030952a0433adc5719d18b32613df804418339e61415006475a4f65426c880cebab8ca81a87dd90fe5be0644f52103b4a62d597e5e26b92a15510440cb2184d7d36d50f70007b8aac864f53206c0cacf60ba523094bbbaa2050f49850bbb881a38ab544240c4f5ec73988222d0c197b8af40c85a97f2ef96ed9176acb2383562f62f2a11031c0c46e11d91c818eae219d5e5c433cbd7b74aa33a2fc1a5368822133d43e84d1000688189ad9b78e5ff237ce8dcf535de5985840c5ab0fcbc3a362073237099fd28654135633d84a885f8f5f84206d91b9ebda5366acc19e536b84d26ac8fc8f23916a636ec2078db9f973309dc559033646f3a33b8bc267e470dc58c8de061df82b56d4a6c674eae4f9748824000135b1d22fc81f915c59cc275d9e61515006e13b8bb2372d4a91c0c8e943d5ab284d4a1edd288ce8aed5d922a1f04d0065b4a73d8a3f22882171561346e2c440d91b6e2b7cb80ced2a06fc0d76d50ff0313716dab150f92374b53f157a53b3d4591e0b43b222001110314ffdc5d43d143ecf50e5fde5c5779a209e5f3ab94e8ddab509a3c56136d426af2de19e5c563563e5fe7b03165fcb9e2afd92177750f750fb50fb715cf4f9ea85aa6fc126db2d4fb2226135767e5fe9b6481a0e8ce2ae7475f91576bd5ce000e7a77e609502c8e35711b77000bb8aae2af644543f09a0196032f168efc8d51180008e6d2a12fc0dc5b4a63d28c7474f512a0a134c81a032b36f04d83f306e2c26b7985ed587cb974a4206694c529aa1ec000f64304d126bcc25e87afb15e2b2bbcb97ebd7d84dafc7fb23bf1f5445e5b7b245ab1bf04dc2f97eee2e984a881abb3b23c6e0d985984940c52a05b228196473b44160caa46ff2fd2d50c253237f96f206ce940195d29cec8ae2ae6139d18bf081354747b2390ce930997770ceb2068c8de87a3a52fcb94a66c872d4d103b236ec87b09664725402a20749f5a96a88e87a135eec90f5eac88ee2ee93e206b6433238e93e746a7a9ad4e26c0a88fd894c28d5c3ec5646fc8deb8b17e0426a881bb218c2596a5984e40c550f9c55bf20e5fc613433a74a02a0488288187155c8e5ec4f572d0f72d5094cc7486e2ce5f4c25840d5ab1065a5411ebed0f98e74f5f9ebfc4122d496accb539d1abf082079b832a228e6e3a43b22a06284d22068000356136f1f984f5f26d81d1ee2b309380049e9e0014f5e6e2d9501309a39b96a94a6640d61342eef2068e93ff2e4c25fcb7e5bb4a1323bd90dd281c56832d19d83a3f093473b2d52b52df91b23b5ddcdc2654204d11d1ea882c863a535ddd98580002d48d9163a38f5f8002fcb6c8e0f5ed43fdc5743d1104f49e7e416441d29b7072a07c5645a413603d8494ce1362a2026b73d51779694074a85a96fc11ec2d27f6ad6613b092c59681927a840c82067b21b237dc570002bbb61359ebe74a44d7191e206261276439032d43e7e3e613646e38adf62984a287c1d1c0008e2aa54147389ea7a507e5ddc583094e94150fdab119d45aa05a2b0973d7e4d786767158b8b54a66a1fa6d620682064b52693f3d838b2ff2f440da87a3a341964c293d7adc234a066174a61b22afc0e942b221f97e7a8370b1d207afc26904d254437e00b55370884d750fa5406e2ca531e5bf1675ab3d5c840d1298a6d9e9437e08b553a51d5c530a05a1b09736ebab9ca81b09636eba50a063f4a174a36434e8e2a22e5f47470269bf2184d819d591c529920663a337166ae2065bd91ed58dc5809a0dc247481b75b8b633a35727b159ea6882d91b7e5c36e9d290a812a227e3d84a323920633a335daec88d0f7dc5d030e613cc252a00b53364596a6984e4d6ee2d590d5de36ad184a7cb9065a94d4c26f49f8e722075030f2fb36eec8f2bb41ec26ac87b096a5f15a36f1c56ba51e126dc5e7af61353f1fe2b309b3b22590d065d30a51035f7fc2549b6730ad767a1f26ddd779aef14db1d286e2be46efcba2d10dbc441210314a6287afcba881e339e94dee2d10322063092591084d791bd36b7158612f103a39b661720622d0e1364a819503d2817780003c248bbc840e135b8e780013cb6ba54e2acb538c2726d65de1b226fc0e6184dab09ab71626d5d5c95101ebd48e126bd43e440e2061e2ad1cefb23f6441d1a40cbb21e46eaed20cc0269e6159500746881a90318e6eb536d5ae93f818fb8b7092832ef976dc23238e126168eb537d8ba065cc27b8abcb706796e0f84a1b853f22612d643936caef0e5fae2b9ebe25366e156ad3165e470cc28133d7785f836ace819c33aa87ba1eb09ad77796a82a04c8eb64372fbc8e31ce16a6dc5a7af5f2f27a8f15a4db51ce7f302062f2ddd922e2b32382a014a71031f156950a7afb716cf4fa53afc82bb5e617f624d595f91e616d5c35dab4a12a237e3d8b35c56dc57f970206cf5e9b766e176ad323838ac441191b7093032efcc02d1103340c47af943e62080b43000a19cf237b707985150f6206935b50fe74687483d7bd28530a6540440e30929b59299eae62068a1ea7a86c8b3d7dec541975c59fcb9849709472fe50fb8b2bb231500dc5d4a63e5c8b45a53aa883a4f6c8874a29b59ab2473c26c019e4dbaaef354448187e5c1d1b0008dc17b238b43dc5f6432c88135f5de5f97c9ae4c29fcb80005c55440ed90c6dd6470881be2aae952062184c26b89b6a541a6d73098e2aed59a5334a6a94d543f50f591be206f64335634db5643d778df836e17d28a135081a0655985bcb6df855de72a0ec8700043a306135d2830936ac70321b847e5f7e3f6ad46751ec0715b09a8f5f38ad7e41d91e061fe5e6ac55db3573832e0009715550fe46e1d1b91bf571881be93d8b2dc56d90ea88240c6fc0370bdc5da4f591de2c9e5f9ab95104d767716040cdebd2ef36aca001653ffcb8b21dab9639d1504aed6bbccb541d1ac251716797d8b46aed8c8f2061e93fb8b4818b643c269a533cbf05a359110ceff2e246f0e8f881cdc185a36c8b1689d92040cbf1e9ea6d59a0643d7cb223cbf7d8b00045a91d28debe0e92000494c213625322d526dd8748f4a09ea2e2bf2382eef40ca5a980014c249500e944b52d90e8820d585d2a590d44149b5536c3d7cf2e6a891031000188186dcea215ab1a5360cb34a0aef284d6a1edebdbf2426bf5db3239a87b984cf5e8a82d76b612fab8ec87c0c71d1e5a9aa1fc0c3dc5b6432a208ce86e12fc8977904d2d5c93d4a0641502e5fb7164e8cc26bec895da1779903484d0b529ebf5c5b3d7c6dd9c582ef040ca612aa1f0819543db219d28a2075ddb3d4a94ec40ea530f5efcb9a87f984d1033236e93e612e40cc5a1c73ba1f109adab1715a91c14a6f0935f8440cf0311f90a5350009ab8591d2a1f5ddbf97c40cec866128818f092ee2f3a31b8bc1959035646f4a647473a5164702d0e87c529c2066540246f9ec04412339e39d184dfcb92372bb55f8550ffc55c197e1290cf0b52ae2d370744146dce87cb23ab56309a936b6615a1e7d91b309b09274a2e941c55e2cba536dc2129a4f53c2533d4e542984b2a01e5c591e4a80d5c6a888000440c3092881cf5e72fca1ef1040339fb13d91494ca94e84d1818c4d78dbc79734417cbe7717440ce93d103aa1e9031aed02077f2de93e19d8c257644287bec89d91040cb70640cb103716496a791bbb225c56543f984b10331649502e944c252c87220a50f3ec4fcb8d911b8b310365400ce96ac9b22e39c6129309b7159ebd74a440c8000646da064dc586dd0a82ca83f971849cc26d90d2a07f2eb0939d1cbf0833b5ebea20c0ce7cbedf91135fa53b7e087490ce9b21f30a323720632a02a1f749f50f891be3a3e39c69418e7730a5ebd1b79613019d85a24c299e9f2a148196613103150f5298b8af4a667473b23b8aba1ec8827cb6c411e5f3ec57cb8dc5b09a0f5f34a14f53f978000bcb6b70b91bed592c88c26bcc27ec496a69035ec87ab8984ad90e4a696ad5b845910168e0014746135d4db5309fd895441309433a246f6e2e1d1991bf49f35662d540cb433c356316909b69104c0c3065ae2bce8d6e2f0ce8e2b1510935ba1f20cb929a9b784db60cb74a0b0972d4d91c0e8cf1596e1681967a8426cc8dea1ee2070e8c4a655db05a438afa535f9771653709065d1043a4f4c2706560012bb3aef31d1fb8b38aadc5a984bec4a87bf158e5fe20716a4a535a1f0dc26fc1e618543dab8730ae6129e9e7475778fb15d28200141953d7e3a3c33af8ac5ab5fcbc612a39bdf8484db309903104d095064d74a829d1c36efd290dbb04d4e5fa000fd890cebb21f43df572984ca87c33a184ae46ff62791c7b2262ca09a46ddb09515046e13d91c9ae1d1d91bf643dc57612709a75100dba3d7f61304d75f91d76bd91750fc5a1df84b56d5da89b062ce7af991ce46e84d2818c540b717576806600cbc9afec8b7af77e16542fcb8c8e1031287b5440c24aa1f984a1033099fb224e8d220a81861348675590f9ea65aa6e2bf49fb56633a8dbb903695017e06a21764409a03a3d43e04d0fcbd3d41ab33a54c59494ce94e86762a033d4bd8baa22d27a6de1b85df83d5cec257165a6d850fa5a9984a6126a1f06133d899ec1168b8b3833b7644d90e19d749f40c7d91233a639d1d1d09a70318b53c26a26b98b39ab2370b6e14134cdbb62ced27fcbfabb5a20bc5924d79033749ff2dfc56b16730956128fc82208590c36ef510b165000329ffa502a20f49f5ddff97c67472fd50fb8499105590c1d20818ec86c0c7168bb8bee2b00015a91b8bf164dab3c24e3a42bb4c73c3a3a207349e8e9106595106612c8dbd28033b1ab272ff40cadc1dc5750f650fb4a68dbaf15adc6019d1d287e5c9ea0c25dab1c8e0c8e240c9f8f80047e3c94d3d8b6e2efcb82d10c27135c5447cbe8f60590ef62c8829c555769f62f644143f0675aed240d97772d4c91c0dc25778d29c0659ab98196fe601033b8ac267dc588188819206238ad9505309a5403f203a3943e026976464a632a12a1f7cb7aed45415b84f9718823ec4943f0b44b8b4a87f7159031646f2a03093287e647191ba0624c279e9f1cef4a0cc2991b7c561d2a4737e5fd1cea39dbf2326bf510991bec86d9102d138ad0cecd280bbca0635440000200001
  colors := CriticalCyclicPacked.digitB 15 0x96c129024a048208e01178226043a0850105820203f207c00f381de03aa07300e181ba036206a00cf8196031a06100bd817202d205800ab814e028a04f0099812a02420460087810601fa03d407600e301b4034406400bf016c02b4052009b01240224040007700dc019402e00530094010401c002f004c007400a000b000440d881710252038404c80510011ff03fc07f38fde1faa3f307e18fba1f623ea07cf8f961f1a3e107bd8f721ed23d807ab8f4e1e8a3cf07998f2a1e423c607878f061dfc3bd47760ee41db63b487648ec11d703abc7530e9d1d283a2c7410e791ce0399c72f0e551c98390c71d0e311c50387c70b0e0d1c0837ec6f90de91bc0375c6e70dc51b7836cc6d50da11b30363c6c30d7d1ae835ac6b10d5a1aa2352069f8d361a5a349068d8d121a12340467c0cef19cc337466a0ccb198432e46580ca7193c32546460c8318f431c46340c5f18ac31346220c3b186430a86108c181820301c5ff0bf517da2f905ed8bd217942f045dc0baf174c2e745ca0b8b17042de45b80b6716bc2d545a60b4316742cc45940b1f162c2c385828afc15e62ba85708ad915a02b1c55f0ab6155a2a9054d8a9215122a0053b8a6e14ca29705298a4a148228e05178a26143a28505058a0213f227c04f389de13ac27344e209bb136426a44d00997131c26144be097312d425844ac094f128c24f449a092b12442464488090711fc23d447608e311b4234446408bf116c22b4452089b11242224440087710dc219442e08531094210441c082f104c207440a080b10041fe43f807e70fbc1f543e607c30f741ec43d4079f0f2c1e343c2077b0ee41da43b007570e9c1d1439e07330e541c8438c070f0e0c1bf437a06eb0dc41b6436886c80d7e1ad835686a40d361a4834486800cee19b8332865c0ca6192832086380c5e189830e86140c1618082fc85f00bce17782ea85cc0b8616e82d885a80b3e16582c685840af615c82b485600aae153c2a3053d0a6814ac29105190a20141c27f04f509d8138c26d04d1099012fc25b04ad0948126c2490489090011dc237046508b8114c2250441087010bc213041d0828102c20103f907e00f9c1ef03d507980f0c1dd03b107500e7c1cb038d07080dec1b9036906c00d5c1a7034506780ccc195032106300c3c18302fd05e80bac17102d905a00b1c15f02b505580a8c14d0291051009fc13b026d04c840ac76b0dd21b2832886440c6515fc2a944e709b4132225b8459087d10b41de823a82f3
  normals := normalWords
  ordinaryPhases := fun i => packPowers (nodeAt i) 43 1
  ordinaryLeft := fun _ => 0
  annihilator := annWords
private def prepAt (index : ℕ) : Prop := data.ordinaryWide index=encode data.radix 473 (data.scalarRow 0 index)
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
private theorem prepFrom480 : RowRange prepAt 480 3 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prep (i : Fin 483) : data.ordinaryWide i.val=encode data.radix 473 (data.scalarRow 0 i.val) := by
  simpa only [prepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom0 prepFrom12) (rowRange_append prepFrom24 prepFrom36)) (rowRange_append (rowRange_append prepFrom48 prepFrom60) (rowRange_append prepFrom72 prepFrom84))) (rowRange_append (rowRange_append (rowRange_append prepFrom96 prepFrom108) (rowRange_append prepFrom120 prepFrom132)) (rowRange_append (rowRange_append prepFrom144 prepFrom156) (rowRange_append prepFrom168 prepFrom180)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom192 prepFrom204) (rowRange_append prepFrom216 prepFrom228)) (rowRange_append (rowRange_append prepFrom240 prepFrom252) (rowRange_append prepFrom264 prepFrom276))) (rowRange_append (rowRange_append (rowRange_append prepFrom288 prepFrom300) (rowRange_append prepFrom312 prepFrom324)) (rowRange_append (rowRange_append prepFrom336 prepFrom348) (rowRange_append prepFrom360 prepFrom372))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom384 prepFrom396) (rowRange_append prepFrom408 prepFrom420)) (rowRange_append (rowRange_append prepFrom432 prepFrom444) (rowRange_append prepFrom456 prepFrom468))) prepFrom480)) i)
private def annAt (index : ℕ) : Prop := rowOK data.radix 24943 483 473 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true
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
private theorem ann (i : Fin 10) : rowOK data.radix 24943 483 473 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [annAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append annFrom0 annFrom2) (rowRange_append annFrom4 annFrom6)) annFrom8) i)
private theorem light : data.Light := ⟨by decide +kernel,prep,ann⟩
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 24943)=(data.digit data.powers index : ZMod 24943)*64 ∧ (data.digit data.powers (index+1) : ZMod 24943)≠1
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
private theorem successiveFrom4032 : RowRange successiveAt 4032 124 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successive (i : Fin 4156) : (data.digit data.powers (i.val+1) : ZMod 24943)=(data.digit data.powers i.val : ZMod 24943)*64 ∧ (data.digit data.powers (i.val+1) : ZMod 24943)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom192) (rowRange_append successiveFrom384 successiveFrom576)) (rowRange_append (rowRange_append successiveFrom768 successiveFrom960) (rowRange_append successiveFrom1152 successiveFrom1344))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1728) (rowRange_append successiveFrom1920 successiveFrom2112)) (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2496) (rowRange_append successiveFrom2688 successiveFrom2880)))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3264) (rowRange_append successiveFrom3456 successiveFrom3648)) (rowRange_append successiveFrom3840 successiveFrom4032))) i)
private theorem rootChecks :
    (∀ i : Fin 4157,(data.digit data.powers i.val : ZMod 24943)=(64 : ZMod 24943)^i.val) ∧
      IsPrimitiveRoot (64 : ZMod 24943) 4157 :=
  CriticalSixthNumeric.Power.of_steps (64 : ZMod 24943) (by decide : 0<4157)
    (fun i => (data.digit data.powers i : ZMod 24943)) (by decide +kernel) (by decide +kernel) successive
private def topCoeffPage0 : Array ℕ := #[
  0x5b7855bc7f5c72b0a7b9c9abcea8381904af248eb6b868b8606373282e0810d6ad32a59004e26bbbcc8db443a45a1859716bc0be1232797012120e71176ea2814e81285b769c089330e9e713a927a57b2e025a89eb66b793e48dc2ec2d8d03feb452fae23d35a2ea26d6409cfa4bb693fb77741e2390060da2ed209439e86d8213188b645294b4459f439afcf835007f956366f3c446b481b93a67fd09f81a67e24b6948cddc0d66692f8f002cc8980e4b720950cb3f2f6d83965fccbf9b0288605dcd8c1b61811371c840a4560ae99aec4acd499e33772d06020a2aa582dc51a8c6db52b2cd3df6c43bb2a30c996921bcc174b0b4b9ee899308c003e63031a318635e8ced245c79b3c40cc703d2a085820cf24b055b14f37d439bdaed820368d6cd0dde415b525a6f5b0b4635191b821a16e544a0bc0c039f95c908a01930ca6d9d48c33b3d67e35a88beb13d754d253d934c2a2ba9e2866137e4795ec1cddb7ab4558d9507566cb9283c16cf9ccd32e3600ef4fd596a8b645b2a202206b8fee7db649a844bc566042867d8b352abfc1b0182ddd9078b0db277928688f8eb146ab3d1be10401e84915686c53e8b1dd21452aad42477b53994257bc3f8bd25ae0d21c17bbb827f505fc8db4b5690bce9644a049e68728653dd548171e7462086ceba092213488f4307937103cb8819af00796682898ffa473610e3b4a804866d605b7966854386da9153969f6da092b0ac9a55cedd03490ec3d69b76c99b316837e0dbca7e613ca439d819d3b35f5079c2256a987a8d0dafc1610d903fa85b76cfab36857612dd0acec912a14ebce094804a76fd72c71ec4496928d02d56368039eb5a079dee68138758c41dfde71d4311d9c57209db16f940ef7c655e9df3e5c257f3cc4dc60f53fc7e50c4341afc242ae710582cee064052b90ce606744bf79497b845520950b65a937da918f1a7a02907044d140029d60804b7c453ecce4106b3af520c79b06bb8fc7504944feaea8eecc0e2b1e56f0a6a03f15389a616df1a3f86a4ca4d0071a4c72b4a13d932ac3dc76a0eeb1560d09488f2e35f552e239d09ca8ab0bbe077b0c6c3890fffbaecbb05dbbe02c163778c2a982afda26074944645ab77a690dea6ce818915ff5fde89e36cf8e28a2905083e8003390c81d9196cc515a036e19bd53d8fd66881a240482a1bef52adcd17e776634b505a8a60e302ca77c3b3ba4380fa1dc67c4c0240307292637db112,
  0x193602a89549bf223bc3474fd84b734157b00b1c75d93b8ba79721571a19d1009a48b27689911c1624e592e5c950427e2b6c3ea325b9475b4aca8c7ab024834d77d25b1bef4ab7adbf4c341c10246ee04980822a8175ed68d425a0557af2914c0c2ae02951402745706100794ad9e50cf17f04286a375fe80dbd12bf4942edfd0850a74edd45859c32bcda01815f1a338a155175ceae593e99d303f824bd5ef22e09ed482fa150b73b6b50320c8908fd0ce6854faaad002d76e2041b3d56c511ca2ed5c183a04afa4f050cf59251c10f5ee3813b8ba6222e68fad1761b55f74d04a1f0aba4b940f32d2382c5d612606051ac93cc472edc5321a6fa569fe84e246a2a7a276ce3021e4823497518b52ba16c5b46a92db80b92f9480ac415db8992d10e1cbf8d800421b65dcf34ae6998ed5954aa1a9fb050d34e4ab742c65446ccb6b9f0fc5139cd66613315255cbca0b19a1d64a9d5e801493a1557ac031bd6f2d3e6c6284bfe92278cada5ead45875d1a6952f4250e11a914a167eca60283b29d2e7c78da2071d036264e9b527cba2abd6e5c7a32a468f830525083eac2935e1d382a803208754a6469ebb540ff459afef065b4500351350744d559b14a97841678b0b902ddb4be18450e177fca19be97e87849626747dd97bdf3b13cd7ce1c1c759bf4704fe42432454c58df4548e9876b87d6ffecab611e4496886454e329b7e60233d2ff1c669e9abd04209ad15716ad84c4c5172f310c1d3579e52848bfe2128a2847b06f1b1336d580d771829559e2d13491a5dc0a117df9141754d5bec6d3202e7488721020f0b76b69d61a67d5c8ec5bda73ecca4bf7c1b7c7b9a8e44cdd498f3faac37c37749fe80ee595135eab6edd853ff07be5d114fc43c2a7b8ac129494beebdb406b6f0605ba0eb07508d63e6d39f4aa3232f9184e057d4a577081571c9485478b3c48cab0c515ac2178facd0540d6361b304ba9fe2c90f9c5f09462aa840d50a2fc9dcc96d833a911b232e95185fb49bbd098c1b08b8aae615a335b91e0cb7cdc606e076712059993a4876731038633ea84b781249355afa56a0a05e2a690d02584c224a70d8ca536ad9be81e413c1a790728f903b7e6b8152ec40fc6283ecc77e921b2bfe78b60cdabeddd0b43c64188249bd60705760052f8b51c3ad6f8ee1d75e3407d87ad49500e725c12e37e682cab9b4f6414c83841ed31fe683888d33e102e9723414dc51e8d0355e47355ab2,
  0x42fc863223b84580125b614198e006db304d844c3c98805c27f06911dfdc89a06e16a74d49006bc48f2edfc304e1580c03569144e27074ce6d845bf65ad919732d5ce5ed8b974000972ebb977f044d34ceaaf281a3a0c9ba88a20fe68bbc512dc970c15885d2c51dd045d5702e6b3139597c561fa49917cda0bfb7df1e552b5c2e7812b80b64d55b09521ce93efe89dc41fb103d941e944b4a582d3046896dd58011dcdf2d24e6112b15080e15a938243535ac72b4fb01e219a824892876608135c63405ac7b966036439892b066b43e01d7849074743e0d393ad251458f63a2fc86d5ad7d039114b53bb433e91d16579e3314e64ed00c444b5baf9236d8b52180232632d251bc4bf87faeee61224bc53f90e3c695225f74f6a17146e3c21aaf3812928d1b93143a9481d3f09e300782434d2f386304c92aba0ca45a467aa55901089cc9cafb8adacb75d6f17a2e0e24da68da19af06cb6c605dd557e8cb66446a78e20ed5e053420626a48690a0c7437733a7170ac2119d2f287a6d3110e213bc216510c5e55d3671fc6ac8a0db6f827e0ba0121f3355a18ab7285d13c544e131072740598568965f55d080226827480d9f313220367c2a2a12d0147b7dd6715a1b84ea326756e5d43c999791c6139e9e263ca99d826652a109b7d5025f1055534fb3af1f505c43a034a9c670ed0d0d71bf76937d51e5f939b524110a623e8f54e32c1c607bc05508a3f39a87075327ed730c8590e5545c2c3da143a420ac304ae984dbe4a74b658c495e4fb94f5c1d367dd84f42b734ffa0bb2f590c4105a4901dfd6bc894d62ba80a1a44e8d10500a433c3ba463a1eb8d93bbb174f1403d29a686eed4a803b03e13be492dcdfba1119b841c6c6dbb407b22415522b493ec18dc0c56761177121328f8d35c9ce17bf84dbd45957a1798a948c29b91558f2cd9e8dfb5d9d49e167eef1994231eea9069f7c35d74b5667d1e422742653c51ccba7013856129f9502bba2d1a9916ced48b867b22c453443600e7100cb930db30d94707b0df43b6ae7f1c7a3d1a585a826275d158492660ff0d495ea1d5933be598979344304002bbc2d245883cddb8e90b54232e4bba524091e2a811dfc1a28156f02fc2256a4d03c29620de493624641459d2b721ac6a2dd05954808b647ad8581e2ebb5cc28cac693b19dd33e81bb81a5b49443fd539f2529846a7d8ea21848c7fef199664b396567d4466681aaf885fed83190521fba,
  0x5c0717b56148898d997bb8c5029af50c151f68721f133b0545c57b16fc7839fb340e4e6ef5a54e415f5c0922ab09c1f20324e794920c347e0fa430c2dbe69bd25bae6e0e0183006e68fb5d33b9e837a8aff085533806a7dd47bd7b92b8aed50aa20b3f6946ebb69d288625a6d69fa498883f0408d9cd106604688633d0ce54564a1e84df0c9b11c75a21e8fd1e919961305726a688dc0978dc84a1ae88acf97fc4fa70d90b9b571f90954190a98e60c4651dcaf8def8c334fc28cab5023dc4c41168ebecf7a852ada0421d37a8915ff958a3b8b65851c7510647dfc2b8d049193dd2d9650d8f62824e658ec2ae46ce6d45f156f7afd2361fcc3986360a4c70f813e2aae60aa4d214b48f0cdcc6f81927d105a189bd95478bf4c91003784942cd2135e92e5a341d5c9a1c8dd13e00c3f5718bab3d75603c22645b55dba2a64a4a6935874784ef1d0ea2d23544a604a36093d7f2539cb4c472759a134463a124e8dd212d00c6fa5170b86326111696406004c145371c25043ebb22ec51063a4c981f842c9cc8e9936118d3a5e735403c80968d4643ee1103e3cb91805d3ad45f52445aff8a8b74b8411dc5cf4dcd3164d3b01d1d0ca5bb924f80168262492451ac143a4cd9ad75fe0ad2d61c44eb43e67e3466d4bbe90346d74edd826b78ac813056d5feec4a1465071e829af538a07d66297f3308eed4b8c73a7c2f360cc4a995e3d5ed4a7d226caf829ad69f5a5b43c696399944076029e677b46822a857a8f4e0b092849a263f6ca5e6cb0de572d536d0403410442c34a119e17e4ac86b3a1386a81fb98648fe8fd8bc456d2e88153ba13a724654e47c74d5ab1e08ec67aacf53ac2671a81f631af1e8f5295473d69a77dc85895f858cc9685185942a88e89d2d7e7ad8e00a270a4e3ac1cc23f6785646a561d88fd9d3eb1c97b3869facf520f6478d0be8ebf6be9e08d8a66eb170aa38e2528a86ee7adc4a9c826b3eeb2ee05c7d682b91924e70dc9b4b8766a49b053595ee80c61f77b7036feb661c5cca1e3256d554b060090b65cc3f061ce3b0177694f6d58eb49b72d6ee6e1c15bae6064e2864f34710902683e830e37fa4be57ff43b05222a2d534b1bede0f659e2fddc7a69c4f6ac86d81b3835b80f7b7e4800db5f57af9117ad7f863f3512a676618a6b581cc57c55fbdc6fb4331f9446c351928c8e46cdc1af4c853c44d462a8d800a5d28dd8f255589c3840fd00621d4354f39de7360082,
  0xc131022f1253ca531a35bb4a927feab869a7f380db043e964ede74fe2140175751280d52ea0adb7fcd1ec871d36c28d98abb2fda97321b5afc6dbf344175ce9344500d2da8a08017962c858d82d7f0e082d3bb72c2106ab1c092b3d163098bebc23d1d35f86c6595e898b4bf7043c97a5d73649a74988dcd0c00d881d8d4ab143b84a758faa33b5cd0ec2a1d4eacd55400634668c76b2111338862d06ed79a8b02747403719bd47896044cbd8eac896b3910613c5f692f8b9a5920359aa0bf32a1baf53d5995ec34a2d68d283c3629d6a6b98bf1c4d80960c1479a2db74c388b50b734ee4ddeefcc9b1603d24600127879d8236216424e3deba648f5295cfc7c290a221c2da291e0398983eedf33df3672214742ef40139c22c244c7f485321923c22dd2bc01af9b22f4e7998a7988113b142cbb8d17de6ef0809c4c813a12f40218b5e32f08cfe0f4ad14e77163de11959f71551894ba069a32d465c32821f385473926cf9ddef4c9253697731cf01737756a6078831b83cbe36a21d3abd0096ccd81bdf583c8aaa92d9d049811d3486943706bab3377cae86666b099cec1da657574ac6b429b619097abe13e1ab341cc4f7c69c55d2f41daba466e250d300663fb8a9992480a2961ac3a330e73cd3912e5c75881b80063157f1f4062623f507a7849803e0fbd55343c51783008ca84e45de9ef20f49b6c6364ebb82d7942f6974e055d67431fab66d6a2851d7273032c74c38e26653f6e39ce530d1bc5569287962824a889492ec2b79c63608c885552922fda236477d2427123842837d35540c89961af7e8c4480e29bb5ef5fae5c15351b282fe2e5606b619162f6ef4faabd17c26200c27426e743f33390c2ace536a45ed4ed8ae455752e936e5227a59b2e9a8efed10a9a54ef9468471eb0624c29b526405203d34425dd765e45812580dedde924c056ae1a2e13480ba12d2dbc7dbab312d19824887c19e44dbb5c5d44fc9c2327d1f2428486076813155eb0bbc3b9fa657b6fda4fe00cfeea6ea6f585caf5a28d2c65ddd05e82ec525e8220b25db654c3c7ddfa4ff753d8ba43e7837d6ea3279816903bff39d2503a25d188ae482e0fa262399c52f834111005f8483b972886479678f7bc2d7ae03bd3f440c0e695597257349ebbbae87628933eb0b220e55994cc21464a97b2394112dd8d8597b4a75784ff2e08f2ecf760c7bf57ad07eab7581e1b0283d76ec0580fb22286e93972f77a818,
  0x948611aff896f558030b04fc3c462927318a064958ad42c456ed1e8ad6cb550bbbe0ec53acd03e7cda1356fef50e0157e1bed56ca86173d882b48b1afac5ce0fedf093395c6d84d88d530b3799ec257125414d6f78dc76627ad456c7768add9d9fc634290347a014dd3408ea449ea729aa4118bd56ad9a5351c5da0a0c5b0f60e036a2495306c95a650ecaa8c263dbdb4936f8aa9050c8b3a574128d262ca4372c83fa373bc3011a88ab1c01052a4a40332f0a112fa6804eea263bccf39b237161aad04a87cc1584c975195cab1c01bedd528704178695c5f84ad64a24155e7889db414e68c9d5d683c863b49ac26b5bbaabfeec0c17c95024a2766da55b900298bbcd8a9ed2ac2db68f16bc2d845ad97cc0f2161619a433209b0080428fd580c029ddbb3b3946d82ba87254ea7737f5efab96bd7f4dcea2e572d36216384d4d82d900340189556c0158b5ba14c74ca3192a07575b63757dc38d882ed4a565aa85c872ccf3cf025a0511000ea42bb1b7fdb05aa82ab5c35cb0604e2a165a50ba8d5359ee36a1d5c97e31e480fd593d7568d84ceb123104d450f12b3fbef602e176fea64d8c25340aa2287ca39646509cf1f34b2f448b4c56184b1c281582d045d0d200463e0b4461854ede85bcc8e5817bee628dcc8bc1a51968604f1d4cbf71e0c72ea81095a2bf016094b9450c6b5368d96ff4dcb59fce25461af290dced3049ccb2aab43cf098b90af9cfe384580db430850e9f27737cca6291dbcfac1b93076fa22aa21816e78446f1a39a016ab595bbd3f2aa5acbeedd7dee680db624b0a59ef9151a876836e9fb49dfa8c716672fda2f4146e918b8369a5660780d130c1d358e072ea21d18a6f38a1c9b08445da3162504ea80a4616dcc081042ac50bbe233ddf7f174681651fb0a8f4c464e2ebb048fdb717845c7ecaf48c78a0aef0f2cf11d92d46d32ee8326991ca4a68329956a212c2c8ef9dbf8ace2113d19c21b15a1ca0564c49aad1cb009e50c0eb7131d69ed62e4cd82a1bfc18e6449a111ac36d816e2d410c5c1981ee845734bfa84b9f3b4e5f0df2860d454c1465e01568db067210ed7627598ef09eec37a47d7d7f612ab14a892e265559a79e0e743824d580d15863d36d660325a770c24ce752469d2a241aea628f9a017c75d816a27b9affa9770520cfe146e73ed07d40432aef2083f3a19536a28b9c771d9a56397eda2ea5a7dbdccc675a9b2e0cb220ee8909b2894f951138,
  0x3afd83b2977c6b119d8b397471dd43b47a6668e9e152c12822db4c116ac8c2c77d621ca8b5f0c579a81714c20534cba1d2e3b54cdb2b6ad3ccd7c1f555059e0686b2eaf60dda02a5bb614f443eaf602b920f25da3a1435b958f2c4cb3574d20d526c733533e14bd591c5191d72f7f032418035714c894a7a93a581d4eeac1e1ae85ada2633e97031b31206485ad1dde050c79586a19c01f1946224b5e6544692f2a0a71a962fa2111a341a06fbfcf8a04b7e6adad7f7a8e88fac8dd3d3f54954f2da7ce0b39a5aa3e2383568ead90db9d365cd4b6d240bb1dcab0fe4b7d1a49d19d5191a5e468e252924656d8824879d086bb45762c96d4994c059ad1e2908a39ab1989d60ef43da5b95102ded98d6eca059114d4d20beb85a2dcddab2ced579687cac95a0902325f5c1a36fdfae86cf382e11f580e1c4e0d8ee96a9359478f9c4d0cc8f96c30899dda232150840a1fd823176247c0de76eca97bb7ea298712e0471849913ae5759df6f10877eca64baecb03713ce946c887d22c527541ea81817bb0e84d7c74db7698afdb82858468610489d8fd08ab6530cf500cf491d38994bcbd13a45e381d712c58b930254ac676a4a6fa74389ae73dc86a07d83a24a66c9424138c285293090c9eaf6c7953b9034c45370fa799815743e4c1294e5cdbb84c1bca97bf64a35e6031838335b6a4f908a089ca6aaa482eb3b2ee9543934f4a084e0504361b797a201d721efa84388772ffc8fe4b0d61cb335ca212eff7fec93308493fbe0bb15b3eaffba83bddb71fcc614bbfc16ec96e6cedee4b4c62731d5351344b3a7e0852243e784fd4d714ae3f5f2b4af5b15f698d713781e3e097ccae234d52822d6aab386e851a81bca04d0d4ca37d6a3229a46f7576d7128eec14036355c9519e760568d19d1d5841a647320e7645364800c5724449b79b3a60e4b1d669a4b1bfb6251fcac2af3c695967086834745a69a10edaa09bbbf70c09c9d93eb5d2a7b7c3d1dd7a7f6c0ddc28e201547cc0301e785bbc626a4d695073946b8ef00a0106d7b5346ef372813b8e3ad8b6909b4cbb5a62b321c833927c116b266642b690b1387c0550b9695110365132663855173a01713def245f375e2ecb1553b699bc115ae61ad44ad3d1d5539000d6ec093e0e244d5149e140467968bf40558faf72cf028af7da0f348c25fda8ba9d92029cc29d85529e90e82b4cdca6803d6d024c4abcd51f54630b55a246393c2a355b2dd2b,
  0x2d2297d4f045c24c5fdad92b93cbabb07e5916dd01093ac3115ba96ed62338b6941c03c4b8626524ed54ce30680d45109d45fa13acbafbfea561c51544f67ba8f00a2ce05c5adbd5da94d225044644b671ced8b31be525d399f3c0f793dc93014c7dbd8a0fa4fc94eb4d2a98371684bc0a6951372f05a14048626b125a1446b2c19bb3e78cef92562dbeff54f193445356cbe2d989664e6431775825758d7b02346ee4e502d2568840f509c80a837904b13f424ed58bae305c4b0393fb09ed766c9613936a3ca4c36421498a192844ceebd41c295ba214199bede4095077d4d5aedd9f442a5839d66a347a8bf376ae138ca1ac40a88a3d845c317404031db8b6e87d0077c2ea2362d0a6b7efcf5dae29b0cc4cb516b853c922ed5aa9fa294c83264e4afd4905d02ed21693810979372c21d1fc730319292ec482d2086e62ae89e5fe18677069eae18d093594015b1dc07b6c0be33a88368d5287b52836368cfe826a6774623e462c4e949626ca016558841904ce0191395756b0a42a816482e6e659cae8c74591348db8ec9cfe7396d6a0ce54e2f63dc873e97c7d9b25ae0ad8e636976e591348b41abd4940ca147aef9b61dc2c03a8296ae90bb0fdb1f39707dbf38fcf323732fc5a780b415960e76b920f35058c4ac5b6ed371b0372169627b76cb18f3dac6640d826940981eed5df7543e33e8ecdd19be17523bd66812b8f7d14fb0e0de556d81fe3609b56aa394670e90c474525c441f5f7a9ddc9118a493fbc7aab4a3325929702add8b03054a6a0fe8ad5976404539d24ac9150e32af45d89585bbe5086c9613beaaa6e1549fdaa46498503e50e0eda30913c7b688a89dd5719ef42e75cd8f78a674e2ea93b69e389d2b18691c77668d977dad6e4ab5bb0d45cc82fd04538fd72a0f35ace33afac2e820a83d18eaf0608d9fbdb19ee132fa19bbe74a1823842ca7c97d2ba11aa263351b5bd7a44acca542357e133af99a59fd353430518957472f32090835d43abda6c08739004a3309a1f97950b9aced9883268a6da748fc7da055dd8aabe9e419f7728c2002d7429d209c6e110caa8aa6d04d520299673c4c4aea48ec840e6d25e0f88a8bc2436295ded8fa427bc804677bcc79135292f6debc2e8682eb939b1d18f53470c5ee49fdfd9bab2889257d41c208727bcf02508ef83ee8f1cdc9df3c1c6edb056b23e5601b2467cef9d8e1357c02b4222cc8326e223c1c12b725484887e4fac2354]
private def topCoeffPage1 : Array ℕ := #[
  0x371d5089472ce4d5c2f6c9c43e956ee0090e4ce1a616dd301a6c6760a16c41d087a0e855e93c78d9ff31dba4f2b22467d527844fac04e3e8e2de67fd2d2a07731af8233bdb1b600f016b10abc974aa30009952de9615a769db3ac7839b1d1110c66ba41bde69d8626b58f771d6cb14d6738db8c58545cb4a84a11f8acc45bc70085ab402b7c6cede053d3c443470fc0d609af2a1c584cb8b86d0b6f0074200f50a325b2a2e1ce7808a7da5e632c81c0131459e09c28953ab6836791b7c7769559ce2fed93972af05d58f62341414ed1609e085d936475fec95d5e46c0394546718a36c7f08e52eb164fda1a361ce4e590b0bbe8e4665060368da922b91d88a1e637bc40f3c13f26f21a773df5faf2eb8ac7c220db8a05162a337695f8514d938418420c049222bf106ec84209dd6360b162e3c78ad823ec943a93f4333afb1767059d16590bf4136c55f1dd150797ebdb341d9e06d439ed83aa66c48e25fc936f24e90fcc555a5511fdb2e8c077c7b3dd6222a74d9588510de65fd310cc10362f2be8d7255208b05a0b820c8cfe26ac35e6da89035476fab83827435116fd3cf93312c65df5b7c8c899dc5c85cf3f3cf4600ddb9843a829a0844213274db0f0d6065adfc16251600aa3a45790094226d3b276b1eca639acc34df05a6d66fe2188ff119f25284e4a44103a282d54e7fdcc4727d7ea161bad8e1530988537fbc212d4cc6100e216d9a66b076ec1ece3d35a25902f6c452f62b03ebc7729ef24a92d2126a94285a296ca0e809d896131d1d1ec1c5439ba927a44422c145ab834490ccdc833af4b636426b1a4c079928215a45556817e8d627ef435f92352ff0dc431f4253e3c045c8d8510bf330b9ef5c6c7549d2fe85f6514f0d6c07a1766d617893eba9a554aaf669c22df94d64b4a36e63fc056fb0c18474ca6cc4710a477ce31ae62041833ba28379d870449a3b0fc6a0c035bf7aa8e9f094a15c84cd28244bda87ac2a3147f86bec2c74ef6dc6d6ecaaaf6dc0506ecaf15ef8dc54d7ab7399047fc45351df5c831a7285cae412a09581a76f4e4e4379812566a153e05b2067a13a683562f3890b573c599693eb54393a5c12648741e724224fa9172d6c0880cec7609c583b74c0ee71d6eab8ff0556ba05ab69e2958c02e91cc2a724b885faab79c1a635f923398afcc0fa4b26f3232b80ca2e3f5ee2d60653f839c5dbc5ed4bdc8822eca729e4b0e402b138c96598d5cec0d265d4bf,
  0x3ad22a48552c49904cf6b0483a22838d016c0c29eabc0cbd7910781b8ca8b28c4dce5604d3a49048baf7ef26709e31c2c87678c91491b02277908a3fb7622d1cf8a25909b133ff638b529709f59f4f6090f5dad135b02c3198a51aee5929412405dd02daa3ea7380d75d7f1a34ff1098f8465961eb38e4715e0e5d1eab79593b3bca49a7bc489aa3ceb1c681bdeb2be0f1f991521c7eceb63f76a2cadf35a17907504e49c14f27116e04da50bb5510e7296ae7e0d17d36c5300d1d645dd5312f3923fc42b8af830d51ffb02e40853568d7b38330a43d0ba1f074ff714f38176e05bdc59fc4e14c641d03387e08990d1ab3d2779d34592c0cc5c38957b1901f99f229965af2854c6f07cd440914ff8d8a86eaa0e0bb2ca750cce4424acb208d22397e49a539fe749c735ce76bdf03a84cc318c2fe0a1185d5f219cd49988a1176d692fb8502caa22d46ed2991364eae32f6191b3bbfc342802e47b480d66448c3f0ab23c9643392c2c7718eea099e1fe360c1780c5129d820e99e4a38a52ed40ac64cb3c96c174a72668c104a4c625d307945c5264e6047b0d0d9b98faab530bb2a6d093e3a54ad33257c26697e85ac160e58c0d4c80562b5d2e4adf09023b7adcb6b8db01042aa46233b53d3262d24e9d1b7fb6c9cbf02912ce54a0bcbf24558b2f620ca53ad45b8f9b33c6a9986040b136ce37dcc875b095b8046ca6c7a955a2b683ea5ad2483299172218ba6258e51ba4c2170f40535664c319143ab6915aa8124e9f1259290a442a770cc1c2e843c0171a1e1123c2adc4a87807380b29d913c648c103f55b352340fda85c2082e37f50b20df401c23b0536279954584c73db8f83fb2880aae00a650ec92268ceadd2433afb4286abecfb673477e74936138876e676cd3576a5d976b5ec0a0c9c9b8037b10b6dab46f702320d6d38ae0db12568b20cd831c515b3cf049f6304625eca4a04f077168e0e4f4f1f557d18b3b510d801e60fef481239b559781474f17a43db1ad5ac736dc233bb67f8972dabcd847013c8e5f05732c97344985dd59dd5e927160a8a10c9b32e6e561690cd9af23300d11a29e0aeb59140e66b49de0392f191d605c7a23ac372928a08534abb655a6ffe0b136d2d7a7e03152d094c93c64a0718b585521a1972559a84c9cf1ca056151768a918bc521d302940d02266f716737c65677d0d490de01fc398f032238a79161eb83dc85e5067753d2647031b3710d248b7a022d,
  0x2f4b0a20a19ddc4138d2d6104c664da320169911222ca03a228a95ea506a17412d9e6d4dc9acc956f2282808822a44760d30dd0e9d65702b84efd5e405d9032f7f85c1b58d116b3130944bdd0e1fc8d89dad0afb03b68704dbeebd7f30ccc37665c5e6218d0b2e6e48aa5aae0a0c130b5baa24d751978d3bb6b910500735eb4a6646af6cec85ba0d9a8748de0248709d8654c655c9144aaa10fcb99553d2f744c7576060a3d60b386c143699c5fc335832c454ed8c43b2d06ae1538afa8060e184d25883c06ff82cd5af854c1b9966ed0874acc272317b0e1f5d46b562cf666c02a78d49f53e764cf143ba08ac7dc95db57789ccf38e1acd7deb59e922a7c52af8993c063b077a98331bee9c07c84685957d4da8f7c0e6f38fe6515ab123178140ed28c15310fa3dd589afc2305a069effda4c69e4a62594aa23ee5b442b295dccd01aff912a6ed7a16e49d569d90e65b1d5dbcbd96254dc679c43447e5b040084f3c232a2108388250c80ae16ad760c403bb8281a828ec39511a0940d9f3dd92827b279b04d5b6f506713f0f93058c1424459a29148b464af43d4d07aab91a32121826912b57672b16e739132a3ea4ff9d7bc9bd030e4ac791aabe568ad487d656287df6df68e11ebc59fc557048aaeaea2c2c1a679eec39343f6afc9fb680c08632316ed54556c2cc0a9d7910f0110ad310e321afc2abc31a76ba90c8529ca0aaeff2cd40255db1ea3152ffe12a5241a8bee1c2bf9e30414e59ec65779b92a54127e12dea919942c08410047055e21b6fefc9236bdf5d0c1e60f806a1f422600258107a0e2fc0ba04324766f72f2efb4a6b06a1537112a8785b17656a631e33ff9ea6e4849af92bb8c3a67197edc4147b766aa59dcace25b20d032e539756288c9bf5fd805990919076c95c2ab1576f7fcceaa3c5447a510980863efb7060fa103f007314f74ef702caa39f24022e359deaf716f3d550996800dc475147b98e4c45c066ab5bdbb6cf58b08d58edeb1231aa1a857706b29c258c549f9ca24afbc888ea0ae9bdce0036e6c1aa8cf0d3b4bc3451ce403dc10edeb2c8de7329c7a0a4e811a92624856a7085ffe21057f72f3ec715c1e13800fd4da41a1d3726ca0eb03799b158e2999d684cb6d35257e72c93a4256c7237f8df9ddef74fe9eccecc820f0eb08238b539a2d116f3c94fc043673b0b7a785baa43dabda45206674990b540226704190aa066f61e85e59d8580052eb2ef8b925]
private def topCoeffPages : Array (Array ℕ) := #[topCoeffPage0,topCoeffPage1]
private def topCoeff (i : ℕ) : ℕ := ((topCoeffPages[i/8]?).getD #[])[i%8]?.getD 0
private def leadingRowsAt (index : ℕ) : Prop := rowOK data.radix 24943 483 473 (data.digit (topCoeff index)) data.ordinaryWide (oneAt (462+index))=true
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
private theorem leadingRows (i : Fin 11) : rowOK data.radix 24943 483 473 (data.digit (topCoeff i.val)) data.ordinaryWide (oneAt (462+i.val))=true := by
  simpa only [leadingRowsAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append leadingRowsFrom0 leadingRowsFrom2) (rowRange_append leadingRowsFrom4 leadingRowsFrom6)) (rowRange_append leadingRowsFrom8 leadingRowsFrom10)) i)
private def coefficientRows : Matrix (Fin 11) (Fin 483) (ZMod 24943) :=
  fun i d => data.digit (topCoeff i.val) d.val
private theorem ordinaryInjective :
    Function.Injective (ordinary (64 : ZMod 24943) data.color data.normal 43).mulVec := by
  let x := fun d : Fin 483 => ((64 : ZMod 24943)^data.color d)⁻¹
  have phases (i j : ℕ) : (((64 : ZMod 24943)^(i*j))⁻¹)=(((64 : ZMod 24943)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (64 : ZMod 24943) data.color data.normal 43=
      Friedland430Leading.samples x data.normal 43 := by
    ext d tl
    change ((64 : ZMod 24943)^(tl.1.val*data.color d))⁻¹ * _ = ((64 ^ data.color d : ZMod 24943)⁻¹)^tl.1.val * _
    rw [phases]
  rw [shape]
  apply Friedland430Leading.from_last x data.normal 43 coefficientRows
  intro i t j
  let u : Fin 43 × Fin 11 := (t,j)
  have eq := row_sound light.room (data.digit (topCoeff i.val)) _ _ (data.scalarRow 0)
    (fun d => data.digit_le _ d.val) (fun d v => data.row_le _ d.val v.val)
    prep (leadingRows i) ⟨flat u,flat_lt u⟩
  have slot : 462+i.val=flat u ↔ t.val+1=43 ∧ i=j := by
    change 462+i.val=t.val*11+j.val ↔ _
    constructor
    · intro ht
      exact ⟨by omega, Fin.ext (by omega)⟩
    · rintro ⟨ht,rfl⟩
      omega
  change (∑ d,coefficientRows i d * Friedland430Leading.samples x data.normal 43 d u)=_
  simpa only [coefficientRows,Friedland430Leading.samples,Matrix.of_apply,x,
    data.row_cast 64 rootChecks.2 rootChecks.1,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq
private def packet5x0Coeffs (_ : ℕ) : ℕ := 0
private def packet5x0Inv (_ : ℕ) : ℕ := 0
private def packet5x0 : Packet data 5 0 where
  shareDepth := 0
  quotientDepth := 0
  phases := fun i => packPowers (nodeAt i) 0 (data.inversePower (215*data.colors i))
  weights := fun _ => 0x0
  rawRows := packet5x0Coeffs
  quotientRows := packet5x0Coeffs
  leftRows := packet5x0Inv
private theorem packet5x0S : ∀ i : Fin 483,packet5x0.sharedWide i.val=encode data.radix 0 (data.scalarRow 215 i.val) := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0Q : ∀ i : Fin 50,packet5x0.quotientWide i.val=encode data.radix 0 (packet5x0.quotientAt i.val) := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0R : ∀ i : Fin 50,rowOK data.radix 24943 483 0 (Packet.scaledAt data i.val) packet5x0.sharedWide (data.digit (packet5x0.rawRows i.val))=true := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0I : ∀ i : Fin 0,rowOK data.radix 24943 50 0 (data.digit (packet5x0.leftRows i.val)) packet5x0.quotientWide (oneAt i.val)=true := by
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x0Good : packet5x0.Good := ⟨by decide +kernel,packet5x0S,packet5x0Q,packet5x0R,packet5x0I⟩
private def packet5x4CoeffsPage0 : Array ℕ := #[
  0x195c1eed76606f5b33ae6baf7333908cbc40095684b395cc8a455d234a5a9fd50f1cbde48c470636eb941d61612ac10bbe4250484212146f28519149866eae6534bd1de0cf700e6a54d8d10e5a54cc9401ab0,
  0x740370ad2c7b1689ea4a575fb5424db8c0f80696658e754a61fe5ec6aaeb8c6cc75d761a73c867b49657f3a36cb3ff262ab17a00c6e490152cb91501576aec51736c42e6a696d3d72398ae877a79a8dd49d8e,
  0xbef84ed1a6ebca302f33074af32cb675f10de155f518b4dce0bcc3284537755b39c57b98e629d37000e326cfd901f3000b08dcedf2ed4a4980703daf5d30a381c3fad25a6dc59c25e7a80aae4e2592f579c2e,
  0x9676f09963105772f3f1089be42553678a9ca544fc686aa6972983d9c97797fcc6225a11d3515272b507f313a25fb42769ace16857e26420896e03d72c637eaa9bfdc5196a71f2437614245ceee2f4e1f1a50,
  0x7d689f4d9b611ba2cf4f4360c8500b5684342a0a79d686e7576cc2b12601210639299dbcfb76c3acb4248052b1404b1224c21844e81e3170dc432582016c9f008af97601483670225993a099eaadbcb87192e,
  0x831ea19e04f272786dae41e7e981ec6fec892425a3fb3b9c25f2695dd22b578cc6602849a400df8f29273b822f99714c6026b4ddc1d98dfe2f50b07c0772b8c42179c635cd62d1de25c04d5342a78a1cf0fd2,
  0x21d277fd49109079f5f5499f7b534b8a8e610c58200c28b7f5d9edc42d4cad8c740d8e5be23587358b443a058b10cd1d88b3e5f62992e34822ca17b9be55726453c0160562b73a9f625c2102ac310853d3f83,
  0x710ef5de37f2020a6b62f64937b15e92414122f57afc95bb7376d5181acb2a1951507520541042c2b954bd4aeb9cde4805c7dcb0e8cb892ac6c5289762a0feb6db9c1603210695cae30d4103bcfd725181edb]
private def packet5x4CoeffsPage1 : Array ℕ := #[
  0xe1a023565db0ea82d877ac9c89a6a11f0312d73411119f3629689f001e711fa16d61cf09a06ab0d86d4fbd2260d420fbc7b90172bb282c864052bd1a02315a68609aebc0666d0ab9ba89784ecf4a6e9bbbb8,
  0x6178a001907dbf38002ad4c9f48aeb500b0b3519584c205d840f9ecad271b990f6dce012d8c610582b5cb78d6c1017191eb1d1a908cff0d71e73143b4f88e8720e106fd7a8f4c1d70ca74f3b3c6cd47e3496f,
  0x8148fff44a72661c1d501aeca760373d524fd10fdc1d7a40ea72d54488c02ebf723127a1dbbb7ae0f72e8a847c210a7bacb592a6c001f273565e3ac143ecea2dc8a1d0697dec9a045a36c60de74700ecd450a,
  0xad5ead4cfa4a4666a0cf35081620fba13516549cdca377c54cebda51b638be16c3b1bfe316b82ef504c27289a174dc74e99fc2f3c8e0756c2a1b84b392fce656bf82e1a380c6aa56ad30ea638c3ad181b5bfc,
  0x4034ff5c07744c20d36a74e4379c7474bc3cee5965af39550ad813001bcabb6d66e420d394085ae461886290145a5d768055a9f323c3f32598f4143ea0fec1b26268206348a385422cab66bd8c0be5e6e0b39,
  0x174a62b6363b23885333a18f403c9c7db8ab0db17513729231916eab253c1750988231bbf2ba13b106c7ad55b7bd84abe2c402e6d7e2157c14922c4a40d416d9a42df0c59b6c095160dda45c8902dccd35920,
  0x68d8bcd299a834b193e09d4dc7057e415c28ad8d4b16e55bef21d61994a66e8313eb0a7a3beb9808c62f5aa53078881548ac52e9a1b14d5e80fdc9091fda2361e4d8a2449dd817c99fb37294251d2ae0edab3,
  0x95876990e2a4a3382aad1a8c5b60c9693d018e1712c6979094d2d0d2900b257d14eceffdf51011c4b6d88022442c6e3c1d2d9a41e69da0e49f16811987620c29fafa029843a43c0339c44f7a766cc19f7b47b]
private def packet5x4CoeffsPage2 : Array ℕ := #[
  0x41eca5e8c8f44b895d63c59836044b47be84e472536ff621c79b9aa33b13bdaa4d4ae014921013e3670fe8075cbe574432e60d1b76ff4fcdc86f945c089cf4b1a734456810414ce2b31724253c0ac059a96bb,
  0xa79057dd7d1dd08767692d48ec43a4596c2e930160a234c3c36500711c41695ee1ad7a287ee16f12b78f01922477434622370c7850f8f7cd590ba1bf10a03db863d16908e4493170735746569d69fd8f70702,
  0x2f8b3fd4c0f0e6a8f02a8c0b9c113f87d33942cd8bd70ac7488e45adb33b6746066a976bd5cb41a74b5f26c57a173030681b1ac3e67885400ef2481a69b6667691ac7517cb8333a87a1f23bc131c0f031b17b,
  0x4c1c08dd8adb3b9beef3addfa7950a5939386438cd244c2790c32328c2c5a98d1b08676d7af4dcc5b322a00ee086100414cb44bf080ee127ed921aad68685e618cadde207b47b902cc57a79b0471505a91da8,
  0xa2fed7889068acfb7b698f9ff7cbe39272f100c5041d80a8c739dfdd5c7bb5831858584d5c1a4e15bcdc9213cd700c90521c2bd11b53cc6d60a13b3e065f19eed8a3c3c06270364478ae3abbac58d20e325f0,
  0x61dc43582c1348272fcdbf820889731f1116dc05e9419bf154acce9eb8887bc4439a8a0d6eab4e90f0d104aa60656e4422157a32c806f7e2613234edbde90d05aa859d87080dfd427431e4143c637a0ecc636,
  0xb0554164110380b1d43256d99f0aa29baa6068d83222baab65e0a06625f2138555b0cbbb6435aea9a858b92e1c4dad1f5c312098340f415a8d66caa22877298418ec3dc875a9861f9d14705dea13145dc95ff,
  0x90a0fb61c7888abab3eebd620dcbd33d8e3e0017b08364bb97e3066383d8af05492aad2d0e984317cf678b1ab49de099c637e0c689b431326e610c751368a094786616b56c4dd08b3211a690b8cd4d981430a]
private def packet5x4CoeffsPage3 : Array ℕ := #[
  0x34bd236e07e26fe5e6d7eac0241073b0bc3f4513ca5747d757f054d7cb8cabb050ca8491b8eaf1003048b50f929dec8b4547eb422b231511422890ba7ab40e5dd563715a33ea5592b4bd5bbe25338867e2bbb,
  0x4166d4be8a3b865bf069e2001bad8c7dbb1172e3485d17b892b496c258e98dd67f3507a938f65db7a11e11c17ea0f946b4f7b5b00bb9cdf9a73a1bb3829c60c490fb84dbe8219dcc4bc839563225fe6d8a184,
  0x48a8b6c2517406943361929f27a6faa4d24a41a9b5a493f196ecc2104c02829d24c5a26d0147540f5c15393f425360b0b5d55b787004425fcb7cb09014c70950aa944cc9a010d747cc06546feb6baee2cb49f,
  0xaca45ca4b68af77bbcc3fa9cc944c5685e9e8c8fc2bb5053d310ec1e25bb50c727b85382e96af5cf661e54bd0a839cc544e00c44ca93cffc19c5c754a17d6c42c06d664b07c9564bb7d9aa896ce79a4a3d0db,
  0x3da324c0c1c1979807af1d13a1b0fa83da4d9e7c1b3b0ad2e4ca254a49273e9220883743f79b2f2a24e39db0727920d21a1bc466063e0cb0e0703ff9aca4fa38d0ed1ed88793f6c2b3a50197f69bdf0438dd3,
  0x2bec057d9b81b35406e402ec4dc32e697aface2afb00c67aad8b8c39209b5b7781854eca7f8025864cde3c4e2d66364f6060acd8501a81f98df3babb1c54a37db4aaa07725b4ab634fa10806830a85abf95da,
  0x5a9526422dd87f6485f74b9cb25c0b85eee8bcae33dce80b202f229bcaa605791026ee54cb67abc1e1ca80a4f63faa8f8a63bdffb04e1224a8feba68191d67f8183135506e6cc9a661315d07d8bff2c439a18,
  0x784af2bc3715c4cadad53e6eee30f6221ac924d77a4bb5cab01cc28500e021d7045aee215ec82dc9d4896112977d9e3609a5f2b0e68906630453023c7ee333e9ed21e7267646870eadaad93c9185618a8dc57]
private def packet5x4CoeffsPage4 : Array ℕ := #[
  0x24c373fd9f787a87f72df7e25a95e4758d732c8b047906e32dcf666ad46c11d112697b236f08d9a9d26028a1647e28a4e5b2d56f9a665829deb75c4313dab545e2eadbf69a8d2b2a4a11196546354c90bdd03,
  0x920c4a517b4e607a9cd932fea06864b161cf8515a43329c88fb51b4bb66583375ded6a407e2eed5a2a07bbf4e6ce22895f89a7f92b9a5c5a4fe0e9e7eae465e9ddd70fa30a7d149622a5b1338080d3d51761,
  0x6dcccd19922263d4a52219874a1eb06ae546d247a2c273af25cd2e1f10260496075527cafd762a4f6c5fb204c0b91f0e2a161cc78b04f83624c3869c2f36154d0dd99c9185f49bae4844814d9861b67783f42,
  0x49ff1a75a5fd9df915725b420d2edb96e3213242db65148474905cb341a9284e8d024294f848e3c9c9a2aa189d6607851acb9b163090849b9f25928c454686d4e48a9f33a2ec750a6558e8af7a63e914cc04e,
  0x690b345a0a2b27e663af8a1aaadc134f5ca4f91f3b781300970a44f2448241bb2924245cbb645e12ad69fc3b2ba8f6042e365814065b06e1da345cb68604a6aeef9542841652b9cad8a5c93f7a287c3c1ccc1,
  0x6c68c336d4fd03059e86572cd209cf7730d36110022a23700a62ef63d8b05718dd7906e568e004f6de2e57ba152ff751251c049d758b681c26361f42bf4d0c7c83bb17f3a28f8e8892154a5318e5429d72abc,
  0x9c1a1772b1c99cd186818fae12aa4a1b352c86e6c843573ca37606583dcaac10dd3c8e9bb597865093682939d11c9011947fdc5161da823f5b7fb4ae3cd50738b2bb43f8611276e46e5af658272496c428256,
  0x6b0867d5e0e8d0676851a59b60b6464ef32d6062f2a887d14c6e4235914326d96b9985532c313dd39d498caeea443a65d8224bfc088615fb0d98cf3073ac84a535bd9528b36867287556a4147694a425d5264]
private def packet5x4CoeffsPage5 : Array ℕ := #[
  0x4c5001d91f83d2e2a53343c67cc18d76ec28812634f645d065495c0f1510689a93105f92006670d32bd7de8b36800546991afc57f0fcc8f0806dc15550861b4511aa6259920b1dcf8d86c0619f3d3d05bbd75,
  0xbb6ace95ef881f64df4abfc42ea4536a8b45f542730baa6054c285e482c2a95d6952c0fc3bb2632bcb168a1ce002e299ca2db21a352fac87260cb7048910e2a95c9c9401109038e91902e7968c344aa038c54,
  0x867b7189918587757dad000872af3a71107172040cc74271683a0c1a97a6941ac3a963ddc7e6ee862b0e0d84cc1ecb4c74020873c7f8b7a38d921d230e250eb9a423cc735e4dbb464045e3270a56a66d5c488,
  0x462cf2d521414a0355a499189e87c210bf72b56ba497d01c15725a904f2f06db67cd8e5a90990e734acb3c816135bb3c3af739a606b49829a37c39e4b5e4547220686d36eb8858cc5bd4927c78dc5a7a48751,
  0x31741c14bf73307a228657df89ac60bc297b2ed775351176b14404e4860b0cc126f646da7ad3790eb4e61051a0a18a56753c93dcb08361e02ca254018444290139dbf87ade17bd708d4681576234b24271e11,
  0x67d0567dbb330f5b8272f115244adda1e30c99888b304ac1825412df0b24863e16ea688456024f33f25a2c173f15728734ed919f29c49537df35a27004c52720c725d593bc109b5da754a8a45ac681ecd5aec,
  0xa4ab22b1021b88763b84354ecda24554272ca516b963ab89e63d2244acce144e441aec5aabf6064962ac818d687b68d4daae3a504a66b1f891989b2029f783e51c903a49042436a754086267a402626fa4440,
  0xccaf5a505c9ccc3f981eb667e2553087b520d634015083a27066049b65028f66d9efc351b7480ebcac59f03473f2a6da0b1d15b101d56c2aa55afaf8842b37e05bdc0f699b0c1c826ce7638dd0e6506043f1]
private def packet5x4CoeffsPage6 : Array ℕ := #[
  0x21ff6cfacdcd0fb83972fadb73cee64f7683fd7242f9e5d6b65eac6ce159bfc45de8b0a2564b7e734ddf91871892d778ae8bd03492ed14314a8d0c1784e2f22c7e343b343403d89c5d54b9bac295b5d4e4ced,
  0x95b2290d2154a0c15fca8d9d0053a410c31f10733840966acbf317ffae329c90539d5568962bb1e28d8b53c8fd1bb0e256a3c95ed420740781c53b0fba2d5dc2d864adab0f0dec6f67b8a1af560776c36cd11]
private def packet5x4CoeffsPages : Array (Array ℕ) := #[packet5x4CoeffsPage0,packet5x4CoeffsPage1,packet5x4CoeffsPage2,packet5x4CoeffsPage3,packet5x4CoeffsPage4,packet5x4CoeffsPage5,packet5x4CoeffsPage6]
private def packet5x4Coeffs (i : ℕ) : ℕ := ((packet5x4CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x4InvPage0 : Array ℕ := #[
  0x22b2c2e2830dd81704aa601289acfcb53a1cc0565b0484bc90cf98ed012643a4ece0a6ecde9b0ce5e7c4a530046ea785852afd777bba14bed7b44bb6233628d5405142e03681c3cd9e21ed020551d421d2fb2,
  0x526b1948d1cbe004b052a3c57d8da23ebadca042fa03abf94d5e284ac42401527c1091ae0b5b71c5e78b48c3869cb26abea6f5e0eb7326b79db8ad4d7446d18e8ac375753d0ab6035fc56945cd1062c99db22,
  0x2a6e8df892796f75a0c5cb80bdd39c88b537faefec8a3bf4cee8697b0b439b3e2e09de1cc241b436a2dec20ebd221d74448d5bff34e58dd5c3d72f1db22a81ae6ee35986cfa5f45a88a3eb50247b20649a1dc,
  0x4db6b1ea26d8ca59c9d0d0a2832c45243d64526442cd25099595d3b7372b5726abd98015604ba85253cf08df3024b38185e7bb627216c47d45e63ce4b13eeec14b3139846a2b1d8b243e092970979578b5f67,
  0xaef68a7c498432d636f77bc08c4baa36c635ca4fe302f70314f9a17b8a6f66288f91d4c5b9e2b0e8df957e056dadb14a96d11cbdbabe28e32558d2be827837d0ecd00c249494525f0886cf188d0c1cbcc316b,
  0xb08e9d70f784459b6f287369479efc70a032a0af7094814722252b7a86c24f93318ddc9323d00ef72e4006c625b554920ea0dd5d4021c77ce0188d6605471316dbc46631490def809b114f4e1e31a07080033,
  0xa80b6c4250db3c10b4c525d246165f2124c5f5bfb3d8448c7723c83ccc3e22de370633e3ab698f6d2d83efe1670d580365ef0c169a37f7dece2533ed9d7b5c06ca9e06b6dfe8c0042130d58ace474c3672713,
  0x4e127e6a7cbdb295694e1c23428e2a59a0d5e2455c29e0d267f39aa0aa2e052e2850033400e2b7c8a620bc870a42d60c950681a9470a2aaa6a9436552a424244b6f5e68b7e2b7347634fea87a4c22ed6056a5]
private def packet5x4InvPage1 : Array ℕ := #[
  0x9bbadbd6a688fdc596d8171db79336ade814507fc85131998eb96b6239571e6cc29300cd782975a1af2052de9a674a423832a96286dd81ed042e0f9892c8e49c481173217d73381a343c74ad069b0ed033cfd,
  0x47e507da36cc0bb680a84f904c2c3ac0508d226c2ab7e6f0f304083eb240aa036e842d4a230576b4d0cbab59afb41b724962154483fb04fe482b43796a642258d6b1467693415adee805b95fc2b319b125ef7,
  0x4ab6192215ad8e5ac86e7e425a59108faa43b28ff2cd665f32ac9620e02c1ee6da64e1d54c855025a2127d0d781e81485d85b35293921695db61221c8aaf5794363ad82b20f02494ba83558dc616a15edc619,
  0x170b1792160d3141b920d4eeba49325eaa4d3145921160ac6c9b22c4608b865d3b23087cba7774d7424ba5e0b94662ace8fc60a7c63fd32bcdfac026032c1a5dac5613f9c8f72cef769063b04d3252b5f91e5,
  0xae6697458b7246472637f1ca48b803502ad5e196fda9fb8928a1dbf828364d0708841aec03314677f304dae0e0bf9ab6d23aec40d849d846ee531217a33559b21eaba0a92f35111b390ebd84eeded13e9441c,
  0x3d6c4dadfe2a9cd39f60259c84991aaa271c11f4eb96337633d480a704d5400e367162c3cd8899a1354212804170d83b91edbd3a4191a00f8d46b9c14628ad4c76189e22c6257ec51adbe0601afd1ca728c53,
  0x177eee05b2e492f50f67ed2ba74c2b1750b2b67739d030f7918f5c4d04b125e3694a1ab180976a0e9203462875b6816a048d2a5a51fa81e2cb80431d9678cfd05a0b46417392f7eb7d096c6244da709854d0d,
  0xb074887db369447161e5e85ee215fc996cf7d8356c58d19493332f33054e412a0dc41dbc9edc17cb818017a2a098ec5af148ea47c875566663cf614c85535d701e7216f34b68e5c1b387902a8d0594ff3c66f]
private def packet5x4InvPage2 : Array ℕ := #[
  0x1142203148f5df6beca460e36a2248a5bc3fb8757b3f71b482ff8bb099933f8b4cb8c783fb6989f1d5ce97b0771d4a30255334af7821353b0254d77312f012f103bb06377a236b6b2fdfd815c6fac031e5960,
  0x26a619982e559a03810316c878968f7d0e279d137a4c3ab30339c2b41252a37b57e0034ba31b11af1546bd35e89bee8fd8ee1d7a098ea443e161dde05f6848b19a537e4c01569fa3f02516c1749e6d7cfaa2d,
  0x4050de74c15bf420a63427cc51824d5d7cff7802e06faaeb4725aec359d08033008d192d74928729bfdd34ad693928b66a2604da32e247d3cf7bd1a07f376850c31b2d15b06c1fcc5cc6fa3686a6c4949c95d,
  0x750b544e34792f7646544c215f04a238fe863cdbea23ba7d8bd065d6ca836b3d3e28ea28d209d235f00ca7421f76f018555cbc80533a55966712b107444366f4c1f22838c1505398063903811c82fdf341099,
  0x40be03dd090d31e2c5f5d7d62784a96988f26cee9cbc203aa6faaee208050bf318643f722a08a0e817873f24425618a90d314bc724c0a64d134a5eb5204882cdead5e784b3b6c9da8bccbe0b445c8e179b33a,
  0xa71ca8a1803478040525e55116143414ef7dadf692aaa5fb9592119688aa20bb71f641b1e625c406320b4c82eb788a22fa6f99c0f8f2a98554a1d2175524e2a4e5390593cf85bde9b958e03fc43282f602b42,
  0xafacb9218f3060db60c2134d62a85ba8c8ae8d0e315180c10cd30c98da5a9521185a96a004fbead0bd46d3360e02c2b34826836f23fbf56a6f8b3fc144275b18f5b0b9835b239842ccdfc1ba8a26edd7a4721,
  0xf8eebb4fc1976ba4f63de2d3e10b544128ccdc195b2b41deec82193a1464b415cfa02592059aa21b48906d0fb54f438a1a173840496a7094098cbbf302d4c9709551db804b758956a418c7a3d1c59fba386c]
private def packet5x4InvPage3 : Array ℕ := #[
  0x361e86922643ce8207678bc34c806fa834ad653428d108da54c8d1ae2a96072780a198dcd6e0fb8a5ff00f00bbb2be7fc23e4cd5465a981b6f4b2bf0aee2cab20bc294d532af176041213280522ca5cab8ffe,
  0x6c88c0bda048edea70ecf586be30223b7044718ca2be563f2f731ef71efa8ce0084a9124ce9367ececa0038fd66822ba1c67a45a931563f943f303fa9dcedcb9f58cf7f7e5c59ba9e60f1ab5acaf743c95272,
  0x50742f35cc9dd6e55f89bfe652157766fe523000844105125089dbe9bbc42ac222392df225bb50c0fbd902b5171e892e99ac10c1f1e6516f1b7ec75507ee95858a4af84891b59254ebbb82b31020a2ae09f3d,
  0x8f8548d417405ed1d7245502d55d41aee71108f49bf78c29b7a16b12c68e14d344a01771d8530e8da397af24d1be46729582a8a260330d718d15991b66c3648115c276a21e82618c86221f23e67eb804a2622,
  0x781693a0845aac1371e61de652a7d26aec53a1ef5b1cba13e2ea91ff9e68c0088074adb2e392e5e73d6f0ad1272bbcea640b16115497e661d67b3e7f266e218e2f606c08433841a31a13a66270c6c294f0b2f,
  0x4d4567e4be7d7af95d818e9f13abf824b6feccaf5df8390ff58b9bdb47a171bf59aa5a4c751b96b48623e834e960060784ac809dd4bf941183d6c65e214493cea31de6b806046e416d1e8313ead54a5ede0d8,
  0x3eaa6788ecf50f80c3284c99f5c0752df61ca97c53096a0bf11ec00e58303cc91d6638a43e033269e725fe21cb7cdf73c47dc20903e981c24e375d5abceee485008460544554151d3249f0884d55f53e30b71,
  0x25bf5c31ebfb0280cd75a3e8721b44a36b826967809e1544f7a90771d448171a9f29e0d5c2b0bf0b11c9199a3e74f4fb94039593b808c3cd5da7d0ff033826e2106894783c78211d69afd87d5037e971dc811]
private def packet5x4InvPage4 : Array ℕ := #[
  0x4ea2476299b04712727e962ea81a5416a15c909e09c093da7d81f6a1f7b39f74c559185a34131c222f037b8852b844bc205d910c625560cae28d2170fff0ccd200ac765bba14bd2858ea7bd928054ede1e0d,
  0xaccd595d96830a66ba660d50831c2f2aaa9a7acdb2dc55c1d7659dfd97f7a4e527c010482977ab4213e7c1dbf8b7c32c82a62279f2ea13adc4b7ba276b20c87100107ebb1ac293c7f2bf6c30ca07753d25d47,
  0x75ec49a912c365d96c89a9112184554a90f2d6739081b2de1151d367d26b8d1e35307b7046aa262fe1eefe44c066d852be6fae13d4ca5692cf52b655655968ddb5b253d4ec0c9bd6415d5e0114bced58e3b48,
  0x9b721aba63130ad939b69ace51572d422a9fca99d4625124e157ad9fd84719d133af001ac5600b24658549a143a7936306731b78102bd4399516a41e3a3a5e96ba795a302d11979a0b29e9437ed5aae211116,
  0x529c4dfa330925fabd6a60cf33af8e0d2e5886ffb589226b48dda9725732389b12fb0001b0171d0f71df05311697dccfa1c5853da86d0debcc661056b88130e4a69d55a319c884ccf4c6c97c4a89d1c023a7e,
  0x615680e2073593bbede84ee1ad47b55eab01ad3944fed4798096077694d81cd75e36f37605c2ddaa0c0c3cd61349a13a2267a0b485c92700894329cb3ae636e854634a33f48bd19e1417f98d2e21d29ba3658,
  0x6384363c97527b8b8ec956c95d4770a6f07760a2d0170bb7cf8a1f28bcf08a28ed5045690896fbd1e662efd20f0b3768ac8e08b860e9e0ba1c7e46d1a6567c711fc04d3a99d7d0513f41f53ac64f3a89b22f1,
  0x846116c53c450966a64bf097fe32a7b93d4444a3dcc17053f4515f5028592b3eb048ac9b32ba1ccda52bb225f7b86494ce9a10cb7c0b9349a89cd4253d107b8255e161990d9666de161a08b0daa9f0fc9b840]
private def packet5x4InvPage5 : Array ℕ := #[
  0x32beb7c4b4ca16567b501d27615e9d950977617bd4e23b3314aec4cf20d4aa18715d9914a6c65e42bd50c5bfc328c6a3ba04fd10e7a6f6ed89239b4485826361dd380776af57319d3502d3b6e20fda19f9885,
  0x781459369ffb14e1e8573ad20e20de563af7694408d2843fe10626871871467e1865100c85c0f12789a0178bed4ca527f5c5b2155ac96435a9d78dc58ce803d094a14aa4fecb47d53e51aa08494806c108381,
  0x61dc5a35c28d21e2fa033c99db161f226b377f069ad2d4e9e019866dc2447d04d5c97ab146e95f1373039397afc22edddca04140366601de8e859c266374e3a295e2a890e5ee4e606b174c13e72a2a88ba65b,
  0xc06570b20a60292998d6955c7c8b91a016f9650c4c2f3582b30f637c9ea9883c9ddc8fe0e35b16f0ef8357a8dc4c1b02d9b672e828bf74881e99064348f4e8f2bd3b8a4476cbba48b4a736a80a908dea8c3c2]
private def packet5x4InvPages : Array (Array ℕ) := #[packet5x4InvPage0,packet5x4InvPage1,packet5x4InvPage2,packet5x4InvPage3,packet5x4InvPage4,packet5x4InvPage5]
private def packet5x4Inv (i : ℕ) : ℕ := ((packet5x4InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x4 : Packet data 5 4 where
  shareDepth := 2
  quotientDepth := 6
  phases := fun i => packPowers (nodeAt i) 4 (data.inversePower (215*data.colors i))
  weights := fun _ => 0x200040008001
  rawRows := packet5x4Coeffs
  quotientRows := packet5x4Coeffs
  leftRows := packet5x4Inv
private def packet5x4SAt (index : ℕ) : Prop := packet5x4.sharedWide index=encode data.radix 44 (data.scalarRow 215 index)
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
private theorem packet5x4SFrom480 : RowRange packet5x4SAt 480 3 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4S (i : Fin 483) : packet5x4.sharedWide i.val=encode data.radix 44 (data.scalarRow 215 i.val) := by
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
private def packet5x4RAt (index : ℕ) : Prop := rowOK data.radix 24943 483 44 (Packet.scaledAt data index) packet5x4.sharedWide (data.digit (packet5x4.rawRows index))=true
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
private theorem packet5x4R (i : Fin 50) : rowOK data.radix 24943 483 44 (Packet.scaledAt data i.val) packet5x4.sharedWide (data.digit (packet5x4.rawRows i.val))=true := by
  simpa only [packet5x4RAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4RFrom0 packet5x4RFrom6) (rowRange_append packet5x4RFrom12 packet5x4RFrom18)) (rowRange_append (rowRange_append packet5x4RFrom24 packet5x4RFrom30) (rowRange_append packet5x4RFrom36 packet5x4RFrom42))) packet5x4RFrom48) i)
private def packet5x4IAt (index : ℕ) : Prop := rowOK data.radix 24943 50 44 (data.digit (packet5x4.leftRows index)) packet5x4.quotientWide (oneAt index)=true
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
private theorem packet5x4I (i : Fin 44) : rowOK data.radix 24943 50 44 (data.digit (packet5x4.leftRows i.val)) packet5x4.quotientWide (oneAt i.val)=true := by
  simpa only [packet5x4IAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet5x4IFrom0 packet5x4IFrom12) (rowRange_append packet5x4IFrom24 packet5x4IFrom36)) i)
private theorem packet5x4Good : packet5x4.Good := ⟨by decide +kernel,packet5x4S,packet5x4Q,packet5x4R,packet5x4I⟩
theorem rank_from_chart (chart : Chart 24943 10 464 4157 11 483)
    (colors : ∀ d,data.color d=(colour (r:=4157) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,464,4062] 4157 := by
  have W5x0 := chart.marked_light data packet5x0 colors normals (64 : ZMod 24943) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x0Good (by decide)
  have W5x4 := chart.marked_light data packet5x4 colors normals (64 : ZMod 24943) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x4Good (by decide)
  let mark (i : Fin 19) := if i.val<1 then 215 else 219
  let width (i : Fin 19) := if i.val<1 then 210 else 214
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i <;> first | exact W5x0 | exact W5x4
end B464Numbers

end

section

namespace B464Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 24943) := ⟨by norm_num⟩
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x9900801c060140400c0200400
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x81a40ae04701a808c021ffeff67f6bf91fb6fd27e4bf01f6efae7d2be71f26f8a7c0bde1edef667aebd51e96f4279cbcc1e4ef1e78abc31e06efa778bba1dbeed67673b15d78eb37553a85d30e8f74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b5bc8ddb6e93729b82db86d7b699b3ad946c6360daf4d716b4357daacd4d6a234eda64d29690345da1cd0567e33cd9d4ce166c333d98ccbd65a32ad944c9a648b221900c7763731958bac54625b109872c30613b07982ac0c601afe97e2be85efaf5979abc45ddaec9752ba05cbae3970ab7c5b9ada96c2b585a7ad1967ab34595ac89632b10583abf95ecaed5722b6d5a4ac95602add55caa554eaa51516a8253ca9c14cea5e52aa931486a3a518a8a143ea16506a8113f69f24f4a7813ae9ce4e326f53689ac4d1a6693229894c025dd2dc9664aea55129694249ca4c124e91e48aa4312068fa478a3a11be8d6466a3111768b2455228513088f44321f50ea86c431a1690a484942020dd05c82540e204d0148013fc1fbcfcc7dd3ea1f2cf847b93d81e9cf3c7953c61e0cef47723b49d80eae74e3a29cf0e6672a3909c60e1e70637e9bd0dd66e236c9b40d8e6be35a9ab0d4669a3489a20cfe6763369990cb66523249900c6e62e3129870c2660a30097e0bde5e62ee9750b965c22dc96c0b4e59e2ca9630b0657a2b895a0abe5562a69510a765322949480a2e50e28293f09e64ea270936099e4c625e92d09564a224c924090e47e23a91b48c845b2291124880437217109483841320510047f03ef1f30f747a83cb1e10ee47603a71cf0e547183831bd0dc46d035f1ab0d3468833b1990ca46403171870c145f82f31758b885b22d01638af856a2ac1518a6852228813f89d84da26412d894849224011b88b844a21c10988284021f80f787983ba1d40e587083721b00d3867832a18c0c185e82e21680af855829a14409d84c825212008b843820a0fc07983a81c20d8067831817a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x104f73fb2bd5be90f39f95bc73e1cf82739f995cade4871cf8adc39e0e739f595aadd4869cf4ada39d0e6c131cf8cac56e2430e7856c1ce0732096e7b655ab6d21673b2b58e6c39704a73d32a95b490a39d15a87341ca824b9e5952ad94849ce4ad23990e4c121cf0ca856c2420e705681cc072208ee77653ab5d20e7372b38e5c38f04673b32995ac90639b159872c1c6822b9d594aad54829cd4aca3950e2c111ce8ca456a2410e685641ca0712086e73651ab4d2067332b18e4c38704273932895a490239915887241c2820b9c5942ad14809cc4ac23910e0c101ce0ca05682400e605601c8070207ee6f64fab3d1fe72f2af8e3c37f03e737327959c8fe397157871c1be81eb9b593aacd47e9cb4aba38d0dec0f1cd8c9c56623f0e5855c1c606f2076e6b64dab2d1f672b2ad8e2c37703a73532695948fa39515687141ba81cb9a5932ac947c9ca4ab23890dcc0e1cd0c9856423e0e505581c406e206ee6764bab1d1ee7272ab8e1c36f036733325958c8f6393155870c1b681ab99592aac547a9c94aaa3850dac0d1cc8c9456223d0e485541c206d2066e63649ab0d1e67232a98e0c36703273132495848f239115487041b2818b985922ac14789c84aa23810d8c0c1cc0c9056023c0e405501c006c205ee5f647aafd1de71f2a78dfc35f02e72f323957c8ee38f15386fc1ae816b97591aabd4769c74a9a37d0d6c0b1cb8c8c55e23b0e3854c1be06b2056e5b645aaed1d671b2a58dec35702a72d32295748ea38d15286f41aa814b965912ab94749c64a923790d4c0a1cb0c8855c23a0e305481bc06a1caec8755ba39ce2e5471bb869e04ce566432ad91cc7162a30dd834d02572ab21556a8e538a95146ea1a58123951908ab44721c50a883740d2408dca6c83559a38ce265431b9868e044e526412ac91c47122a10dc8345021728b2055628e138895046e21a18103941900ab04701c40a803700d0407dc9ec7f557a37ce1e53f1b7867e03ce4e63f2ab91bc70e29f0db833d01d726b1f555a8dd38694f46da19d80e39318f8aac46e1c30a7836c0ce406dc96c7b555a36ce1653b1b5866e034e4a63d2aa91b470a29d0da8335019724b1e55528d938494e46d219980c39218f0aa846c1c20a703680cc405dc8ec77553a35ce0e5371b3865e02ce4663b2a991ac70629b0d9832d015722b1d554a8d538294d46ca19580a39118e8aa446a1c10a683640ca404dc86c73551a34ce065331b1864e024e426392a891a47022990d88325011720b1c55428d138094c46c219180839018e0aa04681c00a603600c8403dc7ec6f54fa33cdfe52f1af863e01ce3e6372a7919c6fe2970d7831d00d71eb1b553a8cd37e94b46ba18d80638f18d8a9c4661bf0a5835c0c6402dc76c6b54da32cdf652b1ad862dc74c6a54d2328df452a1ad062a012e39634aa651926f92948d6431300871c31a15308c837c14a06b0188803b8dd8cea974639bdca4e3570c3c019c6cc6654b2318dec5261ab061a00ae35632aa5518a6f52928d5430b00471a31915288c437a14906a8184719b18d5268c3379948c6a618380138c98c4a924611bc8a443520c14005c62c61548a304de25211a88606000e306302a411806f02900d40300fff717b17d51e8bf377947c69e17f7ff38b98bca8e45f1bb8a3c34e0bf3ff5c5ac5d546a2f4dda51d1a685f5ff8e2c62e2a311786ec28e0d302f8ffb715b16d5168bb375946c69617b7fd38a98b4a8a45d1ba8a3434a0bd3fe5c52c59544a2e4dd25191a485e5ff0e2862c2a211706e828c0d202f0ff7713b15d50e8b7373945c68e1777fb38998aca8645b1b98a2c3460bb3fd5c4ac55542a2d4dca5151a285d5fe8e2462a2a111686e428a0d102e8ff3711b14d5068b3371944c6861737f938898a4a824591b88a243420b93fc5c42c51540a2c4dc25111a085c5fe0e206282a011606e02880d002e0fef70fb13d4fe8af36f943c67e16f7f7387989ca7e4571b78a1c33e0b73fb5c3ac4d53ea2b4dba50d19e85b5fd8e1c62629f11586dc2860cf02d8feb70db12d4f68ab36d942c67616b7f53869894a7a4551b68a1433a0b53fa5c32c4953ca2a4db250919c85a5c30c4853c22a0db050819c05a1fcee17623a9dd14e6d72838cdc2cefe670b31194ec8a636b141866c16670ab1154ea8a536a941466a1657f23851888a744521b50a083340b23f8dc26c43539a28cda6503199858dfc4e1262129c91446d22810cc82c4e11620a9c51426d12808cc42c2fe070831014e08a036814006601607efb83d87ea6f44f9b3c9fe32f0afbf79c1cc3e5372278d9c4fe1970579fbae0d61ea9b513a6cd27e8cb42bafdc70630f14d889c36613f065815c7edb82d876a6b44d9b2c9f632b0adbf69c14c3a5352268d944fa1950569fb2e0961ca9a51326c927c8ca42b2fd870430e14d089836413e06501587ebb81d86ea6744b9b1c9ee3270abbf59c0cc365332258d8c4f61930559faae0561aa99512a6c527a8c942aafd470230d14c889436213d06481547e9b80d866a634499b0c9e63230a9bf49c04c325312248d844f21910549fa2e01618a9851226c12788c842a2fd070030c14c089036013c06401507e7b7fd85ea5f4479afc9de31f0a7bf39bfcc2e52f2238d7c4ee18f0539f9adfd616a97511a6bd2768c7429afcc6fe30b14b888c35e13b063814c7e5b7ed856a5b4459aec9d631b0a5bf29bf4c2a52d2228d744ea18d0529f92df9614a9651126b92748c64292fc86fc30a14b088835c13a06301487e3b7dd84ea574439adc9ce3170a3bf19becc2652b2218d6c4e618b0519f8adf5612a95510a6b52728c5428afc46fa30914a888435a13906281447e1b7cd846a534419acc9c63130a1bf09be4c225292208d644e21890509f82df1610a9451026b12708c44282fc06f830814a088035813806201407dfb7bd83ea4f43f9abc9be30f09fbef9bdcc1e52721f8d5c4de18704f9f7aded60ea9350fa6ad26e8c3427afbc6f6307149887c356137061813c7ddb7ad836a4b43d9aac9b630b09dbee9bd4c1a52521e8d544da18504e9bd2c19524a1e4d524d918484e5f70de860c29210f06a826c0c20270fb76f3b05d48e877353935c60e1377db379982ca4643b1a989ac30609b3ed5bcac15522a1d4d4a4d518284d5f68de460a29110e86a426a0c10268fb36f1b04d486873351934c6061337d93789824a424391a889a43020993ec5bc2c11520a1c4d424d118084c5f60de060829010e06a02680c00260ddf607a8fd0de69f2678bfc25efae6ef303947c86e34f13385fc12e7d6b77581aa3d4369a7499a2fd096beb1bb8c0c51e21b0d384cc17e04b1f56ddb605a8ed0d669b2658bec256faa6ed302947486a34d13285f412a7d4b765812a394349a649922f9094bea1bb0c0851c21a0d304c817c04a1f4edd7603a8dd0ce6972638bdc24efa66eb301946c86634b13185ec1267d2b75580aa354329a5498a2f5092be91ba8c0451a2190d284c417a0491f46dd3601a8cd0c66932618bcc246fa26e9300946486234913085e41227d0b745802a314309a449822f1090be81ba0c005182180d204c01780481f3edcf5ffa8bd0be68f25f8bbc23ef9e6e72ff945c85e34712f85dc11e7ceb7357faa2d42e9a3497a2ed08ebe71b98bfc5162170d184bc1760471f36dcb5fda8ad0b668b25d8bac236f9a6e52fe945485a34512e85d411a7ccb7257f2a2942c9a249722e908cbe61b90bf85142160d104b81740461b8ebf7513a15cd0e4b7173845df2cdc65fb28990ac68625b0b9822cf956e2afd544a85534292d45ca1156e22fd144885434212d05c81147c9b70d7e6a234299a0c9662e3089be49b84bf25112148d044b21710449f22dc15f8a8850a26812588b84222dc05f828810a06802580b80220f8f6dfafbd43e84f33f92bc5be10f7c736f97dca1e42719f895c2de0873e35b7abed50ea134cfa4ad16e8435b78bec50e2130cf84ac16e0431f16dbb5f5a86d09667b2558b6c216f8a6dd2fa943484a33d12a85b410a7c4b6e57d2a1942499e49522d9084be21b70be850c2120cf04a816c0421f0edb75f3a85d08e6772538b5c20ef866db2f9942c84633b12985ac1067c2b6d57caa1542299d494a2d5082be11b68be450a2110ce84a416a0411f06db35f1a84d0866732518b4c206f826d92f8942484233912885a41027c0b6c57c2a1142099c49422d1080be01b60be05082100ce04a01680401efedaf5efa83d07e66f24f8b3c1fef7e6d72f7941c83e337127859c0fe7beb6b57baa0d41e99b493a2cd07ebdf1b58bdc50620f0cd849c16603f1ef6dab5eda82d07666b24d8b2c1f6f7a6d52f6941483a33512685940fa7bcb6a57b2a0941c99a49322c907cbde1b50bd850420e0cd049816403e1b4ebd7503a0dccce49716383ddeecda65eb281906c66624b0b181ecf756d2af5540a835332925458a0f57ba36917a8a0441a19909282c407a3dcdb46bd3501a0cccc649316183cdee4da25e928090646622490b081e4da15e8a8050626612488b041e2f706d02f4140083033012405800f07b7b67d79e9ff417997c91e2bf077bdb9b3cbce4ff20b8cbc48e15f03b9b3abcd4fea0b4cba48d15e83b5ed8d9c5e627f105865c2460af01d8f6b6cdaf2d3f682b32d922c5760eb7b536697949fa41519689142ba0753da5b32bc94fca0a4cb248915c83a5ed0d985e427e10506582440ae01d0f676cbaf1d3ee82732b921c56e0e77b3365978c9f6413195890c2b60733d95b2abc54faa094caa48515a8395ec8d945e227d10486542420ad01c8f636c9af0d3e6823329920c5660e37b136497849f241119489042b20713d85b22bc14f8a084ca24811588385ec0d905e027c10406502400ac01c0f5f6c7aefd3de81f32791fc55e0df7af363977c9ee40f19388fc2ae06f3d75b1abbd4f6a074c9a47d1568375eb8d8c5de27b103864c23e0ab01b8f5b6c5aeed3d681b32591ec5560db7ad36297749ea40d19288f42aa06d3d65b12bb94f4a064c924791548365eb0d885dc27a103064823c0aa01b0f576c3aedd3ce81732391dc54e0d77ab361976c9e640b19188ec2a606b3d55b0abb54f2a054c8a4751528355b08bb44f22050c884741520351ea6d835d9a78d0266432398a8c1a6f526c12ec93c481232111c85440d27a8b6057629e140899048e22a1068bd41b00bb04f02040c804701500341e9ed7f5d7a77d01e63f2378a7c19ef4e6bf2eb93bc80e31f11b853c0ce7a6b5f575a9dd40698f48da29d066bd31af8bac4ee2030c7846c14e0331e96d7b5d5a76d01663b2358a6c196f4a6bd2ea93b480a31d11a85340ca7a4b5e57529d940498e48d2299064bd21af0ba84ec2020c7046814c0321e8ed775d3a75d00e6372338a5c18ef466bb2e993ac80631b119852c0c67a2b5d574a9d540298d48ca295062bd11ae8ba44ea2010c6846414a0311e86d735d1a74d0066332318a4c186f426b92e893a480231911885240c27a0b5c57429d140098c48c2291060bd01ae0ba04e82000c604601480301e7ed6f5cfa73cffe62f22f8a3c17ef3e6b72e7939c7fe317117851c0be79eb5b573a9cd3fe98b48ba28d05ebcf1ad8b9c4e61ff0c5845c14602f1e76d6b5cda72cff662b22d8a2c176f3a6b52e693947fa31511685140ba79cb5a57329c93fc98a48b228905cbce1ad0b984e41fe0c5045814402e1e6ed675cba71cfee62722b8a1c16ef366b32e5938c7f6313115850c0b679ab59572a9c53fa98948aa28505abcd1ac8b944e21fd0c4845414202d1e66d635c9a70cfe66232298a0c166f326b12e493847f231111485040b2798b5857229c13f898848a2281058bcc1ac0b904e01fc0c4045014002c1e5ed5f5c7a6fcfde61f22789fc15ef2e6af2e3937c7ee30f11384fc0ae796b57571a9bd3f6987489a27d056bcb1ab8b8c4de1fb0c3844c13e02b1e56d5b5c5a6ecfd661b22589ec156f2a6ad2e293747ea30d11284f40aa794b5657129b93f49864892279054bca1ab0b884dc1fa0c3044813c02a1e4ed575c3a6dcfce61722389dc14ef266ab2e1936c7e630b11184ec0a6792b55570a9b53f2985488a275052bc91aa8b844da1f90c2844413a0291e46d535c1a6ccfc661322189cc146f226a92e093647e230911084e40a2790b5457029b13f09844882271050bc81aa0b804d81f80c204401380281e3ed4f5bfa6bcfbe60f21f89bc13ef1e6a72df935c7de30710f84dc09e78eb5356fa9ad3ee983487a26d04ebc71a98b7c4d61f70c1843c1360271e36d4b5bda6acfb660b21d89ac136f1a6a52de93547da30510e84d409a78cb5256f29a93ec982487226904cbc61a90b784d41f60c104381340261e2ed475bba69cfae60721b899c12ef166a32dd934c7d630310d84cc09678ab5156ea9a53ea981486a26504abc51a88b744d21f50c084341320251e26d435b9a68cfa6603219898c126f126a12dc93447d230110c84c4092788b5056e29a13e89804862261048bc41a80b704d01f40c004301300241e1ed3f5b7a67cf9e5ff217897c11ef0e69f2db933c7ce2ff10b84bc08e786b4f56da99d3e697f485a25d046bc31a78b6c4ce1f30bf842c12e0231e16d3b5b5a66cf965fb215896c116f0a69d2da93347ca2fd10a84b408a784b4e56d29993e497e4852259044bc21a70b684cc1f20bf042812c0221e0ed375b3a65cf8e5f7213895c10ef0669b2d9932c7c62fb10984ac086782b4d56ca9953e297d484a255042bc11a68b644ca1f10be842412a0211e06d335b1a64cf865f3211894c106f026992d893247c22f910884a4082780b4c56c29913e097c4842251040bc01a60b604c81f00be04201280201dfed2f5afa63cf7e5ef20f893c0fed2e5af2638f7c5ee20f09380fcefd696ad7531a7bd2f6907449a07d77e34b16b898c3de17b083824c03e3beda56b5b4c59eecbd641b12581eddf4d2a5ad2628f745ea20d09280f4ef9694ad653127b92f4906449207977c34a16b09883dc17a083024803c3bdda4eb574c39edcbce41712381dddecd265ab2618f6c5e620b09180ecef5692ad5530a7b52f2905448a07577a34916a89843da179082824403a3bcda46b534c19eccbc641312181cdde4d225a92608f645e220909080e4ef1690ad453027b12f0904448207177834816a09803d817808202400383bbda3eb4f4bf9ebcbbe40f11f81bdddcd1e5a725f8f5c5de20708f80dceed68ead352fa7ad2ee903447a06d776347169897c3d6177081823c0363bada36b4b4bd9eacbb640b11d81addd4d1a5a525e8f545da20508e80d4ee968cad252f27a92ec902447206977434616909783d417608102380343b9da2eb474bb9e9cbae40711b819ddccd165a325d8f4c5d620308d80ccee568aad152ea7a52ea901446a06577234516889743d217508082340323b8da26b434b99e8cba6403119818ddc4d125a125c8f445d220108c80c4ee1688ad052e27a12e8900446206177034416809703d017408002300303b7da1eb3f4b79e7cb9e3ff117817ddbcd0e59f25b8f3c5ce1ff08b80bcedd686acf52da79d2e68ff445a05d76e343167896c3ce17307f822c02e3b6da16b3b4b59e6cb963fb115816ddb4d0a59d25a8f345ca1fd08a80b4ed9684ace52d27992e48fe445205976c34216709683cc17207f022802c3b5da0eb374b39e5cb8e3f7113815ddacd0659b2598f2c5c61fb08980aced5682acd52ca7952e28fd444a05576a34116689643ca17107e822402a340d6669633c9970c7e6223029bb49a04b324b11e48b843f21110149da2d01598a584f225c11f888840a2ed06802cc12c07902e00fc0440050767b3fd65e95f3c796fc7de21f027bb399fcb2e4af1e38b7c3ee10f0139d9acfd596a574f1a5bd1f6887409aecc67e2cb12b878c2de0fb043804c765b3ed65695b3c596ec7d621b025bb299f4b2a4ad1e28b743ea10d0129d92cf9594a564f125b91f48864092ec867c2ca12b07882dc0fa0430048763b3dd64e9573c396dc7ce217023bb199ecb264ab1e18b6c3e610b0119d8acf5592a554f0a5b51f2885408aec467a2c912a87842da0f90428044761b3cd6469533c196cc7c6213021bb099e4b224a91e08b643e21090109d82cf1590a544f025b11f08844082ec06782c812a07802d80f8042004075fb3bd63e94f3bf96bc7be20f01fbaf99dcb1e4a71df8b5c3de10700f9d7aced58ea534efa5ad1ee883407aebc6762c7129877c2d60f7041803c75db3ad63694b3bd96ac7b620b01dbae99d4b1a4a51de8b543da10500e9d72ce958ca524ef25a91ec8824072eb86742c612907782d40f6041003875bb39d62e9473bb969c7ae20701bbad99ccb164a31dd8b4c3d610300d9d6ace558aa514eea5a51ea881406aeb46722c512887742d20f50408034759b38d6269433b9968c7a6203019bac99c4b124a11dc8b443d210100c9d62ce1588a504ee25a11e88804062eb06702c412807702d00f40400030757b37d61e93f3b7967c79e1ff017bab99bcb0e49f1db8b3c3ce0ff00b9d5acdd586a4f4eda59d1e687f405aeac66e2c3127876c2ce0f303f802c755b36d61693b3b5966c7961fb015baa99b4b0a49d1da8b343ca0fd00a9d52cd9584a4e4ed25991e487e4052ea866c2c212707682cc0f203f0028753b35d60e9373b3965c78e1f7013ba999acb0649b1d98b2c3c60fb0099d4acd5582a4d4eca5951e287d404aea466a2c112687642ca0f103e8024751b34d6069333b1964c7861f3011ba899a4b024991d88b243c20f90089d42cd1580a4c4ec25911e087c4042ea06682c012607602c80f003e002074fb33d5fe92f3af963c77e1ef00fba7999cafe4971d78b1c3be0f70079d3accd57ea4b4eba58d1de87b403ae9c6662bf125875c2c60ef03d801c74db32d5f692b3ad962c7761eb00dba69994afa4951d68b143ba0f50069d32cc957ca4a4eb25891dc87a4032e986642be12507582c40ee03d001874bb31d5ee9273ab961c76e1e700bba5998caf64931d58b0c3b60f30059d2acc557aa494eaa5851da879402ae946622bd12487542c20ed03c8014749b30d5e69233a9960c7661e3009ba49984af24911d48b043b20f10049d22cc1578a484ea25811d88784022e906602bc12407502c00ec03c0010747b2fd5de91f3a795fc75e1df007ba3997caee48f1d38afc3ae0ef0039d1acbd576a474e9a57d1d6877401ae8c65e2bb123874c2be0eb03b800c745b2ed5d691b3a595ec7561db005ba29974aea48d1d28af43aa0ed0029d12cb9574a464e925791d48764012e8865c2ba12307482bc0ea03b0008743b2dd5ce9173a395dc74e1d7003ba1996cae648b1d18aec3a60eb0019d0acb5572a454e8a5751d2875400ae8465a2b912287442ba0e903a8004741b2cd5c69133a195cc7461d3001ba09964ae24891d08ae43a20e90009d02cb1570a444e825711d08744002e806582b812207402b80e803a0000
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x487e43d21d90e486e43521990c485e42d21590a484e425211908483e41d20d906482e415209904481e40d205902480e40520190047fe3fd1fd8fe47ee3f51f98fc47de3ed1f58fa47ce3e51f18f847be3dd1ed8f647ae3d51e98f4479e3cd1e58f2478e3c51e18f0477e3bd1dd8ee476e3b51d98ec475e3ad1d58ea474e3a51d18e8473e39d1cd8e6472e3951c98e4471e38d1c58e2470e3851c18e046fe37d1bd8de46ee3751b98dc46de36d1b58da46ce3651b18d846be35d1ad8d646ae3551a98d4469e34d1a58d2468e3451a18d0467e33d19d8ce466e3351998cc465e32d1958ca464e3251918c8463e31d18d8c6462e3151898c4461e30d1858c2460e3051818c045fe2fd17d8be45ee2f51798bc45de2ed1758ba45ce2e51718b845be2dd16d8b645ae2d51698b4459e2cd1658b2458e2c51618b0457e2bd15d8ae456e2b51598ac455e2ad1558aa454e2a51518a8453e29d14d8a6452e2951498a4451e28d1458a2450e2851418a044fe27d13d89e44ee27513989c44de26d13589a44ce26513189844be25d12d89644ae255129894449e24d125892448e245121890447e23d11d88e446e23511988c445e22d11588a444e225111888443e21d10d886442e215109884441e20d105882440e20510188043fe1fd0fd87e43ee1f50f987c43de1ed0f587a43ce1e50f187843be1dd0ed87643ae1d50e9874439e1cd0e5872438e1c50e1870437e1bd0dd86e436e1b50d986c435e1ad0d586a434e1a50d1868433e19d0cd866432e1950c9864431e18d0c5862430e1850c186042fe17d0bd85e42ee1750b985c42de16d0b585a42ce1650b185842be15d0ad85642ae1550a9854429e14d0a5852428e1450a1850427e13d09d84e426e13509984c425e12d09584a424e125091848423e11d08d846422e115089844421e10d085842420e10508184041fe0fd07d83e41ee0f507983c41de0ed07583a41ce0e507183841be0dd06d83641ae0d5069834419e0cd065832418e0c5061830417e0bd05d82e416e0b505982c415e0ad05582a414e0a5051828413604f00a801bfa1fcafe17dcbebdf2ef947c83e31eeef717b6bd51dfced3
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x90fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f08f7c7ba3db1ec8f5c7aa3d31e88f3c79a3cb1e48f1c78a3c31e08efc77a3bb1dc8edc76a3b31d88ebc75a3ab1d48e9c74a3a31d08e7c73a39b1cc8e5c72a3931c88e3c71a38b1c48e1c70a3831c08dfc6fa37b1bc8ddc6ea3731b88dbc6da36b1b48d9c6ca3631b08d7c6ba35b1ac8d5c6aa3531a88d3c69a34b1a48d1c68a3431a08cfc67a33b19c8cdc66a3331988cbc65a32b1948c9c64a3231908c7c63a31b18c8c5c62a3131888c3c61a30b1848c1c60a3031808bfc5fa2fb17c8bdc5ea2f31788bbc5da2eb1748b9c5ca2e31708b7c5ba2db16c8b5c5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a2bb15c8adc56a2b31588abc55a2ab1548a9c54a2a31508a7c53a29b14c8a5c52a2931488a3c51a28b1448a1c50a28314089fc4fa27b13c89dc4ea27313889bc4da26b134899c4ca263130897c4ba25b12c895c4aa253128893c49a24b124891c48a24312088fc47a23b11c88dc46a23311888bc45a22b114889c44a223110887c43a21b10c885c42a213108883c41a20b104881c40a20310087fc3fa1fb0fc87dc3ea1f30f887bc3da1eb0f4879c3ca1e30f0877c3ba1db0ec875c3aa1d30e8873c39a1cb0e4871c38a1c30e086fc37a1bb0dc86dc36a1b30d886bc35a1ab0d4869c34a1a30d0867c33a19b0cc865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c2ca1630b0857c2ba15b0ac855c2aa1530a8853c29a14b0a4851c28a1430a084fc27a13b09c84dc26a13309884bc25a12b094849c24a123090847c23a11b08c845c22a113088843c21a10b084841c20a10308083fc1fa0fb07c83dc1ea0f307883bc1da0eb074839c1ca0e3070837c1ba0db06c835c1aa0d3068833c19a0cb064831c18a0c306082fc17a0bb05c82dc16a0b305882bc15a0ab054829c14a0a305081e40ce09f02280cc04200effe7fabfb1fc6fda7e8bf21f7efb67d6be91f36f927c4be01eeef6e7b2bd71ea6f4a7a0bce1e5ef2678ebc51e16f0277cbbc1dceede8273b35d88ebb7593aa5d40e977473a15cf8e737353985cb0e4f72338f5c68e2b7113865c20e076ff37d5bd8de36ed4135b92dc06dbb6b9b4ad9c826362db04d796b8359dabcd556a6350da74d31694347da2cd0d68233ed9e4ce9670335d99ccc565e32cd95504b64cb242094c7f63b31b6092c5c629b129882c38617b09983ac14605b0097f2bf05f3af797aabcc5e1aee9762ba85cfae5971ab845bdadc96d2b605abad3968ab3c599aca9642b18587ac1a090af55762b8d5b4ad15642afd56caad823aa71526a8a540a9e14dea6652ea951496a4251ca8c144ea1e50aa8314069fa4f8a7a13be9d682327153790454d5a6893330444c425fd2ed0434b2a5712a694a4a0a4e125e92648ea45121690247ca3c11ce8de46aa3311868ba82122a51408974472216082874435a18a08085142420fd06c82d412206d0248094001fdcfdc7e53ee1f4cf947c13dc1ebcf4c79d3ca1e2cf0503f3b89da0ebe7563a69d10e767323949c80e2e70e3829bf0de66ea3709b60d9e6c635e9ad0d566a234c9a40d0e67e33a99b0cc665a3289920c7e6363169890c366123049800bee5ee2f29770ba65ca2e096e0b5e5a62ce9650b165822bc95c0ace55e2aa9530a8653a29894a0a3e51628694109f64f227493809ae4ce26292f09664aa250926091e48623ec0f88d846322d114489043f21b10b484841b20910248003f71f70f947b83d31e50f047703af1d30e7472838b1c10de46e03671af0d5469834319d0cc465031f18b0c346082fb81e8ba85c22d81678b1857a2b41558a8853229014389f84ea26c13189684a224811f88d845a22410d88484122000fb87b83ca1dc0e987283821b80d7869833a1940c586082f21700b385782aa14c0a184e826212808f845821a10407d83c81d20e006b833818a0bc05982a814209804782180fa07403581880b205002380f806a02c011806802200881dc0ca05502180c403e00cffd7fa3fadfc4fd97e83f1df7cfb57d63e8df34f917c43dfdeecf6d7b23d6dea4f497a03cdde5cf2578e3c4de14f0177c3bbddccedd76abb31d86eba758baa1d3ee96746ba11cf6e72734b981caee4e722b8f1c66e2a710b861c1ee066feb7d1bd6de26ecb745b90dbf6db36b5b48d9b6c9b629b02d786b7b599abad546a5b509a72d30693b479a2ad0c681b3e99e2ce866fb35999acc465db2c9952ca164c323d90ec7e63ab1b18c8c5b6293125880c376173095838c1360530057f0bef5f32f757a8bcb5e12ee5760ba75cf2e55718b835bd2dc56d0b5f5ab2d35688b3b5992ca5640b175872c155faaf4575ab895b2ad0563aaf956aaac5522a6d524a8954029dd4dca6552e294d494a4151c28bd44ca1d50a282d4049f94f8279d3bc9d54e6a7113769b34d526853309904c3a5f92ea96d4b2256d2a49494a024dd25c92548e244d21490147c23bd1cc8dd46a232d1848b9458a2a113e896446a2110f887343521850b2850423a0f906a82c411a0690228083ff9fd8fda7e43ed9f48f927c03db9eb8f4a79c3c99e28f027793b81d9cebc7553a61d0ce747313941c7ce2c70d3821becde46e93701b5cd9c6c535e1accd546a134c1a3cd0c67d33a19accc4659328191cc7c635316188cc3461130417fcbec5ed2f2176cba45c92e016dcb5c5a52ce164cb145812bc15bcacc55d2aa152ca84539298149ca3c515286140c9f44f1274137c9ac4cd26212ec9644a9250125c91c48523e11d08d646222c914088e43e21a90b084641a20890207fe3f61f68f907b63d21e48f0076e3ae1d28e7072638a1c08de06de3661ae8d5069634219c8cc064e31e18a8c306062fa1790ba45c02d71670b145782b31550a8453028f14309f44e826b13109644a024711f08d445822310d08444101ff0fb07b43c81db0e907243801b70d706943381930c506042f016f0b305742a814b0a104e426012708f045421810307d03c41d00df06b03341880bb05902a414009704702140f807303501840b004f02300f406802b011006402000781d40c605302080bc03a00affc7f9bfa9fc2fd87e7bf19f7afb47d5be89f32f907c3bdf9eeaf6c7b1bd69ea2f4879fbcd9e5af2478dbc49e12f0077bbbb9dcaedc76a3b2dd84eb97583a9dd3ce957463a0dcf4e71734397dcace4d72238edc64e29710385dc1ce056fe37cdbd4de16ec3741b8edbe6dab6b1b46d9a6c93625b00d776b73595ab8d536a53505a70d2f6933475a28d0b68133e59e0ce766f3355998cc365d32c5950ca064bb23990cc7d63a31ad8c6c5a628b12187ec36616b091836c12604b0017eebee5f2af717a6bca5e0aee175eba65ceae51716b825bcadc16ceb5e5aaad31686b3a598aca163eb16586ac115f8af35752b855b0acf5632af5568aab551aa69522a8853fa9d94daa6452da949492a4051ba8b944aa1c509a8294029f84f7a7993ba9d44e6270d3749b24d4a68132e98f4c325f52e896c4b1a5692a294849fa4d925a92448da44921290047ba3b91ca8dc469a3291828b8458229d13c895446220d0f6872434a1810b084f42320f506882b41120650208073ff1fd4fd87e33ed1f44f907bf3db1eb4f4879b3c91e24f007783b79d98eba7543a59d08e727303939c78e2a70c3819be8de26e836f9b58d9a6c435d9ac8d526a034b9a38d0a67c33999a8cc26583279918c7a6343159888c3261030397f8bea5ec2f19768ba25c82df96d8b5a5a42cd9648b125802bb95b8aca55c2a99528a825382979498a3a51428594089f24f027393789aa4cc26192e89624a824f925891a48423d91cc8d446122c113c88c43d21a10ac844419208101c7fc3f51f60f8c7b43d11e40efc76c3ad1d20e6c7243891c00ddc6dc3651ae0d4c69434119c0cbc64c31d18a0c2c6042f91788ba05be2d61668b105762b21548a8052e28e14289f04e626a130896049e24611e88d045622210c884040e1fe0fa87b03c61da0e8872037e1b60d686903361920c486002ee16e0b285702a614a0a084e025e12608e845021610207c83c01ce0de06a83301860ba05882a013e09604682100f607203481800ae04e02280f006602a010806001e00681cc0c205101f80b4036008ffb7f93fa5fc0fd77e73f15f78fb37d53e85f30f8f7c33df5ee8f6b7b13d65ea0f4779f3cd5e58f2378d3c45e10eff77b3bb5dc8edb769bb29d82eb8757ba99d3ae94745ba09cf2e70733b979caae4c721b8e9c62e2870fb859c1ae046fdb7c9bd2de06ebb73db8cdbd6da36adb44d996c8b621afed766b6b591ab6d526a4b501a6ed2e692b471a26d0a680b3e19dece666eb351996cc265cb2c194ec9f64b323590ac7c639b1a98c4c59628311d87cc35616308d834c116042ffd7ecbed5f22f6d7a4bc95e02edd75cba55ce2e4d714b815bc2dbd6ccb5d5aa2d2d684b395982c9d63cb155862c0d5f6af2574ab815aeace562aaf1566aaa5512a65520a8753f29d54d8a6352d2945490a3f51b28b5448a1b50928254009f74f727953b89d34e5a7093729b14d4267d32c98e4c2a5f12e696b4b125652a094749f24d525892348d24452108ff47b23b51c88db46923251808b7457a29913a894445a2090f4871434217d0ae84e422a0f106682a410a06101e8063fe9fd0fd67e23ec9f40f8e7be3da9eb0f4679a3c89e20efe7773b71d94eb87533a51d04e7072f3931c74e2870b3811be4de06e736f1b54d986c335d1ac4d5069f34b1a34d0867b33919a4cc06573271914c786333151884c3060f30317f4be85eb2f11764ba05c72df16d4b585a32cd1644b1057f2bb15b4ac855b2a91524a805372971494a3851328514049f04ef27313749a84cb26112e49604a724f125491848323d11c88d246022b913888a43c21990a884241820790187fa3f41f58f887b23d01e38ef876a3ac1d18e687223881bf8dd86da3641ad8d4869234019b8cb864a31c1898c286022f81780b9c5bc2d51660b0c5742b11540a7c52c28d14209ec4e4269130095c49c24511e08cc45422110c083c40c1fd0fa07ac3c41d90e8071c37c1b50d6068c3341910c405fc2ec16d0b2056c2a41490a004dc25c12508e044c21410107c03bc1cc0dd06a032c1840b9058029c13c095046020c0f4071034017c0ac04d02200ec064029010005c01c00581c40be04f01e80ac032006ffa7f8bfa1fbefd67e6bf11f76fb27d4be81f2ef8e7c2bdf1ee6f6a7b0bd61e9ef4679ebcd1e56f2278cbc41e0eefe77abbb1dc6eda7693b25d80eb77573a95d38e937453a05cf0e6f7333975ca8e4b72138e5c60e2770f3855c18e036fd37c5bd0ddf6eb3739b8adbc6d9b6a9b42d986c8361dafcd756b6358dab4d516a434fda6cd2d692346da24d0968033dd9dcce566e334d994cc165c32bd94cc9e64ab231908c7b63931a58c2c58627b11987ac34615b089832c10603aff97eabec5f1af697a2bc85dfaed975aba45cdae49712b805bbadb96cab5c5a9ad29682b38597ac9963ab14585ac095f4af15742b7d5acacd5622aed564aa9550aa6151ea8653ea9d14d6a6252ca94148ea3e51aa8b1446a1a508a8213fe9f64f6a7913b69d24e527053709b04d3a67932a98d4c225ed2e496a4b0a56129e94649ea4d125692248ca44120e8fe47aa3b11c68da468a32117e8b6457229513889344522050f2870433a1790ac84d42220ed064829410205d01c8053fe1fccfd47e13ec1f3cf8c7bd3da1eacf447993c81e1cefc7763b69d90eb67523a49d00e6e72e3929c70e2670a3809be0dde6e636e9b50d966c235c9ac0d4e69e34a9a30d0667a33899a0cbe6563269910c766323149880c2e60e30297f0be65ea2f09760b9e5c62de96d0b565a22cc9640b0e57e2ba95b0ac655a2a89520a7e5362969490a3651228494009ee4ee27293709a64ca26092e095e4a624e925091648223c91c48d045f22b113488843b21910a484041720710147f83f31f50f847b03cf1e30ef47683ab1d10e647203871bf0dd46d83631ad0d4469033f19b0cb464831b1890c246002f71778b985ba2d41658b085722b01538a7852a28c14189e84e226812f895849a24411d88c845222010b883840a1fc0f987a83c21d80e7871837a1b40d586883321900c385f82ea16c0b185682a214809f84d825a12408d844821210007b83b81ca0dc06983281820b8057829813a09404582080f207003381780aa04c02180e806202800f805801a00481bc0ba04d01d80a402e004ff97f83f9dfbcfd57e63f0df74fb17d43e7df2cf8d7c23dedee4f697b03d5de9cf4579e3ccde54f2178c3c3de0cefd77a3baddc4ed9768bb21d7eeb6756ba91d36e92744ba01ceee6e732b971ca6e4a720b8e1c5ee2670eb851c16e026fcb7c1bcedde6eab735b88dbb6d936a5b40d976c7b619afad746b5b589ab2d506a3b4f9a6ad2c691b469a22d0867fb3d99dace466db349992cc065bb2b994ac9d64a322d906c7a638b1a18c0c576273115878c336153085830c0f6032ff57e8beb5f12f657a0bc75df2ed5758ba35cd2e45710b7f5bb2db56c8b5b5a92d25680b375972c95638b135852c055f2af0573ab795aaacc561aae9562aa85502a5d51ca8553e29cd4d4a6152c293d48ca3d51a28ad444a19508281d3fc9f54f6278d3b49d14e4a70136e9af4d3267532898c4c1a5e92e29694b0255d29c94549e24cd25492148c243d20c8fd47a23ad1c48d9468231d17c8b5456a291136892444a2010f086f43321750aa84c421a0e906282840fa05901a8043fd9fc8fd27e03eb9f38f8a7bc3d99ea8f427983c79e18efa7753b61d8ceb47513a41cfce6c72d3921c6ce247093801bdcddc6e536e1b4cd946c135c1abcd4c69d34a1a2cd04679338199ccbc655326190cc74631314187cc2c60d30217ecbe45e92f0175cb9c5c52de16ccb545a12cc163cb0c57d2ba15acac45592a8151ca7c535296148ca3451128413fc9ec4ed272136c9a44c926012dc95c4a524e124c91448123c11c08ce45e22a913088643a21890a083e41620690107f63f21f48f807ae3ce1e28ef07663aa1d08e6071e3861be8dd06d63621ac8d4068e33e19a8cb064631a1888c205fe2f61770b945b82d31650b045702af1530a7452828b14109e44e026712f095449824311d08c445021f10b08344081fb0f907a43c01d70e707143781b30d5068433018f0c305f42e816b0b105642a014709f04d425812308d04442100ff07b03b41c80db06903241800b7057029413809304502040f006f03301740a804b02100e406002700f005401800381b40b604b01c809c02a002ff87f7bf99fbafd47e5bf09f72fb07d3be79f2af8c7c1bde9ee2f687afbd59e9af4479dbcc9e52f2078bbc39e0aefc779bba9dc2ed87683b1dd7ceb57563a8dd34e9174439fdcece6d732396dca4e4972038ddc5ce2570e384dc14e016fc37bdbccddd6ea3731b86dba6d8b6a1b3ed966c73615af8d736b53585ab0d4f6a334f5a68d2b6913465a20d0767f33d59d8ce366d3345990cbf65b32b5948c9c649b229904c79638319d8bec56626b111876c32614b08182ec0e602aff17e6bea5f0af6179ebc65deaed1756ba25ccae4170eb7e5baadb16c6b5a5a8ad2167eb36596ac91636b12584ac015f0aef5732b755a8acb5612ae5560aa754faa5951aa8453da9c94d2a6052ba93948aa3c519a8a9442a18507a8193fa9f44f5a7893b29d04e426fd36c9ae4d2a67132698b4c125e52e09684afa55929a94449da4c925292048ba43920a8fc479a3a91c28d8467a31917a8b4456228d13489144421fd0ee86e432a1710a884b42120e506082740f20550188033fd1fc4fd07df3eb1f34f887bb3d91ea4f407973c71e14ef87743b59d88eb27503a39cf8e6a72c3919c68e2270837f9bd8dda6e436d9b48d926c035b9ab8d4a69c3499a28d026783379998cba6543259908c726303139878c2a60c30197e8be25e82ef9758b9a5c42dd96c8b525a02cb9638b0a57c2b995a8ac25582a79518a7a5342959488a3251028393f89ea4ec27193689a24c825f92d895a4a424d924891248023b91bc8cc45d22a112c884439218109c83c415206100c7f43f11f40f7c7ac3cd1e20eec7643a91d00e5c71c3851be0dcc6d43611ac0d3c68c33d19a0cac6443191880c1c5fc2f51768b905b62d21648b0056e2ae1528a7052628a14089e04de26612e895049624211c88c044e21e10a88304061fa0f887a03be1d60e687103761b20d4868032e18e0c285f02e616a0b0856029e14609e84d025612208c844020e0fe07a83b01c60da068832017e0b6056829013609204482000ee06e03281700a604a02080e005e02600e805001600281ac0b204901b8094026000ff77f73f95fb8fd37e53f05f70faf7d33e75f28f8b7c13de5ee0f677af3d55e98f4379d3cc5e50f1f78b3c35e08efb7793ba5dc0ed7767bb19d7aeb4755ba89d32e90743b9f9ceae6c731b969ca2e4871fb8d9c5ae2470db849c12e006fbb7b9bcaddc6e9b72db84db96d8369db3cd956c6b611af6d726b4b581aaed4e6a2b4f1a66d2a690b461a1ed0667eb3d19d6ce266cb34198ecbe65ab2b1946c9b6493225902c78637b1998bcc55626310d874c31614307d82cc0d6022fed7e4be95f02f5d79cbc55de2ecd754ba15cc2e3d70cb7d5ba2dad6c4b595a82d1d67cb355962c8d634b115842bfd5eeaee572ab715a6aca560aae155eaa654f2a55518a8353d29c54d0a5f52b2935488a3b51928a5440a1750728153f89f34f527853b09cf4e3a6f936a9ad4d2266d32498a4c0a5e12de9674af255529894349d24c525091f48b24352088fb47923a51c08d746723151788b3455a289132890443a1f90ec86d432216d0a684a420a0e105e82640ea0510168023fc9fc0fce7de3ea9f30f867ba3d89ea0f3e7963c69e10ef67733b51d84eb074f3a31cf4e6872b3911c64e2070737f1bd4dd86e336d1b44d906bf35b1ab4d4869b3491a24d006773371994cb86533251904c7062f3131874c2860b30117e4be05e72ef1754b985c32dd16c4b5059f2cb1634b0857b2b915a4ac05572a71514a785332951484a3050f28313f49e84eb27113649a04c725f12d49584a324d124491047f23b11b88ca45c2299128882438217909883a41420590087f23f01f38f787aa3cc1e18ee87623a81cf8e5871a3841bd8dc86d23601ab8d3868a33c1998ca86423181878c185fa2f41760b8c5b42d11640afc56c2ad1520a6c52428914009dc4dc26512e094c49424111c08bc44c21d10a082c4041f90f8079c3bc1d50e6070c3741b10d4067c32c18d0c205ec2e41690b0055c29c14509e04cc25412108c043c20c0fd07a03ac1c40d9068031c17c0b5056028c13409104401fc0ec06d032016c0a404902000dc05c02500e004c01400181a40ae04701a808c021ffeff67f6bf91fb6fd27e4bf01f6efae7d2be71f26f8a7c0bde1edef667aebd51e96f4279cbcc1e4ef1e78abc31e06efa778bba1dbeed67673b15d78eb37553a85d30e8f74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b5bc8ddb6e93729b82db86d7b699b3ad946c6360daf4d716b4357daacd4d6a234eda64d29690345da1cd0567e33cd9d4ce166c333d98ccbd65a32ad944c9a648b221900c7763731958bac54625b109872c30613b07982ac0c601afe97e2be85efaf5979abc45ddaec9752ba05cbae3970ab7c5b9ada96c2b585a7ad1967ab34595ac89632b10583abf95ecaed5722b6d5a4ac95602add55caa554eaa51516a8253ca9c14cea5e52aa931486a3a518a8a143ea16506a8113f69f24f4a7813ae9ce4e326f53689ac4d1a6693229894c025dd2dc9664aea55129694249ca4c124e91e48aa4312068fa478a3a11be8d6466a3111768b2455228513088f44321f50ea86c431a1690a484942020dd05c82540e204d0148013fc1fbcfcc7dd3ea1f2cf847b93d81e9cf3c7953c61e0cef47723b49d80eae74e3a29cf0e6672a3909c60e1e70637e9bd0dd66e236c9b40d8e6be35a9ab0d4669a3489a20cfe6763369990cb66523249900c6e62e3129870c2660a30097e0bde5e62ee9750b965c22dc96c0b4e59e2ca9630b0657a2b895a0abe5562a69510a765322949480a2e50e28293f09e64ea270936099e4c625e92d09564a224c924090e47e23a91b48c845b2291124880437217109483841320510047f03ef1f30f747a83cb1e10ee47603a71cf0e547183831bd0dc46d035f1ab0d3468833b1990ca46403171870c145f82f31758b885b22d01638af856a2ac1518a6852228813f89d84da26412d894849224011b88b844a21c10988284021f80f787983ba1d40e587083721b00d3867832a18c0c185e82e21680af855829a14409d84c825212008b843820a0fc07983a81c20d8067831817a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 7 0x78ed45e68c982f064ad
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x75ba9d3e9747a1cfe773799cae471f8dc4e1f0b83c0df6f779bbdd6e771b7db6d767b2d8ec35faed6eb357aad4e9f4da5d268f45a1d067f3d9dce66f3599cc65f2d95ca64f2591c863f1d8dc662f1589c461f0d85c260f0581c05fefd7dbe5eef579bc5daeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0xf1787c1dfef777b9dbed767b1d7eaf2f93c5dfed35177
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x78bc3e0eff7bbbdcedf6bb3d8ebf3badcde672f95c9e471f8dc5eaf13a9c3e1707a7c0dfefb7bbce96ef75b9dc6df6db5da6cf65d1d8ec35faed6eb357aad4ea34fd0d369749a3d1687419fcf677399bcd6673197cb6572993c9647218fc7637198bc56271187c36170983c1607017fbf5f6f97bbd5e6f177e7ddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x8ca251147ae5ff13c9e440e1a9b489fd0340aade305a0d6bf20ca84f9ace739a7596db99da399bb0e56990d93298d7acd92ddbb57ed05a15c943b1b078238be13d196c38997887231789415ca45a290f46addfb11a6d3c0a189a491f9013faa5df039fd73ee0aa7501a8e538a6d92d998dab9daed657144a12c980602f91de3b97ccf5a960923c1a87c218ae1bd594c48a17c89241709817cb464690d45ad5f70fa5d44061699499e4f13ea9ddb019ed7bea08a2509a4e337a658ed797db3a1b0d5579489f2b978642d90debbd7ab75b1647c3d1a0800a04e23d98cc58a9808b251689c19cc46c6d0b44acdf30da4d4c0214954a1e8ef3da95cae39dd8389c2a3549a0e136a5d8ad596dbba5b2d45814c9d2a970682b8fdf3c172b8879687f1f198840c03e2bdd8ecc8b1848d26160a01bcd474710943ac5ef0ba3d53fe12964e1eced3ca8dcee19cd8b8dc0a45519cdf35a5586d395dc3a9b4d3589509b299686c298edfbc574c08816c8120190880e02e33e190cd8b9888f27150a41dce47c750742abdeb09a2d5bfa10974e9f0eb3ba85d2df9bd9391bea555998dd34a4d82d194dcbadb6d25915498391c070278de03c976c18897083211888c1001e3be592ce8c18c912815d741fcf484790541ab5e707a1d63f60e984f1f4e93aa7dd6dd9ad9b95bca656194db33a457ecf93dd3b1b8d159958963a1b874258ce0bcd78c2891748522180901200
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1c1f18104a463391c721a1d970fa9e5c164f49b5e375fd185cb69f71c9ed7af1199d56ef99ddf762f39addf73fc1e1280fc5c1d061bcbc4d1e0ac34093616c94391405c0c692c11c6c250a00ccc5539385a0bf5727518ef6f335e561a84fe5d1d865bebd4d84c6a573c9e2ad34897636d94b95425d0ce97656e95399445e0d69875cbc3d0dfebb3b8cf7f7b9bbcd5e6b13ecedf2b73a8cbe1be662289005e1e069c0be4e1e8b0360a36970963a148600e6a34f638fb6d2f6490371303c40312114cc8010908c680d8f4be8151b9e3f41b1e174fc981c968f69eb38b819ebe56a7116ee6eb31e360a7cfa5b1c85dbabb4c884866543aa5960513924d68d57b44162d279c526b56b84466553b9daa9328875a152ca75c325b4da248e04e16029a0ae10108c8cad44828564c361950ca0209890d0d76320926a45aad48c45eb79f0995d36df91d9f561f31a9dd7b8ba080c8a8764c25f73db8acdeb3e2602782c382d1f0f79ddff86373dafe0747c5e2b9dcdc4d1602bd3c8d7837de15f8546e593da75397aac4da29dadc65ae9529843ba9db5ca5cea531883daa1f2098d0aa76480c4a4734a2d5acf048ac9a6f48acd6590b75325508e76b23d40b16134dc8814928d68c562958ce040a85307e6eaf1367a2c8e03c7d2e0ec31d9fcfcc28352b1c02232299d12ab6681c524b36a3d62b0c75b2952883733551c9f58305a4e34024544b362310662208800
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x8d47e3f48aee0315cae4c121c9c8ca023f48aee0315cae44121ca98c9b23f48aed9b15cae43ea1d0f8c9b23f48aed9b15cae43e9810f8c9923f29aed7b15cae43e998cf8c9909329aed7821d08d47e3f48aee0315cae4c121c9c8ca023f48aee0315cae44121ca98c9b23f48aed9b15cae43ea1d0f8c9b23f2daed9b15cae43e9810f8c9923f29aed7b15cae43e998cf8c9909329aed7821d08cc7e3f48aee0315cae44121c9c8ca023f48aee0315cae44121ca98c9b23f48aed9b15cae43e9bb0f8c9923f2daed7b15cae43e9810f8c9923f29aed7b15cae43e998cf8c9909329aed7821d08cc7e3f48aee0315cae44121c9c8c9fa3f48aee0315cae44121ca78c9b23f48aed9b15cae43e9bb0f8c9923f2daed7b15cae43e980cf8c9909329aed7821cae43e994cf8c9909329aed7821d08cc7e3f48aee0315cae44121c998c9fa3f48aeddb15cae43ea1ca78c9b23f48aed9b15cae43e9bb0f8c9923f2daed7b15cae43e97acf8c9909329aed7821cae43e994cf8c9909329aed7821d08cc7e3f48aee0315cae44121c998c9fa3f48aeddb15cae43ea1ca78c9b23f48aed9b15cae43e9bb0f8c9923f2daed7b15cae43e97acf8c9909329aed7821cae43e994cf8c99093291657821d08cc7e3f48aee0315cae44121c998c9fa3f48aeddb15cae43ea1ca78c9b23f48aed9b15cae43e9bb0f8c9923f29aed7b15cae43e97acf8c9909329aed7821d0
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0xc5f371388c3e1b0b84c1e0b03801bdfafb7cbddeaf37817ddaeb7415dcae370b7dbadb6c1188ad3680fd9acba7b1d8ac3600b85abb5c0984ab210ab83aab540582aa208038180a04a58080200c573a8b44a1d0a8340c24fa7b3ce1cea73389bcda6b34ddcca6330dbcba5b2c95caa5328d7ebad124d5d9643208fd863b1cd1e8a3318cfe7a2b9c89e6a2310cbe5a1b94c9e4b239083e3b1b8cc5e2a03007fbf9fafcc1be9f2f8bfce5eaf479bc9e2f0bbbb9db2fb9ba9d2e873b99cae4b5daad2e0b3d99badc6dd89b2d8afd79ab17add6a295867d5a20cca9d4a1950a7d3a9b4c61d2a9348a3d197abc5dae972b89fad96af79dce962b057bc55aac99bb5533097a994aa451a8942a093c9a4a9c91c8932984bc792a948dc69a9188bc5a2b1445c4a228887c3a1b0c85c2a13083fc1a0b0481c08f2783b9d8ea747d9c8e2f87bbd8da6c35bc8d26877bb8caec75988c2602f978ba5c71b89c2586fb78aa5429b68a2506bb59aad469b49a2d023b399a4465b2992c863b198ac43f30982c05faf86a34198c862305b8b85ab459ac8522813ab84a2455aa842a8538783a1c0d86832184fa793a144da68225307a581a0c49a49229047a391a8c01a29120043a190a8441a0902803f9f8fa7c3d9eb83c0dfefb7bbc39eeb7270379bb6bb4d99ab63b03399b5a6431eab53a8d3e9b4ba42d968b3a02b95b3a54cd94b3398279389a4c259289248c79188a00
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1ff371388c3e1b0bc721e0b03801bdfafb7cbddeaf37817ddaeb7415dcae370b7dbadb6c118882bc50f8fb6da7b18eb65600b85abb5c0984ab210ab83aab540582aa208038180a04a580803c8c573a8b44a1d0a8340c24fa7b3ce18ab85389bcda6b34ddcca6220dbcba5b2c95caa5328d7ebad124d5d9643208fd863b1cd1e8a3240cfe787b9c89e6873c9cbe588394c9e4b239083e3b1b8cc5f3e03007fbf9fafcc1be9f22cbfce5eaf47989b94f0bb90b8d2fb9ba9d2e873b99cae4b5daad2e0b3d99badc6dd89b2d8afd781317add6a295867d5a20cca9d4a1950a7d3a9b4c61d2a9348a3d197abc5dae972b89fad96af79dce962b057bc55aac99bb55330dc2994aa451a8942a093c9a4a9c91c8932984bc792a948dc69a918d645a2a3645c4a228887c3a1b9585c2a13081dc1a0b0481c08f2783b9d8ea747d9c8e2f8e23d8da6c35bc8d26877bb8caec75988c2602f978ba5c71b89c2586fb78aa3cb2368a2506bb59aba169b49a2d023b399a4465b2992c863b198ac43f30982c05faf86a34198c862305b8b85ab459ac8522813ab84a2455aa842a8538783a1c0d86832184fa793a144da68225307a581a0c49a49229047a391a8c01a29120043a190a8441a0902803ff2cfa7c3d9eb83c0dfefb7bbc39eeb7270379bb6bb4d99ab63b03399b5a6431eab53a8e669b4ba42d968b3a02b95b3a54cd94b3398279389a4c259289248c79188a00
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0x9c00000000028000000000000000000000000000000000000001500122400122400000000000000000000000000000000000220000000000000000000040c000000000000400000000000000000000000000000000000a00028000029f0000c00000000000000020000000000000030000000032c00172c00000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000028002600000000000300000004000000000000000000000010000000000000000000000000000000000000000e140000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000580000000000000000000000000000000000000000
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x70c6a34198c86230dd8b85bb7148a04e25126bf5c21d58783a1c0d8683218d1e88299fcf047380fcd0341997cb6532792c8e40078ec6e339f8ae6f3397cae4f238fc6e2f12ffc2e0f037fbedeef2efbadcee2e7b6daed367b2d8ec2d76ad6eb2cfaad4e9f4da5d257ebda1d056eb59dac66ead99cc54ea595a853e9d4da663e9549a451e8d89c461f0d85c24ff0581c04eefd7dbe5eef579bc4ceed75ba4bee571b85bedd6db649e4d25b448e4565b258e3d61b046e355dae45e2d598a55e2555aa43e1d518642e15098452e0d058240e0545a250e8541a03ee7d3d9e3dded399c4de6d359a3be6531763ae5d2d964ae55299438dc4e19237dbd219047db51d8e35dad196a34da4d16844d9ccd8832d94c96431d8cc56241d84c1602fd7d01803fdfcfd7e2ddf4f95a2cd64f57a3cd5cf1782ad54ed5429dd4e97439dcce57227d3c9d7026d34dd6e36d2cd96c24d24914823d1c8d4633d14896621d0c854220d04814030cfc7d3e1ecf4bd5e2ed74b95c1cd6cb5381bcdcb1582bcd4ad5619ccca93218d4ca55228d44a15016cb4594e15cac994c25ca4954a13c9c4d2612c94492422c8c454410c8441200fc7c3d1e0ec74391c0dc6c793c1dcec753a0bce471160ac546d361ac4c693408c44651007cc4613017cbc5d2e05c2c152c04c24550814c1c512802c14090401c0c050211c04012273b518bc1da6cd629d4c2311588c35f0f277354fe54
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0xce84b379acce632f96cae532792e76431f8ec6e33178ae3e230f86e26130782c0e02ff7edf6f6f77addde2ee11bb5d6e973d9ecae16fd86bed9adb56aed167d469ec9a6d2e9347a2af6833f9e08672b157ab556a95307d46a14fc8d36994ba55269147c4d168943c2d06813f9f4f6793bbedf01d37bc836693399032612fb95c6592bb75b6516b935a64923b35964163b1586c15f8d576b95bad566291389446210fa9436190ba702e1107834160903a3406000aa13f5f8fb7d3e5f0f79d4e670f39b4d5e0ef774c5d8eb974b5d009954a41127714940edf914840d1f8f476391b6b46631178b455a0cf6733598cb8732590058542588c36101180bf8100d78ff7f2e570b75b2d568b37b3d5e8af793c558ab553b550a7753a404e773395c8e34f385c09b6f375b8db6d365b0d749355a8d369345188b4522510876521508c763315007f3f304f87b5f2f4f0bb5d1d4e873391c4e06f592c5606b572b4d067332a4c8635329548a351285409f2d27538574d26530974b255289300a45208f47234904723114884343104808341204783b1d1f470373d1e468773b0c4602f170b4582b371b4d827351a4480011194401f31184c05f2f174b85b0b164b0132b154a85329144a04f27134984b251279bcce5f2b93c82171b8a3f1f0f787c2e08e781bf1b0d77833196eb73b8dbedb6bb4150a451b1130975c23d608755a90f074381b0d0643017d08542800
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0x4090680da9fdd002022032066a6fbe044044076266a6fbe04604c07626fb7fbe04e26c07627fb7fbe04e26c07627fb7ffe04e26c076a7fb08000
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x40000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000015402a0000000000400042801580000100000000004000000000100000000004000000800140000040000000000000100000000004000000000010001540282000000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000200014000000000000401540280080000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a015000081552a0000402a15000080154a00004002850000800140000040000000001000000000000000000405000000080040000000001000000000040000000001000000402a15000080154a000000000400000000010000400000000095402a4000428015800001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000015402a0000000000400042801580000100000000004000000000100000000004000000800140000040000000000000100000000004000000000010001540282000000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000200014000000000000401540280080000000040042801508000000000001014000000200000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a015000081552a0000402a15000080154a00004002850000800140000040000000001000000000000000000405000000080040000000001000000000040000000001000000402a15000080154a00000000040000000001000015402a00000000004000428015800001000000000040000000001000000000040000008001400000400000000000001000000000040000000001000015402a0000000000400042801580000100000000004000000000100000000004000000800140000040000000000000100000000004000000000010001540282000000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a01500000000000001014000000280154a00004002850000800140000040000000001000000000000000001020001400601540280080001000000042a015000081552a0000402a15000080154a00004002850000800140000040000000001000000000000000000405000000080040000000001000000000040000000001000000402a15000080154a00000000040000000001000015402a00000000004000428015800001000000000040000000001000000000040000008001400000400000000000001000000000040000000001000015402a0000000000040042801508000100000000004000000000100000000004000000800140000040000000000000100000000004000000000000401540280080000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a01500000000000001014000000280154a00004002850000800140000040000000001000000000000000001005000000200040000000001000000000040000000001000000402a15000080154a00000000040000000001000040000000001000000000040000000001000000000040000000001000000000040000000001000000402a15000080154a00000000040000000001000015402a0000000000400042801580000100000000004000000000100000000004000000800140000040000000000000100000000004000000000010001540282000000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000200014000000000000401540280080000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a01500000000000001014000000280154a00004002850000800140000040000000001000000000000000000405000000080040000000001000000000040000000001000000402a15000080154a00000000040000000001000040000000001000000000040000000001000000000040000000001000000000040000000001000000402a15000080154a00000000040000000001000015402a0000000000400042801580000100000000004000000000100000000004000000800140000040000000000000100000000004000000000010001540282000000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000200014000000000000401540280080000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a01500000000000001014000000280154a00004002850000800140000040000000001000000000000000000405000000080040000000001000000000040000000001000000402a15000080154a00000000040000000001000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000015402a0000000000400042801580000100000000004000000000100000000004000000800140000040000000000000100000000004000000000010001540282000000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000200014000000000000401540280080000000040042801508000100000000004000000000000001000014000200800140000040000000001000000000000000001020001400601540280080001000000042a015000081552a0000402a15000080154a00004002850000800140000040000000001000000000000000000405000000080040000000001000000000040000000001000000402a15000080154a0000000004000000000100004a8015800001000000026a80150000400080000020001400200020000400402a850100000000480000000010802a0014004042a8150000400281000008000000040000012000001000020020001000000000000018402a95000042aa150001
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 15 0x4400230b6e16dc2d785b70b5e16ac2c9858c014e16bc2d785bb0b4616dc2d385ab0b10001005385ab0b6616dc2d585b30b4e16bc2c20004014e16ac2d985b70b66169c2d585ab0b10001005385af0b5e16dc2d985a70b56169c2c60004014e16bc2d985b30b5e169c2db859f0b10002005385af0b5e16dc2d785ab0b66167c2c40008014e16bc2d985b30b5616bc2d9859f0b10002005385af0b6616cc2d585af0b5e168c2c600040110008c2dd85af0b6e16bc2d985ab0b261630044001c000616bc2db85af0b6e169c2c9858c0110008c2dd85b30b5e16cc2d985ab0b26163000000000000000000000070b6800100000000000000000000000000e16d000200000000000000000030b70001000385b8000000000000000000000000000000000e16ec2dc00040000000000185b8000800000000000000e16e000000000000001c2dc00030b70001000000000000000000000000000001c2dc00000000000c2dc00040000000000000030b70001000000070b70000
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 15 0xc0c213201fe033004c806600660000c1477f5c0000000000000000000000000000000000000a712c81651480de3206c49e4a580003048c12462729a624f172e62c52e5c2e5c0002520b31200000000000000000000000000000000000000c6917e24848c199e5448eaaa5a00006211884bb525e691f43037790b234ea908000189c627000000000000000000000000000000000000009b066572b0bb163195d25a525a80007976601a412ab3327857706328aee12ee200024ffb28f9eba5ddd1e5b01f78e7231ea8d800018a862a58215004855cd5614011aac1aac0002a0c46c2
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0x4304221121020f20e20d20c20b20a2092082072062052042032022012001ff1fe1fd1fc1fb1fa1f91f81f71f61f51f41f31f21f11f01ef1ee1ed1ec3bb3ba3b93b83b73b63b53b43b33b23b13b03af3ae3ad3ac3ab3aa3a93a83a73a63a53a43a33a23a13a056f73e56d56c56b56a56956873773673573473373273173072f72e72d72c72b72a72972872772672572472372272172071f71e71d8ec8eb8eaab9ab88e78e6ab5ab4ab3ab2ab1ab0aafaaeaadaacaabaaaaa9aa8aa7aa6aa5aa4aa3aa2aa1aa0a9fa9ea9da9ca9b8ca8c98c88c78c68c58c46f36f26f16f06ef6ee8bd8bc8bb8ba8b98b88b78b68b58b4a83a82a81a80a7fa7ea7da7ca7ba7aa798a88a78a66d56d46d36d25015004ff4fe4fd4fc6cb6ca6c9898897896895a64a63a62a61c30c2fc2ec2dc2cc2bc2ac29c28c27c26c25c24c23c22c21c20c1fc1ec1dc1cdebdeac19c18c17c16de5de4de3de2fb1fb0ddfddedddddcddbddadd9dd8dd7dd6dd5dd4dd3dd2dd1dd0dcfdcedcddccdcbdcadc9f98dc7dc6dc5bf4bf3bf2bf1a20a1fa1ea1d84c84b84a84984884784684584484384284184083f83e83d83c83b83a83983866766666566466366249149048f48e2bd2bc2bb2ba2b92b82b72b62b52b42b32b22b12b02af2ae2ad2ac2ab2aa2a92a82a72a62a50d40d30d20d10d00cf0ce0cd0cc0cb0ca0c90c80c70c60c50c40c329229129028f28e28d28c28b28a28928828728628528428328228128027f27e27d27c27b27a27927827727627527427327227127026f26e26d26c26b26a26926843743643543443343243143042f42e42d42c42b42a42942842742642542442342242142041f24e24d24c24b24a24924824724624524424324224124023f23e23d23c23b23a23923823723623523423323223123022f22e22d22c22b22a22922822722622522405305205105004f04e04d04c04b04a0490480470460450441ce1a818b18416916616213a13011811511110d0f80f20ee0d507f054
def alpha (i : Fin 10) : ℕ := alphaCode i.val
def beta (j : Fin 464) : ℕ := betaCode j.val
def colour (e : Fin 10 × Fin 464) : Fin 4157 := Fin.ofNat 4157 (alpha e.1+beta e.2)
def pivotCell (g : Fin 4157) : Fin 10 × Fin 464 := finProdFinEquiv.symm (Fin.ofNat 4640 (pivotCode g.val))
def freeCell (d : Fin 483) : Fin 10 × Fin 464 := finProdFinEquiv.symm (Fin.ofNat 4640 (freeCode d.val))
private def opposite (d : Fin 483) : Fin 10 × Fin 464 := finProdFinEquiv.symm (Fin.ofNat 4640 (negativeCode d.val))
private def forward : Fin 4157 ⊕ Fin 483 → Fin 10 × Fin 464 := Sum.elim pivotCell freeCell
private def backward (e : Fin 10 × Fin 464) : Fin 4157 ⊕ Fin 483 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<4157 then .inl (Fin.ofNat 4157 i) else .inr (Fin.ofNat 483 (i-4157))
private abbrev pivotInversePred (i : Fin 4157) : Prop :=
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
private def pivotInverseUntil4157 : CriticalFifthIdentity.Read pivotInversePred 4157 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4130) 27 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 4157) : pivotInversePred i := pivotInverseUntil4157.holds i i.isLt
private abbrev freeInversePred (i : Fin 483) : Prop :=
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
private def freeInverseUntil483 : CriticalFifthIdentity.Read freeInversePred 483 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil448) 35 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem freeInverse (i : Fin 483) : freeInversePred i := freeInverseUntil483.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 4157 ⊕ Fin 483) ≃ (Fin 10 × Fin 464) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)
private abbrev pivotColourPred (i : Fin 4157) : Prop :=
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
private def pivotColourUntil4157 : CriticalFifthIdentity.Read pivotColourPred 4157 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4125) 32 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 4157) : pivotColourPred i := pivotColourUntil4157.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 4157) : colour (pos (.inl g))=g := pivotColour g
def norm (d : Fin 483) (l : Fin 11) : ZMod 24943 := B464Numbers.data.normal d l
def probe (l : Fin 11) : Fin 483 := Fin.ofNat 483 (probeCode l.val)
def ch (c : Fin 20) : Fin 483 := Fin.ofNat 483 (chordCode c.val)
def cycles (d : Fin 483) (c : Fin 20) : ZMod 24943 :=
  let v := cycleCode (d.val*20+c.val)
  if v=2 then -1 else (v : ZMod 24943)
def arm (i : Fin 10) (c : Fin 20) : ZMod 24943 := (armCode (c.val*10+i.val) : ZMod 24943)
def recov (c : Fin 20) (i : Fin 10) : ZMod 24943 := (recCode (c.val*10+i.val) : ZMod 24943)
private def tree (t : Fin 463) : Fin 483 := Fin.ofNat 483 (treeCode t.val)
private def forestForward : Fin 463 ⊕ Fin 20 → Fin 483 := Sum.elim tree ch
private def forestBack (e : Fin 483) : Fin 463 ⊕ Fin 20 :=
  let j := forestInverse e.val
  if j<463 then .inl (Fin.ofNat 463 j) else .inr (Fin.ofNat 20 (j-463))
private abbrev treeInversePred (i : Fin 463) : Prop :=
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
private def treeInverseUntil463 : CriticalFifthIdentity.Read treeInversePred 463 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil450) 13 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 463) : treeInversePred i := treeInverseUntil463.holds i i.isLt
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
private def forest : (Fin 463 ⊕ Fin 20) ≃ Fin 483 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)
private def height (v : Fin 464) : ℕ := label v.val
private def stop (v : Fin 464) : ℕ := finish v.val
private def parent (v : Fin 464) : Fin 464 := Fin.ofNat 464 (parentCode v.val)
private def prev (v : Fin 464) : Fin 464 := Fin.ofNat 464 (prevCode v.val)
private def jumps (v : Fin 464) : ℕ := jumpCode v.val
private def child (t : Fin 463) : Fin 464 := Fin.ofNat 464 (childCode t.val)
private def down (t : Fin 463) : Bool := downCode t.val==1
private def head (d : Fin 483) : Fin 464 := (freeCell d).2
private def tail (d : Fin 483) : Fin 464 := (opposite d).2
private abbrev heightInvPred (v : Fin 464) : Prop :=
  Fin.ofNat 464 (dfsCode (height v))=v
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
private def heightInvUntil464 : CriticalFifthIdentity.Read heightInvPred 464 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil450) 14 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 464) : heightInvPred v := heightInvUntil464.holds v v.isLt
private abbrev childInvOkPred (t : Fin 463) : Prop :=
  Fin.ofNat 463 (childInv (child t).val)=t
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
private def childInvOkUntil463 : CriticalFifthIdentity.Read childInvOkPred 463 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil450) 13 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 463) : childInvOkPred t := childInvOkUntil463.holds t t.isLt
private abbrev verticesPred (v : Fin 464) : Prop :=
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
private def verticesUntil464 : CriticalFifthIdentity.Read verticesPred 464 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil448) 16 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 464) : verticesPred v := verticesUntil464.holds v v.isLt
private abbrev edgesPred (t : Fin 463) : Prop :=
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
private def edgesUntil463 : CriticalFifthIdentity.Read edgesPred 463 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil440) 23 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 463) : edgesPred t := edgesUntil463.holds t t.isLt
private abbrev treeRowsPred (t : Fin 463) : Prop :=
  ∀ c : Fin 20, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 24943) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 24943) height stop child down t (tail (ch c)))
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
private def treeRowsUntil463 : CriticalFifthIdentity.Read treeRowsPred 463 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil456) 7 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 463) : treeRowsPred t := treeRowsUntil463.holds t t.isLt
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
private abbrev oppositeOkPred (d : Fin 483) : Prop :=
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
private def oppositeOkUntil483 : CriticalFifthIdentity.Read oppositeOkPred 483 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil480) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 483) : oppositeOkPred d := oppositeOkUntil483.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 483 → ZMod 24943)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 24943)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 483) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 464 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 464 => Fin.ofNat 463 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 20, arm i c=CriticalFifthIdentity.fold 483 (fun k =>
    let d := Fin.ofNat 483 k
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
  ∀ j : Fin 20, (if c=j then (1:ZMod 24943) else 0)=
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
theorem chordEq (c j : Fin 20) : (if c=j then (1:ZMod 24943) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j
private abbrev normNumeralsPred (d : Fin 483) : Prop :=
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
private def normNumeralsUntil483 : CriticalFifthIdentity.Read normNumeralsPred 483 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil480) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 483) : normNumeralsPred d := normNumeralsUntil483.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 483) (l : Fin 11) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 464 → ZMod 24943)
    (zero : ∀ g : Fin 4157,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 464) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 24943) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e
end B464Physical
namespace B464Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 464 → ZMod 24943)
    (zero : ∀ g : Fin 4157,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 11 → ZMod 24943,∀ d : Fin 483,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 24943) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col
end B464Physical

end

section

namespace B464Physical
open CriticalOrbitVerifier
def chart : Chart 24943 10 464 4157 11 483 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity
end B464Physical
namespace Friedland464
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
local instance : Fact (Nat.Prime 24943) := ⟨by norm_num⟩
private abbrev projectedColor (d : Fin 483) : Prop :=
  B464Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=4157) B464Physical.chart.α B464Physical.chart.β (B464Physical.chart.pos (.inr d))).val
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
private def colorThrough483 : CriticalFifthIdentity.Read projectedColor 483 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough480) 3 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private theorem colors (d : Fin 483) : projectedColor d := colorThrough483.holds d d.isLt
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,464,4062] 4157 :=
  B464Numbers.rank_from_chart B464Physical.chart colors (fun _ _ => rfl)
end Friedland464

end

end CaseTop464

namespace Friedland464

theorem rank : Arxiv.«0805.3777».IsGenericRank [10,464,4062] 4157 :=
  CaseTop464.Friedland464.rank

end Friedland464
