import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Complex generic rank of 10 by 510 by 4457 tensors

The first two factors use a cyclic orbit over the field of order 45691.
A spanning forest reduces the physical equations in 531 free matrix
cells to 13 independent normals. Leading-coefficient extraction proves
ordinary tangent injectivity for 40 successive marks. The explicit
short-packet inverse certificates give the necessary marked tangents,
and common specialization assembles them into a spanning witness at
the dimension-count ceiling 4569.
-/

namespace CaseTop510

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

namespace B510Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (oneAt flat flat_lt)
local instance : Fact (Nat.Prime 45691) := ⟨by norm_num⟩
private def normalWordsPage0 : Array ℕ := #[
  0x1b27900000000b27a00030001000000010000000000000000,
  0x1000000010001b27ab27ab27a00000000000000000000,
  0x2b27ab27a0001b27a00030001b27a0001b27ab27ab27a0000,
  0x1000100000000b27ab27ab27a00000000b27a00000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0x1000000000000b27a0000000000000000000000000000,
  0xb27ab27a000000000001000000000000b27a000000000000]
private def normalWordsPage1 : Array ℕ := #[
  0x10000b27a0001000000010001000100000000000000000000,
  0x10001000100000000000100010001,
  0xb27a0001000000000001b27900000001b27a0000000000000000,
  0x1000100000000b27ab27ab27a00000001b27ab27a0000,
  0x10000b27a0000000000000000,
  0xb27ab27a00010000b27ab27ab27a,
  0x1000000010000b27ab27a000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000]
private def normalWordsPage2 : Array ℕ := #[
  0x1b27a000000000000000000000000000100010000,
  0xb278b27ab27ab27a00020001000100000000000100010000,
  0xb27900010001b27a0001b278b27a0001b27a0001000100010000,
  0x1b27a000000000000000000000000000000000000,
  0x2000000010001b27a00000000000000000000b27a0000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage3 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage4 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb27ab27a0000b27a0000b27a00000001b27a0000000100010000,
  0x1b27a00000000b27a00030001000000010000000000000000,
  0xb27ab27ab27a00000000b27ab27a0000,
  0x2000000010001b27a0000000000000000000000000000,
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a]
private def normalWordsPage5 : Array ℕ := #[
  0x1,
  0x10000,
  0x10000b27a000100000001000100000000b27a0000b27a0000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a]
private def normalWordsPage6 : Array ℕ := #[
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a]
private def normalWordsPage7 : Array ℕ := #[
  0x1,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000100000000b27ab27ab27a00000001b27a00000000,
  0x100000000,
  0x10001b27a0000000000000000]
private def normalWordsPage8 : Array ℕ := #[
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000]
private def normalWordsPage9 : Array ℕ := #[
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000,
  0x1000000000000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1b27ab27a00000000000000000000000000000000,
  0x1000000010001b27ab27a000000000000000000000000]
private def normalWordsPage10 : Array ℕ := #[
  0x1000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0xb27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000]
private def normalWordsPage11 : Array ℕ := #[
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000]
private def normalWordsPage12 : Array ℕ := #[
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000]
private def normalWordsPage13 : Array ℕ := #[
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb27ab27a0000b27a0000b27a00000001b27a0000000100010000,
  0x1b27a00000000b27a00030001000000010000000000000000,
  0xb27ab27ab27a00000000b27ab27a0000,
  0x2000000010001b27a0000000000000000000000000000]
private def normalWordsPage14 : Array ℕ := #[
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000]
private def normalWordsPage15 : Array ℕ := #[
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a,
  0x1,
  0x10000]
private def normalWordsPage16 : Array ℕ := #[
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a00010000b27ab27a0000,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000]
private def normalWordsPage17 : Array ℕ := #[
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000]
private def normalWordsPage18 : Array ℕ := #[
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000]
private def normalWordsPage19 : Array ℕ := #[
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0xb27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage20 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27a0000b27a000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage21 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage22 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a000000000000000100000001000100010000]
private def normalWordsPage23 : Array ℕ := #[
  0xb27ab27ab27a00000000b27ab27a0000,
  0x2000000010001b27a0000000000000000000000000000,
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a]
private def normalWordsPage24 : Array ℕ := #[
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a]
private def normalWordsPage25 : Array ℕ := #[
  0x1,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a00010000b27ab27a0000,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000]
private def normalWordsPage26 : Array ℕ := #[
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000]
private def normalWordsPage27 : Array ℕ := #[
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000]
private def normalWordsPage28 : Array ℕ := #[
  0x1000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0xb27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000]
private def normalWordsPage29 : Array ℕ := #[
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000]
private def normalWordsPage30 : Array ℕ := #[
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000]
private def normalWordsPage31 : Array ℕ := #[
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0xb27ab27ab27a00000000b27ab27a0000,
  0x2000000010001b27a0000000000000000000000000000]
private def normalWordsPage32 : Array ℕ := #[
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000,
  0x10000b27a000100000001000100000000b27a0000b27a0000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000]
private def normalWordsPage33 : Array ℕ := #[
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a,
  0x1,
  0x10000]
private def normalWordsPage34 : Array ℕ := #[
  0x100000000,
  0xb27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000100000000b27ab27ab27a00000001b27a00000000]
private def normalWordsPage35 : Array ℕ := #[
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000]
private def normalWordsPage36 : Array ℕ := #[
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000,
  0x1000000000000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000]
private def normalWordsPage37 : Array ℕ := #[
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage38 : Array ℕ := #[
  0xb27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage39 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage40 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb27ab27a0000b27a0000b27a00000001b27a0000000100010000,
  0x1b27a00000000b27a00030001000000010000000000000000]
private def normalWordsPage41 : Array ℕ := #[
  0xb27ab27ab27a00000000b27ab27a0000,
  0x2000000010001b27a0000000000000000000000000000,
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000,
  0x10000b27a000100000001000100000000b27a0000b27a0000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a]
private def normalWordsPage42 : Array ℕ := #[
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a]
private def normalWordsPage43 : Array ℕ := #[
  0x1,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a00010000b27ab27a0000,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000]
private def normalWordsPage44 : Array ℕ := #[
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000100000000b27ab27ab27a00000001b27a00000000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000]
private def normalWordsPage45 : Array ℕ := #[
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000]
private def normalWordsPage46 : Array ℕ := #[
  0x1000000000000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000010000b27a0000000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000]
private def normalWordsPage47 : Array ℕ := #[
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27a0000b27a000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000]
private def normalWordsPage48 : Array ℕ := #[
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000]
private def normalWordsPage49 : Array ℕ := #[
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000]
private def normalWordsPage50 : Array ℕ := #[
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a000000000000000100000001000100010000,
  0xb27ab27ab27a00000000b27ab27a0000,
  0x2000000010001b27a0000000000000000000000000000,
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a,
  0x1,
  0x10000]
private def normalWordsPage51 : Array ℕ := #[
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000]
private def normalWordsPage52 : Array ℕ := #[
  0x100000000,
  0xb27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a00010000b27ab27a0000,
  0x10000]
private def normalWordsPage53 : Array ℕ := #[
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000]
private def normalWordsPage54 : Array ℕ := #[
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000]
private def normalWordsPage55 : Array ℕ := #[
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000]
private def normalWordsPage56 : Array ℕ := #[
  0xb27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage57 : Array ℕ := #[
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27ab27a0000b27a000000000000000000000000000100010000,
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage58 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000,
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0xb2780000b27ab27a00020001000100000000000100010000,
  0x100000000000000000000000000000000000000000000]
private def normalWordsPage59 : Array ℕ := #[
  0x10000b27a0001000000000000000000000000b27ab27a0000,
  0xb27a0002000100000001b279b27ab27a00000000000000000000,
  0x1b279b27a0000b27a0002000100000000b27a000000000000,
  0xb27a00000001b27a000000000000000100000001000100010000,
  0xb27ab27ab27a00000000b27ab27a0000,
  0x10000,
  0x10000b27a000100000001000100000000b27a0000b27a0000,
  0xb27a00000001b27a0000b27ab27a00000000000100000000b27a]
private def normalWordsPage60 : Array ℕ := #[
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a,
  0x1,
  0x10000,
  0xb27a0001000000000001b27900000001b27a0000000100000000,
  0x1b27a00000000b27a00020000b27a00010000b27ab27ab27a]
private def normalWordsPage61 : Array ℕ := #[
  0x1,
  0x10000,
  0x100000000,
  0xb27ab27ab27a,
  0x1,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000]
private def normalWordsPage62 : Array ℕ := #[
  0xb27ab27a00010000b27ab27a0000,
  0x10000,
  0x100000000,
  0x10001b27a0000000000000000,
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000]
private def normalWordsPage63 : Array ℕ := #[
  0xb27ab27a000000000001000000000001b27a000000000000,
  0x1000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000,
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x10001b27a0000000000000000]
private def normalWordsPage64 : Array ℕ := #[
  0x10000000000000000,
  0xb27ab27a0000000000010000000000000000000000000000,
  0x1000100000000b27ab27ab27a00000000000000000000,
  0x100000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000010000000000000000000000000000,
  0xb27ab27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000]
private def normalWordsPage65 : Array ℕ := #[
  0x1000000010000b27a0000000000000000000000000000,
  0x10000000000000000000000000000,
  0xb27a0000b27ab27a00000000000000000000000000000000,
  0x100000000000000000000000000000000,
  0x1000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000,
  0xb27ab27ab27a0000000000000000000000000000000000000000]
private def normalWordsPage66 : Array ℕ := #[
  0x10000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000]
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55,normalWordsPage56,normalWordsPage57,normalWordsPage58,normalWordsPage59,normalWordsPage60,normalWordsPage61,normalWordsPage62,normalWordsPage63,normalWordsPage64,normalWordsPage65,normalWordsPage66]
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def annWordsPage0 : Array ℕ := #[
  0x17ab83c0e3030379a490caecb20dca78fa1354120ad974f399a2851b78ee358e1137d23419556327e7f2349142d1e64fc291e2a1a5829821c06f684e03b3674c59fc334e4231d58291b6414200d88273b27ff202b521d05f79e5392b8a70a3f32a1304f9453d0ac8c29bc6246915d4feb165f8c1e1b1949e725b226795224a73f049724065550a0941f9ea9aab09fa27527086cd7060b5e7654645feba9656fee75e86b0100cc314e9a7c027167787e3563df7e96a3d649d5806fa8348f215093822f5e2294cf553b68cc8c2e641d02db056c53927ba45fde81e592ce364e777e33809aeeaec846a647f5788038a47c2e5125a9be183a4af18f55078f90793a9d06a9175c6e3a75a932e7335d3c850657298709ad432510581c9faa1f2b927ad791391c9fa11279e3455073da065518e007629862a5c760dc6bce54d9383958ee19303ecb3ed8a15a28936cf4152c6732a8222d1d0d3850f694199e1825b11331057b52361ecd4889a554abcc41c5af5074d49685ad4a15ad7257710d37640ba65f725fe23cdfb0bc03b611a05e8e0ea29af117692590a468115f518c24cc3ec87d43013987ba2b430d44601b6f6f9180766348b22b1157379ee115a5ac087db12dc2a86b2d6052fea8f11250a523557e8fdea03f23b9418569af202a8d942dbb852d858425eb2e1737b6a79906a2885579741c296ce56d41a860012958485b966054a4f9213a6ea096b946ab88887a3a79e796020e769231230f598f23ce97bf6ae9032f4229536cab1b1145a3a53fb24c5a1fdd5c9494e63ffd917c53201896170a03b893848f862c6f84b53e076e5b6e557ff08224ac273ad81a7311498159a52328f879a68fb74620475fa21019fb954a0334214b051063ac0a954ce82d389b168ee7b059345348fe0b5d72098e239860646db08133c5108d3c72764c8a0964ef675d76f41b22858857af0fc35f137c8c340877b9365c59db0d750ec172248dd00a768af631631961524c94c78aa12a7da6ea818b6749328b626747251ff78823b26da47d2b9ca676471b78553c173afe8fec5cfba49d37217ba40f9798c87c2d012c654795a79e5b3cb05e4c37dcb07a42ce77ad5604271987af89489a79af69327c4065238511fa7f369e434f861bcb747255b0012d9f0400d965db62966c266b934b098faf8e3c82a836ca77fd2f19471a7fcc0ed93fa6265033157e9322d1930681174b9b786c32c042a34eb97888569658fc8dba2bba719c6164989f18b41fa45ebc05193e853e9f84e0725839d8269372206f52539463fc13b55082190c1a333686906a9a9a73ad5fc5af229bf179a709c3afae7d71744ca8487513a50da8fc655a6c9933ed81e495e31a3105ff76cb7ba92f2d6472173c39c36a1dae32165e9aab9e953d889223a5fb0e13132c67339ebd298137f77fff8a7685b3833722ed09ba1c460134a7166f827a71,
  0x10000084d058b43609d965f54290ca9588b717303907b4b524c9aaedb0fc67d2f4547b033112697b02a1e958158193e9904fa55ca4176a32a24310e1b478372af1fe336e5491ba9e5672461234542186227ae19e254392212393dab8e6b13a1355bbcae549353a6505efa8261af6690301c5d506d4c6951e8b0899215133940e992d839eb2a5446161c199e06b049785905944a60395e65128fd6ad01310d36051e6c1546161c8560489f76e929b5815561ea37b755660da8495854e993d621999c9535b24065828387d64edf605f9ca4a1894cf74b4d962eab738e38082f21ca41a4463e45a0608367525a13900761f87d9874607244029aaf4b12ee211f76511cda12e3a5b848f02862a38c84001e83a9fa46930f43029a91a4a7fa02c460fc3edfa7e14a3054b68c982e06286c55992dd4245e7ad93e7dafda41640905266c3ee5010f0c631a2909da863a4e996077534a961448780d1489fe61bb28f178bc51e70c8c512b172103406ebb4f794ce493a60fd84ccc981c6cd82ccf07e4aefd0cf22e621e7faded981605c365ce97ee335a973f10f03e1250698f7115e4a1bc9de583cc92812ed3086ca1cf9a3d1c4c33af49864f7763d01042485a65d5a4e3602e94ba1b696de91dac57d875ae0410a4e21b4a0450352d161c7c695d8d10336123618b4d3ab26614924038acc459b63a7e660a59367a31374279752b3c66b7323e079c4e0b85cc0fe070ea44dea0d394bb6ebe128ba31c2a0797fe62015f6585e6a2142412702aaaef310a3de5565f683962a85ef48957a82297fc60de33b530df7429154899fc43b24c0b6204823e166c01469528693791649805a339af2170354d4976169bff9cc6981162102a3852322c0b460c3863013e02fe962d108328b9a9d47a31931698d51dad2d5c196b9ab460429432b2234036212924fb5f4b0efb803976bd3fac81f995b219087730a74b8d488b269418421c27fa9e7e8b4f754193d99b447546412e97e1803905f551b1a67e989190bb79068cff9d0f3966abbd05860df06af948b397434b3d8a85ac6139981976aaee2287880ca36f45653f41598a7e4c1b6f4f47843e93f92b31ac30acfd30b49c3e64a126a3787f2e1b1b1551a48c162a9daff184c3a31307cc61c742e3593318a8022a73c91dd87b4e1c969c4f76ef051a733c8ca772f69ca96b8e1e291e5d145870d15e554f2582717fe7421001085b449329118441b51173586a11b533460a6330c82b5f8a7118240d5e485d7c68485b23b4282341315b116c9603982c840c811f2a721244dca71daec5817517578d01a0a61cfd41135cb65abaa5e94f83029a95818c730ad07689401c6b1068465bd8a6dea315665288be8d810dc108e50a6b005132df07eb46b025c902bf2d3332657c690dc79ef5401255b8674551a99b8c617c6ab15ca9832713763a8340a356347acd3c8f84ea716e6aec,
  0x1000000004d5b3ef87db0b05ba8d45f1db2040891afb27c187eee519314d28aca59c399187d64530d3e534c5d8930a673594d2cb63f0a8c9240c1a7ec34ed1a499beaa3184f977f4b48f40ec96a3827de6f3fa3589b0e78d44fd317a64d0a21c9986676c589ed53b4303384a63875a5a8839c8a4a65eb3beba02854c334578c7b29ef0b5e2bb966d244367fe609955c6a63677829058d4d003dbb6b22ac53355b90292cf14a1357509cad21ce93c8a5392ef62f49a67161816a4183f90c2a828b117e3a07b13aa9903deb077f7523345c2954112a28df6f044e5b52b483bf36a43a35a5ccb006199786e24a8e426119e5571e36d4119d9cce252c88a5b1eb71d70feaa004819626f40d39479f531444ff137e0d7590c22aa154c54fbc383bacbb2657527d3c83702f4773359196b2402021794d929cc60f4c5a0b53a270db726fa7d3b0f77d8c54f54f845b030d6c8ec123b339fd8489a2d833ca35a30812726d6ecb5edf744e52291d6d88645a7a5ca8894e9a34930922cb80ce244c2d450d76b190968f6d120c35660c8b20796778a27a74061762a52e5606a7992b50be565741e675ca434988268e0d73f932318fe3991e9d500a3438841cf935cc6dd0afce45d81d8e774eb1fa078c6e4ea47838b921e1186d199605d3b0bf24143eb14bf27237a99b391b2af61bc7306a63630cfe9d665db8532774df3ccd4a8a6c1601a19d165c8485e004dfa2222ee10fdd6c676566688740590ff664eda93ea5b049d79d5f0d71865285df67648d736f795bfe963298a4084230a32083265c4a5b0b286d797aa8361e103f5edd0a67637c08eaa671099d5d1e80b593c88ab4921caeb27d495e2c555254c41e765dce47aa5b9f4ba16bc158ea3a70a5840219a70d03571c4c362f0cf054e19a4365e028af346735fa739ea8aa5c269c2d6bbc2a5a44e522e6a04b68756a2c267849e92a8eadd75b3b063b66918e97ac967c2498707a181f3e24738a530335261631926e60786f640818b664ca360013c71d4b99d1a8c2841b3d0128c79b19208c53be51ee8bb11836a45e355a56d198750ba1ad9b4b9c8b172d4c47348e8a8c6e0da354b4a00631ed3fb0960f0bd0a4df732f48743898727ea5775a2766df9bf911cd93114aebab2c3be9943a7b89ac2344ac907c08a167859d6f635f43f510ff61d795997bf211b4399d7c42392d34224ad664d865877adc5ae436a3462d60bb2926738a880d91256aed4a9652928d143ab980ea93ea88e20b8d95601ce798ba6f957f890b7c15828bad2ba018ec192494f2a26c352e52e69f1c3df5ac5747051e7588f12f54b01b7ed37bee1e3f2c4e2c868bd206756207314d4239b0bca9018c31603cad8700f856cb9a47062d80553df6846a0fee14db1aa64853091a56622e3867c87e7aa3284a1c4c309a6c89d6199917e2727e714c4b1e383e169f56272c383cf19c9e0abc53c3,
  0x10000000000008e322d2d5ce1670a5aeb97034fdc91b5a32e4ea086282e333538585e94e66bd2842c5df888f321e45d72b17b6d9544714065696ba463704a5c58a1feaa1b66ef7dda24ab237236bd68b1746e38d09f0e72712f99150083de59fc1b7a3a7021ca7d772b072010825f3204928f4b0e2f50092e71aa7fc19e9c5e303543758432654fcb619d3133510eaccca718ae9a3151955c73f6948373a19e6c7f157d9c357c392f733869ad1dfb47d956e92b2a6a44a4eb36780cfb0ccd768a4e36170407f78e85996543693aa43d6f7d3e349f37a149b08674610c726811e495995af7a100358500e11a0457998e9195f371567f7a09286e79311b159f8d44637736ad02c1564c30ca528ea84338374a1ca01a5a5947a24812765c0558745369774b9499693f9baa0a59705b7244e96cb149bc6e454db96c094413ad6b4a9da7625086ab819fd81742973e3880099e70cc9aad682bacf8721850ea8d3843627e815d5e7aa0013357a46d1c24fa07d796e6a26d240934d69cca70f4a8672f459329892388e814d61bcb629593180b2990fc20cb8f8d68811abea57089c4097c93845694475d7122b23b871037f73bea03af98008cee4e7c6f236c42340e62e46f834796002015ad9f4f2c48049a69125cc74f4b007873cd810411f1681b7ecd5914941014175c486b2bb001731c7a3923cf0fd744ba4b0f9402179e2fdf0016476b3505a3b506ff66e441fc59e88c4fad79357778ff963791db1dd288fc0f9f5e169b67291b4e021c34308f0e795152157427c04e06480b8cbe68d47944088b135f6ef47e2e84fb503e301b6c0a9a2931091517702f31a39561612a3b3d4aea7ba6521747e068898df92876628f76977950b0ed7b60297080b42d18992003a9967c59df647d55d578438e056b45ae47207384259f92578f8ad7002f81cb2c6f9c95a5517c8240dca6399b5468ef8e275f472faf6d4e0d580646152a90c8b16994dd02a8667613eaa04f74ffa532af1a72eca897a1ee911d735c456e67dc886c12db866d355518b9698391f411996d8f50df9020525b9f9e46ad0477193334cc73be962f8174152996b092b986bc4d7012807dc76b32859388089e6406f596058309246d61f36d6842ab204732fe0c53877445c13fb980f9936a6050250b08c6851e70767ec36f4112fc28575cb3336190543d8747243d69154e97f0a92a0d435abe5122511a6b5a59ec73b11088aa0790412c945ee215b2812d7cae31f445054668a0f7a853882f39a38f8e17ad57e9376c6cd8234f9b661f2657285c24738c4d6770ab92fa9b1c72b16fa689034686600760665c6c6fe082a3778ba4b4a3d36b130a3b195640ff458597515142024b048f5f29a87ca0b35c636e4a10326a595fac8f815bd558079ca954fe00a6419fa7873bd7a8adabab1bae50487c762833a76fa3e82cd0194743448fa49f699e931f240d8e45c4,
  0x100000000000000008f0922f250d58c045a2830b16452ad5c0b7ca9820ee6222e2bf380c37da67cc4153240960c7571cd4316a911ac33552397dd12db8cae84460d5c0664001d4eed3dee6c7d02ff1aec1e4065b6a7b2907009786baaa08e1531a0001c83a55179428978a52e68de8ded29fd6c1f41958197a18035345b7e674f09c477262d0630ff5c32483e3c95ab7b33379a140e9d4c2356ac92fe71d5323f4404a49e27c9a0021d0890d41435431015fe8d05937f8c4734f8857221f499a9281e86ed53d73cb23acf6b602b5f67f07e953ea30547ab10a419712d7900afff75dc4f659000af3006b0a28164e3746e26c4860602671df08c6b449858ec18a14c756de13715a9f14e9588d30d0656513ac1a10badea8f585c621e093524aa497be07e7c60ea455d769a40a866e834f971228d8814773dce931548665458a39c22d585af77009f2a469d5584acbe343e56f56579145a93cdb24d51ee45706608a8dd2b765ce10b32970b349f055e8ff4a28745d8496c7c69666b26487cac7caa003e2aa284f9352a2737313d2c504c0c615299785e277e4dacd702ae1976a45f0b5d4a242ae5188468ff864443b23832284928350608663b5bf04438af0e0c1baed5259520e226d889e07ca22f815db78a94590b1615069e7a7d82f3b2640ab820fa3d73b21340394419a3951011347a3b9889c0125f4ce4a41823dc5c26a5da3637b09b12ad02b4aa97507fac8332ee94d0b0e155075eb18e268587639a9d9e5f1a49307cac854d806003ef554e3f647ed036af2b291ef14bff776aa34159e27520709fa7771e7098ca8b626c2869c126583f3f221c02f186f418bf27252e67afd994fe6dfd7f194f029d635aa1a18d4fd0083c461367712c464d9d686d13596af81bc1681f5fa02fd80a1f6cff6573a0a307c007e885256f689a0f4218b22dae6167e449c87a945bf16170492941d27f2a9640076c01e77d8a317d50ad268e618133577d793cc96d2f371682b59cd85c8f450317d8aaae4fa56a26a0e47678099a3c3029ff4e8468614cb171d6807c410e4e757de773141aed5e4406d1157569cb141e0d921df26906577054e991ad1ada385192b815173ab436b30277a75b1a8b471f40015b6c19ea9ffb03342e678225431ca9447219ad20b14f55cb428f8ec73cb49c732d5851d865d75b1260e6487e651e5edb46ac002507c7037f92915910904c12d1a46aab930f92229dac7563c872eda5077b6e125c61938f345554537777974d4aa02382e54f8328f167e46ce60ad83d2835b88a80ac49a11623ba4fe86fd6345166f7a0999e6990dc95a69c587a8d9d073dfc753388f65d311ab2976c34bea48e5a0c11ce01d85a1c660f245ba8e85dfa933e3e9940ad2a0f5f097bb72a51544446c10e811885b0e74de2afa9021094e09715b0136c462fc17b1243267c2a682d87cc37e68ef22fe94c4b9d979c2127934772,
  0x100000000000000000000abde05b15869162514f64ef10c305377a5e667d687b956f52b6e24681d100c886edc93d0145452a48ba25c01aad93221a4cc6b8a00686180407152bc20a746e3125a3108307a16033e3c22171cb25ed23f8103c79b112af9a0fe19af56f377d331a49dda194603d9196e181a86e22c684263950b314544e35be7a0d51d43a2e1883d8a203f367c6f2e7850d67a75853285a86fc22bfb0073172052715e587b0a2ce60432b0d87fa50a6832b70d7b92f20d0d11188ef514322e6a83155d4c4572314136049a3c1192a72a8e1f7af8859b6f2a4b8835f539f46dde94d94de93d244d96273616e28a1f9c3d7a594202012422447725598142c54ff7513e6ed063ca4d9b677d018f54b8a1bfa1e2093297f47900196624724a0ba7e0b1f441e8276a8136623da6198e536b0d8e2bad73a17782d08ddb63c880c97b4371468d7d8c3a284a131b556954cc441b83dfaa8c9f05a3835b1f81c2607c11ef2015304d459b86fb2ccd55264477282f5590b22ab247072a659fa91426a222ac24ee450332bdb246407798be8f2c8df0429a56a40c99509d15cc6eda831f61bf58b41ceb041a272429ec9c25431bae3a6f9e3978765f6cc10a8256c89f961075a218a7277f012c3e00049e499c8c316214fb61f374f2029639e0725701f866d8810c99a860be12793907688570b04bb40d0433024155a2d58ddb9c300b9e8b5c33837b7b119a48d7014f9660150e65e75b4158eaa7d9aee192207c5e17297b9a89f9106b17d47a4c866a9f2e0add936795c253eb1122a8ce9a5e7378619c76fa86d58ade3bad34a55d7042ca44194ff802964ec9a7db1149753f1d39961d8fc879bd1fbf02c4915a28d9452c483279ed93a0319f8f8899b26a7b41f76f55226319ba23c39d2072557a7514d279ed40687cf890ef98a8470e610908559f7eb015707e6145358c28ac00445cd333b50d587a6ead3a7bbb99ed6b48404939e64ef7b1270e397f6f8cf0720600f98cfb3b75167e802a565514410cc16b4e0d286c83376a12522b3a7b4676bb4f2264fd155d4b62453121b16dd051879e06acd323bc0e18752c76c624b3aa4706fe9bf0799c611567406395a0f177b797756bb77b63aa299efe854a98d94f222ceb5a017687a82262e468758cd18540466d8f7d331605c3169faf9f148685b30469085a4abf92b849c7ac901ca462cd0f803b80a2b66e0c7a9328506b0ba83e44f76287116957a873f78eee13c95eccb19f77b91ac350dd50514763916912af95e59a82a91410417eaa8e1640af3b9499ff1a17ae1d6effb161196554af4f352eac20471f551bcba5128ad62b4e7d522149934b972b606b15fc65758f5793f84986038e9acd28b51cbd37e5614961c6974a260d0a9d1dee4651013ea0475f12083b4e52aa913d40681f808a4fbc3681560d08052323749f83bc13392a083af842ad7fea14f07d90148b9f55,
  0x1000000000000000000000000169c98662b03211f57ca721f7261105d30886030a5b357c042a06e95478793c6ab2e65876af137d5622151f46071aec468169a83831954dc05e93e873d8767a088a390b9131a2f1f57f28a19105d2e8735b63bfe05998f5905716a8464db2b6d4292457d9de04a32a6a65c4f28e381895cc06f8b5d90401130ee385864c700d3623b7d9d2fad17c4a25490a116a1467778500547a0f0977aa9c3914344e04a526c7c50ab993e911c20530fa0162d21e55d470c1e0bad36097a110dc404692f7e536d81944911abea801e799f5c5a7b426a200d7869e0aa0d6e9910aa170fa0b14e6565bc1a0d4d8b237c25455c0a842b73d43dd716e565dc4e7752d7606575936dfa5e556e29067802d5784a4b0c8fc0660e977a9cd1226f2e3c4a058a4826384db205322e540d51624baa025c7995072748891b54fd6e4b54cf1b411b019743a8ab620aa2a88f9d4031821d37eb0b4a2194042244b27d9a1a9b752402d2006a8f043755393711ac082baa6c2cde6ab91af72b2302765b38a58e455f335728b773c089ec47e643c78e58b1597aaa003594dd911da8858c5056b7769e1f061fdc53985916783b7f9780ff2aa9a0b53b260cca909582ee9ee16d3b8d6d59c934d10afd02f47286272a8dec4d765348514b87cd142b137854a784c008fa45695c19984da929728b2f867f1d1ff81a6a037234d05afb0d037b25236e9c1e3c6aa5b3b11a48e93e5d7dc48c0620b38a4c19bf1a3157669212a28493e1642d0a6b887f8ac8599a274791771ffb478aa24355fa54dd0e4b0fdb296e3563a9149f87636c69fa8d80a37c535f9578b2007ba92c6e40ff538c5d4512ac8ad1adea1c7f0b7d82b7961f7ad34e283f3a2b757c4fa1d29f5007fc205b008153c8314597c8748c15a988855bf02a983a906f0f33bba7f2b0e23df37020610d14932cb00536448269838ad6b1a68cc4917cb1834bcc47e730305f172185606f48d675a2b27566474fad93694df2673b866225965eec67125e8e41d8772a0d890b79a14220ac279a776c44101acf6cc1aef361fe99db78ba84381e050e2634d74a0f105450d58bbf5cd0105d7bf259b81824957972a923338774a62727ed507871b33a8b697f50a8449b866b36dea43da35d3ed4598a955e729a64c810c7467074bc80d39a904e958b8c014a983782f403ba66dd03c08d5e34e4663833fd33f83f4702d887d845240f4f6d147ff03a8668d391189667466613079beaa154665d2da48a084c3178ec258e3bbb23f232bb13cf82f5914476ed91bd019a578a31e10173818f6ad60c831de0217f9586128239dc5feba7fd913d8ad4a8ef9cd60dff7800adf096cc46eb3dd39837004a68238a928f111b5bab0c8c1c68a80fb510ac6ad31179433148ed57de98450cc971085259a1770113a13fa379172d340a143538e929b38a952a06b1f102d8a7569ecf337ca64793cea36e,
  0x1000000000000000000000000000085e38076437098438cb285a361d157dc67232bd1b0ec44bd194c4b008a1e132c8aac579d1ec784b793946626a5cd8a371e37af9c39fb9cb200f46eb58d1088c517f9839f0bbd3cb58bb49c2b485843d622ca0d9a0a796bf7359e018f2e448034af3219ca84557d14682c6b47ad3d34b41ca88e818411b03f7bec73e830f68703abdd0d06124c2e22235856af80aaaf2a480e3b4c04995a0d33874a392860adcd547c4ddb530d65b08389a711ad7393d76f3b2ba2804d4894adc894c18dad944b962432b28f1774681d82320406fd25cc77ed2ee75edf8c448d5c34bd7b3302bc10a315421bb756dc18c599de40a3885daa987dfb33ad8b5715ad8821a8420c394f977b5570b96c7b44de5d145ae7638a01637a0698a109ac277b720a28aa7c9e222d6b8671e44b251a441d5f05ebaf2cb2114f1c8f9b53c938f9642283c862246c6d2e4d017268266ff98ae5542627b6a3885515414820f0002230351c90277aa2325f6c5c54a795a43e2a676e1773f377189a3e2405788d6a0f83124224adde06019306744e758a8c7d7c095dbaaebe983e29e609cf81548205225022b293c38b317be05f8f316c9a3c957e9620ad1233df61f15a3785bc63024c57571b3dd49186121d94e4aa17b2373a044f740c004ae1ac681bfe86c00f1c565198ae075a497e8a9963e48e7604d68f66586a17698edd4f03a0f139e65a0825a70f6e8460861281334afb083421a14e257013188b2671964431650f20582451f769721d8d3e404c606f940e836c294dfe391a3576331c9fa28b55517f4dd519ea781b3fc614a463194cc9712d83018017398731ada87d05161e6a51c86d9da00d5a1b42713e0b4714128d5a9d33cc91064a87281c7351317b17b9443014df359723406226190e715249cb1f7e611242e794b9844e6c5d1a97607224534af511f332b447e766b96baa15000f9f2e01657e7faa645758b653dd794022eb5af03cdd57376bfa9ecb8aaf6a2982514ba59392a96852fe701a5935789a2d7e4be1545875a9449b53b46366882072df6ac87cfb415c36de528aaa4fab0631464fb04b313b7d4be4a8fe3d5e053336e09bfb59db61ef559840a146f13705a2c1978752a59bc218236acf316cac284f0177b39a0824419c9b18b197421c1a286468ef9e2f68a29d3d7dc822f4a05509db24e73601360c28429030903b3e8c9c350af39119a7c0206b33a59d767c0e20ff628b49a27fe032f837904a0329e102f8348c5e378fbdb16409a4abbd4a5782f94b091086315c60ff1216518a9b162e946fe4293f95264fdca5d88d8c93a4017088f5920377552c9791666971888903110fc35df089658276348314a98af8ace30ee22aba8a5e485ea8b964ad568e47941661755545ab7d70166ca5c645f50c5280141ed3122312fb9d3b14ca4c1c854842d81daaafbf575f591350a80214463284845e0d7451307a]
private def annWordsPage1 : Array ℕ := #[
  0x1000000000000000000000000000000005b818bb280a546dd981c8c9702d09b9b2ee8a66069038add1be97e6032a758599e6d77a5790d02f7940f070c4a4b8c230bfc75e151e83ad91bea8b665a574f547a8e0cc18ffe2027a940131b4097274e2c1e410797512bc23f06412e8eba62b3016978982d3772b83c5588775ec00b6b41917cab348d9ad9089fa0fba62724f137d823413c437f2f1c938fe966aa4ecb5c2f988725ca0aa4b209026c6cff9f55b1e085b52fba00993efc53b45f46202466be7a77a4f4a43e232265f772bb90a776980397324f3119521441b19baa91cc9ce227709da2028d111d84aa8aac505e03b12162a2d8716b93f2948518b76992a2f69551a46325f6992894b152cd71e35c9689180ff696ae5a300827a9e72a949cb55a6556eb8004215c9ad66ef686fd7e3c94c476f6a6dea58071ec468fafc05947669324f278b1a525abb11fda75d1a36d38a18892660869890801499964c00f0851ee8d6527208a6e910d46b94ac3aa249563a72454ea5643618a6be707a9510c9b649eb438a81f105048299705ae017f86710716a6215c7d598c99fa16efa25a481874f9b21a0700ad0d6ebc957e4c76226434395037ab7a2293242e57e91f1d444223522c017f3408d3189074d38609139923e694e21bab48f75ab53d7aa44aab0309493c9369ab682827f53d54a83e18cf76b03c3e69d65cae1b9a8c6c2b256b7219eda06e9e1a9a09607daeb883b4797c7f3c4fce1ef20ae6aade7f3147ccae729e9f05b520447ac47a6b9eac54c2ac3a16f94d6d23959fcab0860c7c2c3eab426d5878bfa5ae66753700329c47c086d2775f7d1e67b1219c64443eaa76de93f02ebeaaeaa2f28626463874562fe9afa930c38ed4a1ea25a761a339477880154492d218d250fc722518980b2f8ef2072d08c60e0840c22f276f8f15b7173241d49772571b8f306a678d7297dd3f2b148808085b736d5e17fa1773718e22618e24181677ce358220b8581914ac057005485baa3c496a132f4958042fe436a212f00286205686617ba38600663e2b9b6915a68ca4c728d37e447b43a53d1a43746fa81fad6962dd1e709bdab1da3ae02474056330fe210faa2225cf08f310af548ba9198be799e276a19ec636ed44b9696b0317145307b53edb3e6d5af5b0613c6d7f961d3351db9747a6e1a35d3df14fdc566c977b181eac774311a7c11f1d717599066edf6eef571e37b8a81d553682f89e317df6a4ee9df476f4436b84cb5f5192f3810073bc2aee33416d440fbd811f438d2a0d1a428e582a152b346d7e2da8886d5fcba92d60be4b6a63899e0645ee8ac21f8f68c228b35c64324a7d8848bf0f1b297b043638ffaf4d3865703b48e41d8b9b859bb5a2c52c932ed06cc99e945039750f395547d421768e2f38b78d5a156e8d9b218d72754d630ae6a7130ca7935433cea233a89ba7de141710cd490259b00c0da6024c9c138e023b,
  0x10000000000000000000000000000000000000b124a06adb385ea0353723e4f5d5ecb10eb06c3a1224ddd6acb67ad964a4b7189185f9e9e34ae3f0af287107c35819e9c5900a1425b3ea3aa0baefc6ab04f48a0638f3a076173b2506500ad76bda39f4bb516d57e4370ac1f714aa65ead36540d445c4871fea63e4e649a436fa303457524688098171c6cb16f26fd37636b3b38ee1f8d5a6f83e6541a76a963dd4ce5a134a0293e70652c0cb91ce50d73b1915fbc8aca116a23bd8d205a94acc30d69a42446e839c92bad03d19cc765823e345fea24c2237b90d6a2e67cda035da770537e3e68ac06806f373318aa00642da852d22f63560b0ee5282c5e908db4742d434d70738990873b48a005c6797a2aa522d08dd37ef2b00362d5708a13a9647655ef0627773e28fe885f733a685537dd4fc22cb58ae4788d32de439392f3a45313fb5c9e9f007a20673d2b027090a97966747317a155285a10263ae040ff30808eb2291682239fa313290a4fb0188ea824dd58340606481550f9259f5840786305ad2b9054f59d9d514ea0564b0e4a7e92680d4738471e0294ff4d2e3ff726d12e72a32eaa505b162995209a4e7b2b0f130f50dc3f60645c410d27fd8c3018deafca1855479653ac54c579d6b065999005ab56b97ff196a12cdf66ebae8882bf33e37cc1461476111d95313c4e724f13afea67088cd646eda69733c19afe0c777102a33073ab02f53ac8a3093f3e4ab92d818c850318009d00c14930a7de8dca796f72150f50274329ee2d9fa5e587f0870384578c85ab9d615e8b8031f75542233b7b7cacf014c66c4d46be881537cfa66b20fc81ada5a8186589e3ae6212d4127131d50b25161862e715dc17721e667b8617b73a6964cb7bf76d4478282e4d8615330a3873a66269b797bd34139dc111c834c4273b97b0115b503f57e6657b884d575113b215331efd6180178e58ad1b152ffd0bc990d88b1976be7d159cc798dc92fc88d7a5c434431f7e15e7a88d148305c8ad148bba26977f63968b56586212ac464dd523c250190d927ec89cd57c6155c65f763a252282a85581b2913d54a9621c74de22026b3f8c6ba21aac938d13516a87dc27cb1ed72f3e45f2171328f69469017786dcb0639c7caa2f12d9364f1eb57c9126dc0b6872fd9b05847c161c81e196550c3070f32181687b0bbb896b1fac407ba7d12a639d42ab254ecb345906401e1944df36c3211805598a362e345151514b305d5c0d4c61aa7f232db13b2253a729b0584c2b68bb689fab93223233bd8ba757111c937f2f2d27a810ac807ae536388e8ab061019c82b84c0770b129c82f8a696c8511224a8e3c2031a7562441438629514c700ee322be27bc2d470462240a961f91f1817f36f034a8aba81ed71fce5a6f082f2d5b25ec641c9e2f57ed34da3be476ad73b307b280a69f0133cc454609a01234096b825eab64472066334d5a15153f4572bf489e5903,
  0x100000000000000000000000000000000000000004e6b6d508ddd09640d728082211a9780823aaa59a94b8e6b6aa17df40dd28a4633d633b75860690f3c04091c51854fd181663f7b82fa890776eda6942efb9c0002251aeb8a179db89c4e5894aeb145e290c0169a661a48b925789f5e59a3ab10a1dc923b3b44030070de7e333ebd84ac3a60411bb263444282bc3d0f6d278be062d90956834ca83028f4133c9e650f1e50ac0181296441df694191018a76835e221785965a7a297f5392a2913c9e6953188b23bb5a222680b10d45232f2942185fe40cda89ec21c00a0a1a216cb28d1666625de267be39264a6e530a3af78e3d64ce7dee50bb426c9453b00cb0d7a681ad4392542ae35eb708dd67574caf67f7ada76a3c90fe928c657352b68e5e96bf6df0179962529585502b24ea09cf9ff35fd324a7892224a27787060593b425a96d8152117f60613ea93c8073873e72a74a668520060391f78472aed712430ca96d7f1add612920ba71bd0ad1955a98ad90f61bb2b15f39f11bdb79cf7acd265e7e5b70dd36d55570711e51001f671def6e64080176fc31777a4126fa421b05275e097e1507d74344ac3339774953058a358e29e30f6b80df9626a06e40344755827e8b8a6bd21a8a96d1049d29b829cd2e249436976608a2aa3002ab6df963658c604f01a434259cb260585c26b46b3312e690b557d506b01c1b107a6290111981b398787a5f161d0bff2e18995b80555ed959859cafa64e19cb56189c1900da7baaae0d2de871690228ac9d0852190a1a97209da73f83a245f50ea293ce1e35117f18df2a6a8d0e5904354d605225629e1d4010182a2a6c543468c05db3774ea22250b47c4e8ea68f459fc08aaea46f05e5109a9ac85f208444568590e69043132f96e94318ac0e2d7f2e8e51d039b4a25b4a0e21dfac073e0c7ba2a2a075a8a3473e1c8ea16f132c65780f656e6e536e6768a715b8851903461de8467165aa905b91394157594f6b30537389ba77f13c750655522d0b6216370503a1be83bd0b6c3946ad86a18658650aa8a18f277390948f1aa79456767cd4b1a8808c58a26d5f1e920619a0e3026c96567de071dd59bf377636110112880f4af8851eab7e81d022843a086c4f4d95132f76350cdd0624486a31c481de6d7343d20702a45432309b4265aaa85d0a2c1baba485692258bb09d6aaada6095a4fb157658a045a12f17b66097276c5834174fe2ed01f3a319a2e2025a08f1207046bbc808e4fec66a969c8075f5d1a8f35597e7d4429ec90fd2106ae23953a8a5f98898af0810961ba08b86f968e85b14b52c77eb96275320b517543f0aa2f7144b099867c933c0aa42d9775b42f9b5716932616f420fd21c6aa16231c5b0250ef46465cd90b2ead065b69720c0e37ac22a297916a72894c8e01d84b000481338ea07a44982ac70ca6675035724bd5317b61a6a369686aa3c15c7c579a029009560d703c145aff]
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0,annWordsPage1]
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def nodeAt (i : ℕ) : ℕ := CriticalCyclicPacked.digitB 16 0x18ca30f154c94b579899782e17ce6fe9a4abac79512d08c21d0c3be1b2613c5340e7a02c837384fd1cdf14214de85a6b34260cca77a3aeb15f1072d7713f02b8730e665669b04e464e4393015cb6a61c69c49b6f534185a1130e84756f04399385295b8966810cc98e8d01cf639ea91d9a6b970e44bb0e73131b0d0ea7ce9bf89cad7248b14f5bf66799162521f693d363bb280c8fcf5ff7b01b36cda06c5ccb29e080dbb11694b38eeaa75a88cb14a29c2968c56caa6cd87dae41c546b42c1437eb204c5cca40ca6ec28e0f099963fa184e2299a0ec0f7b26219658860a6fce456d28cc1bd7011b77197c2f6050640a0ea491ae077063570b3576d9a2d708f2000e242a86dd5fe98bf171de6b7988e58aca5b427b1409e933a82c469f942cc7a01a0876a431704d0f0712f40e4dafeb10db04005f6c9483abe80c963dce3ab644f2038a7a139ac18fbb12ceab1d17a688129aaf14be32024c10128c4d1e4e9190834c7c2a8e4461716eaf1f493e3521973715a82a881b6204d88f7083093f2749ce37529305010e3c054365b0664c86aa6046e06abe8a4b91a890eca93c9e01b0a453b22b1164cea3fa7b365a8a37bc2660869a18d4b0c3574844a773c50e1d1a6e3efb0b24976d21a97f67860e14268dd1026d30ceacdb9bd87e514edea4ef2a293e74465f1c7d7bf1592430dea331587216859a75646525805b6b4c01054ca29d589915469258269e8dc600aa1f2e2a6f40cb57d8a0282ca03c99433eb1a554a369c83fc79ba598ee87c5864337111e1c4a12677d804c3eab3b768375572941115a2fb1a1b04b9fc326b3118a631731dd1f7b3edb1e786bbea2268a2a096b532454371daa091103a43dc059daa20a41d6262028e324423c6420536edf0cfeb1782ce383ae1e6c19c07b754acc7d016755987534af5636644a9a7736916b6c4dd15200ab58639084f34f8811a254987f3f9e370a2aa89195bd741ca25bad154c319ac98ae6a3965e5f41947a9c31b27c62b10f829e103b64a4377c4d082f3c675313ce107d102838f95c51a02f868055273f2f44f90e8e725990bb2aa9a39f42a031fa50e5343f99dc24a39df902fe756577cf3ae0871e225742ed46662e9248259bda822d6acb12e417f740d60e45024548f7a2df041d90d689e757583afd305f271c6e4a240f9e2001bf6d483a08816c43325fa72df2a8c973ea3ab2a09a6da1a07285ca9676a08a774b315d6ccb429a08fb96ca1490212c87f90d9d67be42baa8220ffe468e2cb032efb2531829a87f1ac09350434ea7fb113d4eab54300b953cdd73699eec9240351d40647fbf50e7066b0b936ab14f3758de2e8791b8874265d60485520538c60b92819b3d1e35d755e866c8aab1b21f90cf77d2a89d644643a4a0a891cb38da58bb86992fbe9eaa34416c0848d5318c66b7687b0ce212b74823ad5fa4334a8d7d3c5953416e3acb93622627a8f2146473b040708cef64575cd88432 i
private def packPowers (node : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packPowers node n (x*node%45691)) <<< 16)
def data : Basis 45691 4569 13 531 40 11 where
  bits := 16
  lane := 58
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x31a18e3d169eb04b32c47f55067d9a1e8020564072a74eecb1a144352fa842e877eab15d54920d6687435a2f746eab896ba307297b3a8d4931d65f5d41117da4714f8cb4974f8d09563c5e9e2d6957294cf517135d055df660566b83195c219d837577d64d305f7e607f008891c1448429c53b7679de048da87c4db9706580c540eb188c3eabada737f4af3a42971a8b4ed025620c1b804c80287e5203325161a021755fade976d0677d837b3ca6263734b7535f7ea511586b724a12724a67ed9d066a93489da4ad39bf6d651e1c37f791a288585e6548400b33252493c3371199bc5377446027ef72d11592534d7dba8643394c71725ce98432283c09ac569c280587c574a52d704d9a01be02ea4db55c5c5f4298ee214c261615491e005e33598826819ba54ea80f8321f37403252d3afb55d900543fc7a84e730aad369f43a58b09935f4035ac69c8ab5519a96af312044c8e573b4de054a38f2b369675b74f3e8e26828475764203b1a5583e512b9d606f2a17773a75275a25cf433e68785eb4425d03c12718996e8afb27943c996af6a6e7924f9b1547503a74a8344a0d2ca06aa82bf07583afbf3f75194e34bb6768a0286bd062b262a7582d81e13b9253a23ca757d8107969fd7c75441c384c508f59ed359240cb2abf9789a3d37df49d0d6104afe190842a6f6bcb1d08656299928cd1a2b4a0e51c361f2e59c51fb356a31e763c8e607c1e204c0000aa305555a560d5a3913f18324f20208dc606a21b1a24871eaf21b7ac7245f181cb269ea70a628487f894fea05fa03244a95d3c9258424d661853879484adfb77bba50d032615463b98187215ae2d110359359fae876b0a5899876347fc1b9002e225a319565ccdaa6ea29d5a5093dc2e6d8c1571740db03bb65578054c09a9743494bf43eb7b35479f3491a0c24c01324b0c176c435ea523da0bf238cc07c35b6b5ce28dc173731dd565ec299f88d9473a258049216fea5cc03cb262529940b04c64655b171d1b97ee0069231a7924368f7f469a75a24f91d477104317843a504e4cb2591116850674406b61583d2d86579d79668609d05872a325399625e55832151038d7123d31b7a33175b18a6e02a4ad4b829676617f93315030de668c811b3179785e2c76a4028a443bfe592449111fc6892f37c8855236ec6645af107bf178df154b814215b786c422214eb29ad71c7da3b40f4d1f326dce4136b11b15b65523465f38149d079c34245f08d0378fa0299d713e74794555fd022a086c5a1f244a257d66b92a2918e643427c8180379cd5ad7c3fad7f51a4ef789b25a85f005a12690997ada5a946994ede1244282857fa61887b1e010aac37b0017e51840c759f8983778f7b25a9f661009bd86f018272748b04737f7f7f9e3bca072aacdb690b48745d2d73d54a7e77cc745764f430ce1668ad8a2c8f9b5e7c9d59fb22745cd8026d78e9a09f7bcc456870e4065866a7293e8dd1111ca3e16ad6069f38b291418d50284714262ce86e546fb58ba0123f94f95ab5a2ed860e682c46ff8f9045a71add2b5563b151e97f6707682533b2462ee0880832a773f0a51c21a90d1529e4aa1d453eaa3e64ac2d22851e976d179445da3b369e4403ce94d4273e4c0b0b2406a19bf448c5081123e779ae79177b4e3efb26ea0c4415514612a1395bfd15011a541a6e436b118646210d4153cc034dabff49fe0e1d72d93da49653802f74c36a763d3890d173c5acd5a43b6f6d87f480f57edc45ba4d6944a7ac75285915116a78a07a4855a101a8755748092194ee503b1a263fbf803c3004aac1b0c374613dcd2b58461997aa10c600d80b0418d442573ef14e1111ba981b5bf20a874408869a5b7bad066152785dad5015c573a63e2e26607c371949a18c6a232f1276c01759afea37bc493784de095816d5323214bb79ea40a85a8aaaa656251809a50f66687f4568d414127b367940105304e549d1650f8b6c72c04648a3fa6232ab7356af5a91a1170aee03e095bf64ce7e31963f1c027faf0b1468f815e843db2b11740e2fa711479c289abf56c28d1d07ee53b28ccb2b69156346fd2c4e8e23a01c2fb5b0a405ba726d382289e905c6ae889cab345b9e0145cc4e5482372c2000f92a724e3362c9a93c930272a2094201e1859a3a98aa0a12b290ec1be856b23cf9345d4ec8afcb7b907dd791a84d28376c1d79b08ea341135a5dff078e8a4b326f0ded34e81076879536b400423edc6abe40e4221b89e20f554744b0d443ab9f9b46e020e97a4727a76f2584483d3068bf30bfaa6003403e4309b34d0d8f49739c65552bd64c862f290ada522ea0ab056ca9f11b569e93b0668d62293251b65f0e46f485166f5b870943654cb66d1a380860ec37ab79ed2310a04b3c054f95b0550b9d79df362e843e64576e35010e0dc51f09264e7b4c8e346f66918319b19305550a4f0345bb7f0a20691098262947d53752a6f72ff86ea64c3a1774580d9414947049ce82a745ab2ee64cd80bae492997fc9fc63f2750d217ef7c12984d4aaaa1b48002193a8309725440c697909a4432bd88e451b4ae478f7057da73bb2181a9b13fbc9dd49cbe66e704d88e9024c417e18f307c4072fc0dd983361b622833627437d40ef29b7510b794d013352a8863270f61835f62e2a098855b909f850d15a868412a526066092c9f682687607527af973714d33fa5573f61e9762637282dd68e4c3521a81a21105e85360d64d02ef84dc3493e7b4f709c02ac22e2132178d66e13627aaf1f9a7470ae039760724547517683744635716e48e062af803f126c3e0742226dd1239e446159904e932c30511db07e531d3fc959152a8e27f79ae3589855c26c3a04f20512a55a4c7c56501050227d0410213591fc8cef2d3f9083ab499009066a679266ce0d7c9c3706c74e917b6999998342577d8cbc0ce61d9458b14d1e5e9322ef80dd06a62f23460a792718f7128c2bd49bbf77a59019568e3b236bb89cf74c1050ce03e65a8f3dd5536a891f9a1fb1c1320289454cbc31ea110f36252a8b458f552214be5c5286699e64a4163bf63112060b1d519aaf069e0711030476b22a7793dd600e67d788120b806e7a22520bc9a3c741d93884041717a646c578c61def8ee9aa350af90e5a6c0bab1d6621ad3a00d11493640b56804e414fab12ce6ab05402060eb2342df54a7800819b508fbb3dee4ac67b7805a17b1145c96bec3c769ac1078944a1352a4f523fd87798225d16437a13882820741b12aef08e241f420b7714c7038aa53104fc90669fe47c2d4070a7023a7244f29289b1df6f0878e32954a2c5702f7e043ab6349502506d848cc3035784d844883dce5cf921dbae480e96339c8a591f5129fa0c96a4518461348c5b184ebc73b0170720eaabe8036985c382186ff43599373c9203836094837c5a9bf98e6f055694fd6ebe11f52e0b5f6c5f9475735f9b6be4146457bb051456210400838c0bf08805503f2e2f61422839274410db96a68e558ed414673a234ad599fbafeb695d24f99b7c07284999b1871b38618d0e4db0ca6ad2a511172f36c996100fb22e4312f41d4d86a697965f140bc45e1d449479e90f077ec89408585597c025ba5feb97a29b2f704d088f2a54112d732b1a292227138273dea43196948d6a514494bc6183357403c53b21087632f81ed4552e50d90e6030db84243b5aa01a7eee46a58af976cd85153dbaab472cc74ee63a566b2e5a6f5008ac487f4b2da49f94506f6c208e7036f770bf855c0fc560cf2c4666115d162d400fa9870ba6a7043a9a5633a813f983da86e7a4d13b95360a82689bb209e94fce957e5793a1b06bf9aa3228917b142831b1ad805094319fd55daa48a1063b5b421562155c508c7785a24caf6c314fb1b88aca6a7d33a9459a5f9c9d85a2a16e5902e488e583558a09a60e55aaa67fa0d6b02e275f6b794083271353c48db668f947891f9d41af71de626b909ca2a58262246730e27a95a29e8bf16f9e450b89e5a4388d0542333d1b856c5fe93460313043110cef7747777966314ae386dd197d410b065998480500a46f0eec242a37b00d1c20555ee631159aee63122c0e000e9f5d1c0d8a2993dbaf47b0535ad60fe008f2889eb14a2206a68f3e7f83bf2c494879a2d7711a09196cdc0d3517b1513f4f12643e76d90eb5a24355b9128798a59e7a068f9b090b3588664b47644d955c0684908f34e9421763574d52b08d71a03798476109be5787659507704d4542d13155768863d13fb62689113c91ae11f81073a52da36e6ee3456c84ed27db0ea4207ea666a97a0b5a0962a2292cbc446c640a24df727f390d14fe37ec8728b20c18166050a6b340554c649095ac341b1e389040327c2fa3b25e8667ae409245964b937c02482977199ccaa302696139020a8461a040d917a1011b7b815f5499d95edc583ca064336141ee1bd787688da618d573f81ab364af0f8a186428cc11042bab543fb1bb6d32b03e77833f0a456d0413039d25421e4e26af765411d7a3806fce82fc0498007b2405043968b557e6afd6860a5423257c35184e670248457249bd00e29658135e72082911324829af26821acb2a6a26211fc3a6c7a48241783d7c80749607687a0f7bac5c30fd22b84c7b24af348e0bdf0640a0ec12a78672459c106355091d6269f9686c2299904f594f41584faf26d78c33ae7aafc9184e13d8646c5188845f83c5a3942180781063fa87369eee342337fe88133d214a3c38f0099924100eb33f019e3597c69d0538f26cdb8e0f3bef3aa15142317aa9ff0838082588146ec225fe4f8e076956d48e08457e85d8656b40caab99094c8d3580246a49942aa964a8e15cca158b5cdc16769a6c489c730c5dfd56c7204c0533124d81db76c27a9b676e64f844d737eb558723cf0178628073ef737b45e7a8f22c1477597864a3c17d095f7d2ede24c67b2346b4a97c6e9c73611cea285ca9f4b03931d941c586d20f036abf7285b058a0800d257a087dae4a28873e148577293a7376936e4b16026cd8aba7a8a9a94257d24ba990f6a73c513c6caa1e7d32ff154509f73cb0b18b2f41831068c5a80a83678af4312387d07f1f03bc93e99c2919e53284a3bb05be867659a531e6af8114a2828e4e4f3c8d2edb425e356202dab00c88cb5a58097371738e8a5ff43eda077c8960a75a8e425c48ad90a3da746551d64cdba0918eea295b993624f869db2b6632fb013c9aef94b307d016ac9d2d4ed157039a5896ea7df8b116828757de87c4430451ae36fc03ee82a180db55df779f18ce7d8765ea78d81eda19fe29e0961423bb4fc66d6c148d9f3b7d7979085ccb472c389e2d14983c7b603fe6647a3e6aa06c5b7384f41e4c75e80c559716a7e00a4636cdaa19313588bb0a3435e26c89b18ab01ba74e5227aa3a50a30b9f2aa6a02db17a5ff721424d3d1abfa0ca741375510e8c5ac38fcfa21b3fda285f8c5c437f75b33b356ca3280c7e36296e19473e4a002401d67b20644c63bb2ac279f137190f53967d46d5166fa3fb93d387356d4d586121608a430a5d7d62327321f6566b6aee7ed54f4998a058d0094a29f316253d0d988a43dc5cb24fd046450f171c7167995d3f74c0880ea9f24cf77a5514898b325bf61e90658b2e9752bb1320473592514bdcb14f67b0a3d4af9578cf77a2adb110cda9c4724804ab33073d574cfd3f25a00b606b4ed69cad979d5585730849f43544784f0df3ac339bf85cce29947e5f70ee91ac613158ef77f1a7ce095babb877f35895735a267973930ba20d0e337342d95967071366462e3657b38f7d131b018b950c8d4109c41c573e9c8f2440250e7363679d76841e768a1498a9b553c50cdc44bb5e271d6d74733eb868e8783f704a2627970e7fce79bb3458091e000b0a7a88c7464f9a6b16fb974a475f58f7a00338590bd09a38a91d245ba742160c45b1a63125df93623c09639e1f5d6615711f4ec36a217e4b0cc19c9801cf84afaf8377e43a127b8b382d94638e8d425c849b4b5682d08d2ba74b6fbf64790cc9122f44d587249e03a90e05d8af7327c0668176a15b2d320f44868d07a575a71a002d5b8999e87d5f500b8eb01291717e990436408529a1e7a05b8c29232602c49b1829b880353993437d127183b13f672c6c18ae8fba0c4d6f0464da07d1484d78ef656f54d31aa163c4847598b9502cae1e47f091f050d47b313396130e464a54c119b62634524f0d9e3acb17e885a131095ed3b104819c1a4e559e6a643c4d5341419f21ba8eda8bb2132a200e8cdb7b8d9b6f4be7094e3dfc37a897858fca5c71429569c4974caaa1107b1ac433f9715833ec039ca61c428c10117884918e242b69519b5936f35cb663d967c8698f13b1802e43228eb4269a930141012d809dbe87ca07d42ab50c35a9494e4300727ccd97ec4fa26b964be83aef19be4e4695551013294b4912516764f14e66832269b0331f0312639446846b8b416e64a385ea66567e5a2b449467a29663df2c9842969b65730e0ec40e4b4d8800d377d51b8f83bc49e102b85efd77aa234853d3ac3960c835d5b148713f3c901143881f793caec595dda1d46dcf72d78cdd2c5452f3792304eea38483d7a47f5f10aa363c9a9c9782a9a8ed98e57a14074eaeb131b0acc00e6d9e9711f4aee583aa48f677a32cd79f0a0de77018376fb25c43d434a00cca43d020979dc29bd32957852d03750f6334261a661b5980fb43ac1ec122a2378778175a6b3bff8ac524d3366486ff6a8c522c3d694de87cb51fb6390b6437806859ec03f16509142199b9710fb11a969079612fc13a446a431cdf1de2212d69ea49e92acaa2037a1f11c884fd77ff94b025688366595355617132814f8373149495ac324264df4d7b4592378a5a7fa02c7fd984350aa44f6d9a7621756d968dae40e704831d28532f40b496a55cb40097b0443c5318111aa6a96e81ba5754453c46fcad28b261897e31e57de038e06bf0507f09c962013be14dbf353559cc16240b6c0a4d2d3e5ee21d0c796b089a34ce99f406ff02193922aacc08c24aad841c13485d147c79582559cfab07512d4e2726ae44b336158ce271fe503837beac793c623694127597ba60ea86e40feea84fa4ab88f80366a35b3c572c1a3c29516b78fa6fe92b1f60f04bb49b707d88978b549a357817ce5ca462ee2a3837693b116acd5f6719ea782ea10076d47b86a4fe971e1d774d4c39429899625f54813e1c25753ea7999e167154c24b5701f668ed0b6e6d8f973d8c1e18ac2c7854c941c8693a54c4ae996bf59629070e209c30f199189a6d7a3d4ece749b54975310848818ca697e44671e60279a016943fd7c20852f66b779626162160680e11aaf50a6a0827067318caaea45c83a4b60b4842309b911dd685048d55835a9f37e9856172b2789028eba9de56c08163a2060696007612ec24b02430997583441750477b119b9089c98105178343bb0349eaa448015bc19f31f660d4d8fe767d656712fbe57dc24828b8024723b5c50e1367273e1869929da1ec94ab47a8d7a8c48eb6d29568b58bb25f7591d52a06afd9d58471886ec380038daa720777834906f21703f1bad0e47397f91cb1d5d244f6b2763fe9b3f0df68e9b2f3ea0a82304643089f7a523181a745915bb9acd43a4a92a9217351289972941703956dd354064469eeb51bba4b8443943b1646b1fe7a89d6d27a5c4a137ab365d7d9f931ece905e77d239273dfb06070948792c5ea10fd19cea90cf108342d676ff73cd226c34c671e27674b21f4aa279a23cfc16c59489412a750063a8aab1609fa0d038e34e5896404da35b7121b266c848ac10b5318e5bb1afc767875c54373055e81ed73796969a523a2a4b69f55463011635d7620f28c369cc0ce33b2c12f0094465233d1e67d4a5aa783a2aa028e225f88abe2e62819b9b2879dc53c63e7d207d74c51b3da7370b926f655fe23def7c67573a1c3f78e1788d38c642f3826487a99ae1a7d19e3e3efe09525205592b3f82870a7506287883b835d893b00485806a0ab36df092450fc14cc60ac30b9965d614ab29c66d1755a01b2ba64c807d3d3f8742288e98ac94eb6dd386e0ae6086cc4a3391b89d4c0afd22638d8e531a5d611354992f2e8702973f8f424b02d69c036748b25b123358dea8a74600a04e1e6d955641b4050d5fb04f3797b51b40899f515300c4595223c095706ab185a3944b16572bc57d3c7fd6a1cd775e0b93a1063ba4548d7a3789fe9b947f5e6030066b99334290241a9a07398b1b6b81e6813c50e7adbd4ce85bd21cba9ce67cc6a17b9ad97fbf5b383c891ad220db8d650b9a9777a2e840646ae788649a80acc968200ae42b079b35351d9411b208040d3ecd4c3b491533cfaab292407c924f814c2816891a7d61ee0955346d9eec835c807a5ad74181972f9f3caf1a54ca736944fc6b62ac699eb963030d8b083fb1113cdd5a9916ae4df40655843f95f849f717ac0b9551cda5a381c975d73d0b35488c582f765430933875630f7798530f7a7abb553b0c1a4eaba46667b405621e9d20cc6ee213cba92b113d10d4a0352711a2fd23b73bbd4be96c90a7fb64e4932542d7a8a04f8f390a3296a4a6434e062132454747933c896c30fa405006ba93503b1e260e9fb28d755bbe6b08a7d21d641ac01ff04fd58bef0c5c8d875ca9a898277da87f302103ab12243a5bb0d857b40ea3a158182992dc0d8a891922d4263f5cc99665811ab2539c9c15d8a63257806f2452a7616e522132ef779c366637c622107f68390900f516692cb00851b1fc7a6d8cbfa1c963559c8b468e44643bf89454700a4a8d964f6c2653400ffe45f8783c8de292e15334865e93ea1b4fa8224922a18b38825350602219897d266ae242ba9d3b3bb373107206784a7ac4aeee2ae267be90b61927507d5902aa7d0ea5521f82280d9d092a3c266f0333392c0f31af7b1f32ab87f914247c210455427990005f3248ca4dbb212c38496e27142ca433475b44ee7e80905c149081a310bf0a67563b2cfd51a7408b4f2596ca902b577978b39dde75976171348978b008fb2fd61d973b1992dfa26d1c5f66ae1faf429aaf6e9491693c058b661d993191c96c966ccb3deb685e35b7744281a15ff852e328ff315d9e9aa6d7422b150942665d7445e00006774b8b8287b4a55b7e1d321226ee204d36d4a08a98797492ad5f34486b752c7a0590abc79676506461a605a9a32388cf6e612af6197085ca788924bd217027ec9069824c0f73844aa07220435dfba60068c88a7216ad1c532a936da1982817334ad205186a2a25832b890330a09a36224823b24911481b4e76816d608aed3ab2208c9348130c95839d3d9ef52a949f4273ea2dd148a237dc37042c00132c8350445fa8c9970fb16f557d4af606ee32cf89cf8f442df268106d3b5776964b581d31bd68014eb85fa7a7ff78ed022d9d4f9fe068241eed4c8a43322c5daca697eb1e018fd4354a3d1f9975816c8ed828705ba6a54d913b16054f403eed3a08a2b23da364b2a46d5e256ca60a74117c6d4812b7241b192d154d32097fb601851dc101bf348b297772fa5d121937a0a12c93af679e2001f819b4756d9acb92dd3f2b64db3972240f8f8d633f879799f66a416c18665ea66c6e4a96dc91169509aad9767e8af8452ca953271cad77ac7e820c33d9838b8ccaac4339a1305f2e7e5b5f20c72938168638151c2d77f63afd06a06a536d03a3ee261746eaac3d74d157585945687f5525a9a1a21317c897d489e754ff44896f6f38bb3879ac18415a007690d606f4aa1a62d6647d20d233b29f4d7e64041d8ef11fcc4dff10cf5a8b29cc31e72ea7a2df992c4c1f6f51ae3048db1d0582fa53d148f7a9440899032d0bb7a2dc0449065e2b770245630a03fc6f839ce82d8d58ff159a7b5f0e4588b827cca29c28af059f17cf8e453eb040d635396dd537a765e4018d45d344c5370017f7a42428d84d1f9034b12c977b047661e712e47fa4009a92ac82145beb14168f3f9ac36acbaea062664af2a560114c2f579804155d822d5347066fad3c64137e9291475220014e9bda1fc839f6a1c70013328c195248c488eb482563107b47488a7221206d24a147aca24d2e920d1115db889a9d4100834c17473f6b2a46662e8551d0880b150f0736367b1b19a56142ed0b19aea2132d027620210cec94df31b822575173a10c00742d944f707cde6736b170871e26b81d8c309f0a185c1e346f4fb33ae0adb65677a70930e3ac367e60a28f6d6e77cf56bfaab574a80fd8935b4598aed53386756572b94fd73cb6765b084858495ba573ac02feb1e251700c296d2e9c355600970d4e2d9df91dba0b4e7fc23da0824a5eac1a4b733624a3aaee59d15bce08b17b63224eaa3b824499dc41449dfd31c32cd127bf34e09adf448f343f11c20db29ef80cfc3288054927412e7350e54a7b95642e96211a375e30979481191831fa613309b62f75228f04fb5ec511a7658f42a0743e6d983e75aae631bf18c8063c8ce3a39f2bfa4e5caa496f26036e18f27f5d2e8f2aa9829544c0a3d11ab2330e33c801c62afc90bb5ed14dc2179d9f8d59fe04dca29946477259867094d558df27cd21c204711c3d159f0e8e0b8a47531cdc3b7a8de72610507944f988fa66a85adf699327baa1b19d9a85f43f2f78e45af57e8786cd7bd46d7a016f08cd55275a685997450493743cf4a12e51833eb58680327e2c702cb7b13d66c566447d6fa02f6241177b4e7e48dd80473a7e810d44975c5154c810278d783e26b0c9393116d4009138f9634c42d827c62b514fa8306624ef10280c9e19e814ec370149987fe63f764aef107d7e069df89e942f8c69243fd04f8691d213ce8b9356fe54ae99a50ce2098b372ea52167530a5a9afa9f2d90975cfb851d65cc3bd22f3c3d666b8036f48e573f9b7e66675f46754d08499f7657a6ba36c6012d7c6c9ce41984377c6d9d841fa82ba2d50dd851953fa0119564a40510421894f8291414b06f706a5c143b103b3f2a333a5db00d7191bd307b08429379829e9e73101e33c51f5e97b64ce1656167f1b10f8c16a3159bed52545348381088fe7ab17c6211901efa07cb837d9fe8903661f34eff31b25d87786c19580d9461f21d5e55f046e97a9c990f40ba5b7535bb884ba32407f54a2341941740061345632b3a0913a80c342e42785e5f8370322c4feba0e36b6f67aa2c892413a39684c22f94913682d651fb805244f857598ae644416bc3a771225c971d9e51718a22a49ac92f9b87a7379f3dd27102435e564505d64c31703c39457b01a820985b378c0b4657b0ad157fd5702c9b9ca770a33608e087b373baa25b1b74291ea00469fa9a0db0d6a6ed571f741c1c892d5473d67c1f538e8af562c4639295bd018c1432690320621a2771605bfe46a2a891310c413b444a12fb13be3b6f836d4fc40a2a5d0971ff81d91380109c3a32695891ca9e37488d5489662e687b411c881e479b20887f3fa4043b0ba5fd866044b1854e22e344c2549884b1604a2f68674e772b9db52e179b8711a21fe5455b03287888a59745ae114e92994f8842997dcd0654529e07bb335919dc8b4c84f39f269a26a8329946751c3d6c30500ffb6390327b4a0899716d636d55807364668cb8ab58ae8cb0b455de45fe3d0c66e9681a461452001381423d15f47ff68f9a1e8015675b064dd13620975c484a96871fae10f921317df36b6c8542994392b4aa269ef1168b7dbf19723691300d51f91d108d742a1d8f4691341f949a7753164958a44c3eb737479c7d59ac2857644a0079733e4cb53b795c464a4e39db4729563699ce546281f05a154b712af33708400934af2b4d3b9f0ee37cf218e8a6843405ad73987560898bdc8c4b743513e51fad91d3456f67556d9c527e19ee8c3710081ed172c60b187d01376b9e5322518ca3158a2b3b3ab483ce4acc40489123504a38a9378e6e880f3427d67b752339355001ef727c56a581b8a68d8db819c0b1884cd93d4f24ebae9a9d9671eb1dac1e6c63b565f2a0ea61e01c73186014c3a1fc83ae5cff9926874f964a267c55fb516350e82ce328aa72701a8a1d2f49a0a7f8827c4d64b178af3069be20011f1f3b4227e468573f460cfe95ca6f48547d2a1303f296aaa25eb0576edf3163636a7fde176407e90e088f866cce2053ae1f79916db267727901665a92634cc73c6499d67c74127b5c8a39f15c1d02ce73f12442afe623b327b42a661218b0bb4c4fad4228e35799668045007f6b1b7146b65a432620a09d188a8de443a80ab8011f8f8a80d741d6561c70d186474d5592f504e67b7240d1a20a7090790c70d468af93162454b0d1614359da0306277994760e9e5bae1ae421c6187a3dc0701705ce241f2d3636d08c8176f61a1a03a41bb3859212866704103da26c9d398aec091144ca7caa153c62bf1de8987842f11f221daa6da5ac3138b6a54aaed382bf0b66457d543789a92a2cadc989030de079a782a6140a5324363a0dde166518a799495784832d742a096b49614b845d7f505a88cd0b1f73729eaf8a2a13018b09147658a642a488478f1b98eda2264a54b12620302b6f8cae2004018781036bbe61c725172607a94126316fe77a58a96c1e789fd018004b5c47a066327c84629f301b3edb391d65220b7d8c128f0c7a6aaa575c081f7ba31b60bd2b5b28812af054a0acc3a35031dd55cea855697b61ff8b1a963b07f95e2c631771b8afce5df8111d230746981d3d3682118a5a2a2ec4ae44ad0812192fe12811116526b38a5d335a4b7d670e9b919cf61a6f750c9fc35cbf0b11869082a20001
  colors := CriticalCyclicPacked.digitB 16 0xa320a290a200a170a0e0a0509fc09f309ea09e109d809cf09c609bd09b409ab09a2099909900987097e0975096c0963095a09510948093f0936092d0924091b09120909090008f708ee08e508dc08d308ca08c108b808af08a6089d0894088b0882087908700867085e0856084d0844083b0832082908200817080e080507fc07f307ea07e107d807cf07c607bd07b407ab07a2079907900787077f0776076d0764075b0752074907400737072e0725071c0713070a070106f806ef06e606dd06d406cb06c206b906b006a7069e0695068c0683067a06710668065f0656064d0644063b0632062906200617060e060505fc05f305ea05e105d805cf05c605bd05b405ab05a3059a05910588057f0576056d0564055b0553054a05410538052f0527051e0515050c050304fa04f104e804e004d704ce04c504bc04b304aa04a2049904900487047e0475046c0463045a04510448043f0436042d0424041b04120409040003f703ee03e503dc03d303cb03c203b903b003a7039e0395038c0383037a03710368035f0356034d0344033b0332032903200317030e030502fc02f302ea02e102d802cf02c602bd02b402ab02a2029902900287027e0275026c0263025a02510248023f0236022d0224021b02120209020001f701ee01e601dd01d401cb01c201b901b001a7019e0195018c0183017a0171016801600157014e0145013c0133012a01210118010f010700fe00f500ec00e300da00d100c800bf00b600ad00a5009c0093008b0082007900700067005e0055004c0043003a00310028001f0016000d000411d411cb11c211b911b011a7119e1195118c1183117a11711168115f1156114d1144113b1132112911201117110f110610fd10f410eb10e210d910d010c710be10b510ac10a3109a10911088107f1076106d1064105b1052104910401037102e1025101c1013100a10010ff80fef0fe60fdd0fd40fcb0fc20fb90fb00fa70f9e0f950f8c0f830f7a0f710f680f5f0f560f4d0f440f3b0f320f290f200f170f0e0f060efd0ef40eec0ee30eda0ed10ec90ec00eb70eae0ea50e9c0e930e8a0e810e780e6f0e660e5d0e540e4b0e420e3a0e310e280e1f0e160e0d0e040dfb0df20de90de00dd70dce0dc50dbc0db30daa0da10d980d900d870d7e0d750d6c0d630d5a0d510d480d3f0d360d2d0d240d1b0d120d090d000cf70cee0ce50cdc0cd30cca0cc10cb80caf0ca60c9d0c940c8b0c820c790c700c670c5e0c550c4c0c430c3b0c320c290c200c170c0e0c050bfc0bf30bea0be10bd80bcf0bc60bbd0bb40bab0ba20b990b900b870b7e0b750b6c0b630b5a0b510b480b3f0b360b2d0b240b1b0b120b090b000af70aee0ae50adc0ad30aca0ac10ab80ab00aa70a9e0a950a8c0a830a7a0a710a680a5f0a560a4d0a440a3b0ffc0f250d490cf90ccd0c860c480b71098c090608ad084b083106dc04d304b904960407035d0208007d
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
private theorem prepFrom528 : RowRange prepAt 528 3 := by
  unfold RowRange prepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem prep (i : Fin 531) : data.ordinaryWide i.val=encode data.radix 520 (data.scalarRow 0 i.val) := by
  simpa only [prepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom0 prepFrom12) (rowRange_append prepFrom24 prepFrom36)) (rowRange_append (rowRange_append prepFrom48 prepFrom60) (rowRange_append prepFrom72 prepFrom84))) (rowRange_append (rowRange_append (rowRange_append prepFrom96 prepFrom108) (rowRange_append prepFrom120 prepFrom132)) (rowRange_append (rowRange_append prepFrom144 prepFrom156) (rowRange_append prepFrom168 prepFrom180)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom192 prepFrom204) (rowRange_append prepFrom216 prepFrom228)) (rowRange_append (rowRange_append prepFrom240 prepFrom252) (rowRange_append prepFrom264 prepFrom276))) (rowRange_append (rowRange_append (rowRange_append prepFrom288 prepFrom300) (rowRange_append prepFrom312 prepFrom324)) (rowRange_append (rowRange_append prepFrom336 prepFrom348) (rowRange_append prepFrom360 prepFrom372))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append prepFrom384 prepFrom396) (rowRange_append prepFrom408 prepFrom420)) (rowRange_append (rowRange_append prepFrom432 prepFrom444) (rowRange_append prepFrom456 prepFrom468))) (rowRange_append (rowRange_append (rowRange_append prepFrom480 prepFrom492) (rowRange_append prepFrom504 prepFrom516)) prepFrom528))) i)
private def annAt (index : ℕ) : Prop := rowOK data.radix 45691 531 520 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true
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
private theorem annFrom10 : RowRange annAt 10 1 := by
  unfold RowRange annAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem ann (i : Fin 11) : rowOK data.radix 45691 531 520 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [annAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append annFrom0 annFrom2) (rowRange_append annFrom4 annFrom6)) (rowRange_append annFrom8 annFrom10)) i)
private theorem light : data.Light := ⟨by decide +kernel,prep,ann⟩
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 45691)=(data.digit data.powers index : ZMod 45691)*33442 ∧ (data.digit data.powers (index+1) : ZMod 45691)≠1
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
private theorem successiveFrom4416 : RowRange successiveAt 4416 152 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem successive (i : Fin 4568) : (data.digit data.powers (i.val+1) : ZMod 45691)=(data.digit data.powers i.val : ZMod 45691)*33442 ∧ (data.digit data.powers (i.val+1) : ZMod 45691)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom192) (rowRange_append successiveFrom384 successiveFrom576)) (rowRange_append (rowRange_append successiveFrom768 successiveFrom960) (rowRange_append successiveFrom1152 successiveFrom1344))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1728) (rowRange_append successiveFrom1920 successiveFrom2112)) (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2496) (rowRange_append successiveFrom2688 successiveFrom2880)))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3264) (rowRange_append successiveFrom3456 successiveFrom3648)) (rowRange_append (rowRange_append successiveFrom3840 successiveFrom4032) (rowRange_append successiveFrom4224 successiveFrom4416)))) i)
private theorem rootChecks :
    (∀ i : Fin 4569,(data.digit data.powers i.val : ZMod 45691)=(33442 : ZMod 45691)^i.val) ∧
      IsPrimitiveRoot (33442 : ZMod 45691) 4569 :=
  CriticalSixthNumeric.Power.of_steps (33442 : ZMod 45691) (by decide : 0<4569)
    (fun i => (data.digit data.powers i : ZMod 45691)) (by decide +kernel) (by decide +kernel) successive
private def topCoeffPage0 : Array ℕ := #[
  0x47aa18893de567ed4d95833c476e0f6788e16e6f114d8cc7032e1f6d5d2dab426ae08822838606b1133b9a5091c90606381d805402723cbb440b185d033071a963c6a949b1fda810ad8a55f944222b6431ed277f2ad91225247556e864859d938ed16b69735e385e24b757911ef2a397039c88c1003906c543995ab687fc4bee91c973a20fd1078db1b473ed954803c4af242ec443805e0b70b988d7790f47378d0141256eba872774381e5c44013b3fac9e01c61b2c63e2a59f6b574702b0233808509110b50e238a8905fc85b695266fcfa291081a155909f01c252b7f4348574d86ea4db84a30320f70063f0f271a84644cdf35271cf038a33fd6082e1ebba5d00ceba12059de1283157fa4748ccb8a3c803b5c0a15a342a42c87863e55e34ed717d69bdb96d826288b45948d1ada672b27cb437b77422233a564a81f609b352a7ebb52db94cd17d33bf3a97c0969399e846e533ea4cb728580851e3e6abe73e035071bf74f85839222f42e3b32176edf50d9094748335445480a7daa05e24cd96d4a0f9c7b9aa13c002f7116401b5ae5acaa456a0b0e60f815e354386c2ca85760661b4a811f86fc05db74f53a0a4acda4d00716a1f0164b0e45251b660b08150bb07f1c99602142ae88b0c7039747169e6533cd3dc2a35a2bed521831d628f828e84a0cada35d4e7a2d97d994599ca14f6c72be1f84af981a1c63813b37a97c8e2f843863d497470e60714c04c046c926d4872f472d01ec619d1098ab66675180f63b7f4b2e613a532509960661b0967cf7ab0a1575149430560a603db51d1b15368df704550bfa50f417c520f8117d39e85c91a6550c734363afc26a530fec38622cdd7ebcb02d678d2fc4ac1b170e21f7ab110d7d40b285fa59842198b1df72692458113025184dc109b88ae66e6c1557576f2df00b4c3d8b20c455119abb20ac5cc8138109d4254dae33397353729cf24effa12b61d5a41fa785a77da7ea0af97d3261c3253554a244ef3253454b255c54a0231407f2210740f264452cefafaa3c6f77c6401156ff6aaf7ce76182596a09eb2dd163eaa0fe9c694960329b7c41ad4704472cee26d1a95b2e7660661a68475f456a0d781ece5f171369146b288fa8eeac1b99de0fa19f1eb25e26be9e59045a0c789709a95d1d26b00b3a0d6ae68642201e6798a3fd75ed95c8934facee3d52857b789f028a9ac5231c5e870adf62ac502a10e7189e1d197da924040c409d8d1a00b13b0e0e1dc65cc45799673063e29907aee03ce00bce01b11d4054a016bd48039dc1761b9f835163b24191bc5fd86533055d7cd6a0cdae4a24742a7542cd8c99418a15a7273c1e3d5e40820223527267710e9926a94e24d0503928c36f9c51b92dc5b0ce166c1285096b5e87a65980579891187c75513a9b1d6f6ce883870ece7b908ddc322a2b9985b573435de01547aefd17241f29402a,
  0x9ef543a779d1a8e724c447e61188654d808d437e9ec029597b1a4d757b67388c72ca38cc3cbbadfe2da57b751b007760833c1c1b14a3627fa4603c4dab314db9024c59e383d936689c657f70a8dd5ed28f016c77078e567f844747ab39364abf8a91037f01382883037a951168c464eb34132f729a3a28d6489f27625f558f3c42e63118617e3d7a02c2596692fa8127331f3364054e0dc094fb020a43dc8d4090d60f6d92351d42284f9adc25632b671b0b78dd1f8a316c1b6a3e7b4ab64c5c3c4433a158d954d81f297c5377f451989c0f1b6f5baaa16275d26b4f6b967d5b73d0886924a3a1ac3e0b3d9d16879b5b06f208a93eb59b8561db596d97f017c443ae95fb40f747468b8e1bb2a7479a8e49d5a939a33e6be51ad1463f3622386b8b30123eabb64792251c72b445203f9a647e2279625774ac3d734a686bd278049321816ca1037f5d2b6e6aaa546e25ac4d225d33232c486d3fe8a485521494b087574f31a3804f227574859779ed167e7cd011d23d3b84ef5e3e1e8d55730f427b7327ec7e119cf88e8a89f952e69450aeb1073f654c81dc30e2a339115c50ff501f1e4c418c9282505e133907c24b5e31ea60b78b3ca47e926274aa4d894d035e84b2655d829c2224e2a35f206b790743a1a17035f18339a5b037947781a21f97d6693f2677b1fc58087f8217ef8b3f49b72a4b5bae7ba20e09087f74049b4b563519aa390821af8b3f04daa9a58f771ea72859587902d81521010362d09f275e0455a5a0ed2ed55dc238cb067a787997af3c759efcae4391fb68cc29886c740fa166c34cb53aca7988333580e15a4e093c68ca225f1bb2564e3d3b8ad5a89330a5215194536b8f1f3579fd2d4c38617287232d63060f4522bd1e5f694c1e22408444c29c1723ba086b29ab9d21b1f88b79aca3859972c01d0d07d12f4a80e556613e0a01f608343c18a585a2473020521d9c6a484b8c2a229b618eb2367282a27e2c9d5fff8dd5184075c131e279caae0418bd12e89b0068f41ca913018c402134a53b6515ad627cac877f689a2cf6a69c1c5da0a16367abd15d882c1a17a4a501178f7b8027415deba7bb03e726a527cd27f416617d3c883058640b7174ca8374af47985c6258a6cf3a9447a94f808b5c7f4006747f9ab06c83807bc873be4fc36d052ca97f8b3d2353f380ca542b6dc75da056f73ba124020bfa14835c5e8bb19e3f4913a0454f2a0e2340dc863226f01e9c1baaa389345377f7382b1fa588d30c9640a36b03a19797477c38272189ce04b9211b102e60816f862f5379f84d6ea8c46b198fd215723fb683857cad6e2403588d104a54ab4492982a4654af818c4941414926a70df79a80ae9e108b5466822895574286033a26a129643fdc78ca1186266e54ab4cf124986bf3028c3fe73e96673674fe13739abc66af39d287f2044393e2871497831be466b400f6,
  0x6936216495615b2816f5b0517b40372161200faa88800a6ba9ee81f29886200a3b96a1b28757529c0a996d3801153f5e6c168df24336231aab9c69fe90cb251a69e29fd2126aaba00b59953576c836972b348b9a4bf20f6310c30e71a846a5aa5a3026a955097e0b8a0b8c66b0d8601e18833d249f3a8e813b5c62c5020830e75e8c1b3b96e9ab9f3da855151f611d821c462d65917c66ce007d46c3783931874741af5256103c6f9bafa7a348d82bb42eba5a5a9edb74e43a1aa9dc98c808ac15235ae65f8d81ad63d193ff62d47324388bb1904d7f50ef15ac0463591261da0bac216a1d60521a7067319969c9489586a562bb6f49a12521d800215d0cae649d647ffbb1c0722455f4a8a13a3070464e6a94977f253b5734c434061ac621d96b4a72827b1792800ecca9014dda512f2146636c08327e582028519e59c8b16679d6354d43ba6a3e69ad66054ebd7613aba0b00c5018083a9b0e3338793528eb8a326a0e607764b3aab5906c4a026de04dc651d95030710f6309b01b6f8c7628232a02be29eb7e37aef180dc24eb4c54ada70cec17807fa1aa9e04b10c5a40a89627236a19de567a916c3e9c98d203278981802b35a73fa804cf787da25c9448441c19134e1034c5275e87ed1c82111d65ab4f460b56476b5dac7c656e9d535695ce674a196d50aa1f3e9cd462886e8f90dd4b456048837c1d170ee14d4a36cf0b082acc716c2382828861b46ec51b632f4e6d733f2a4e6f1d2613c390d66c1ab25a74cd9a330cfba9121230af564f57a9e48a698af30b9d1425617f51387647203690df058d4338a675a93419bf595ba69805a4a726314c1f1c07241bb2aca616b541cb8b7859d574a2a7f502da6c689ff84dd50f30290f7ee82bfd97ee7970338a016d27358af4a7145bcb6eefaddf8b344bc731cd8c3a8ceb3b38a5bd1cdf10700216635940b8205d719583fe95e128239b532294a27844b925fe5fa92b7b0b351ac192fa02582a3d4dde2b278bc44fd6992a889549f065ac21fd07e914a27a77733b1cbe9d9935b8a1ef88e29861323f11bf95e57116229f09622c3176da52a383b32952791a74411b8196d398c7141c57ec4ce16138319c090e7ef12569a62c92602b0f4d3d59e168bb9d3c55669036a81a92a570894f8024ef0e96945c844e11d774f765f9226f68f83f317f964148a1c73f718bf76cfb28f74ac06e0e4a3e91497bc1496153ad6aba02d179499d6486b4224c466f8abc1ed10b0a38a460e9837d9bb27a8598d89790201f972b5a3d4ffc485753708ff191183eeca15e090ca0ec7c3d871a145b62fe4517324b4c225aaa19e64b8030024ae1aee966f771c33190a0fd9e886acb53367c95162fa4a228283bd157e7164d8e9997346d248da3066406be5bea523d253366f4a5c45af015634130853d228a604fa10a542e65e40e94ac28330113d4367b60d782a2,
  0xe97705a12f487993bc2716c5c2183db2736a4b9798bae9217ad1a6d96e28155698d85368b2c6dc5378b47e096f42f3871e6a1f39233a107053a196a5af3173f885f020f177212b4a7f040ce15ca4bcc6cdd5bc3897204d5873766b0a10f6dbd87d5670c8aee41fd370e2d9224ab539c971212196afb7453afbd00016c6c22cb2005338355eda6ed0589625a2eaf50e74ba29863986205e67ecb901917e605095cf5286ea5f9531e2aaf9ffa9c6345cb4165a6ac1fbf45f48b6653baa001af2104537f1a31990549a85ea2cc54c47d5224099b869a9f921d781d71bb861e44cb7e92617b469819be0ba44a83259d90651c611f670f939f4e9bf13e6d315a1ca3878c89ff2a090a08487671929be6897578b02e449b257d7c8e8a354e6eec6bf23dc778e958f66144268f7a98467e104d4f1607e272943227188c57af32ee0abc8f1628c729cb2ebd4809a6cb34c6a2865b243b1a2b670aa47c5303e274be0327adc926f77d839534913c00f9177c1a0e1b938f729b0720260af290f3563221e9413422e8b1dca81155bc336f47cf0b87b0d038fdad555a34150e2f412523aa0c27337cf71142484c5112ad6fa74e241226a3aba330014f2f95b056b2520601d88d44106d313a35192abc5a0d227118877e258cae258c9565079e3a9d608690803f3c441d4ec59bbf1b6843d47a5f48b37ae87140087a5b5336255a4c51f81da44df8ab5b2cd10189a530a585546fab9f7d15a82b1c3c4b463c265ed495f6a9b180051204873e80407e500d552a5590c84b0e706b3eaf8af9137e2d7f039658555c86669373b229ae6217704e3ff55a58a0b40978343a55bea2f073a619c63bad783e51937fb7611920ac89df29a478e850bc178e03552469a1e4557018834e5835be336d6afda9ce81937ab55570025704d872cb8b79989c0b9d62bd0992a3aeb150544a49a858837d76488250b40bed446b5a401a8359658c31357c53248512589e3c3b3d905a4b78430eed48cd060ab1cb94fd712f8a8967c50c233c948bc593834714701a87b630c9353c119b9edd1fd38fd42e8333ff60c169ff5f8397876e938a9b9354af831826632ea26c2f712b2b2f9a7ac1a4aca90bb15f42c42eb845e6527541022841b16e8b6352a270c89143a12e3fed14e216782aef98f33c18687949e32dd3124404f455cb12fb33bc3d5dae6c0ea0760a2ac70e153cac2e5d7881a6690041027107b89f9305818cc287620736a5023b755c38b0a030a97f646d76a431aea62aca6b838d1b3fc1364322ec70fbac0209e9a5de0b466516030162a2553e0763abbd088f31d450cd6a770783552f258cac0c10ea477a8d0a190c37bb730016b4302b96b63b1176e877c761d2489a531d6f4b3dbe3189582850fa39a07e321d5a27bf002095bb51c1a5f73d9217577f367875730d9523ac306e11562180fb4c7a60e95f0a769947633b45,
  0xa0f960a4622d130bb0d3a89c29404770ad0f69902f09a0bf1cf574ca44220d4584e899697bf52cdcabc00e5523ba9a8c74b8afc6682e05f703bb682247a838447b722f4b81dc942e8b0d9b635ec59c1a9f56185c670d697b51bd1ce153c141c32f02801239e61d84152341c99dc001d66c4e72d5a08d66d56fd06817776c2cd154fa3d760bbeaa134f309353063e86b33eea831731191443158858775c384c07893a23791bdd0ff54bb886c19fdaa7cd725b99b710ed84a7075e1cf686af4f893704793aa25774279dd65a1234ce07ab031283b03b889d5191904a69a08510a28c9b4765a2fe8ffe53e90368825c0734624ca7ee4dd11c9988bc00191ca22d66087128cb80b3af8c5f6b074c74afb0fe49480eb519ac8e7e57e19fcb7453035faad7419266ad4c7b2ccf9f4f06384fa42ef878721ef929b35c2e1c7fa2365441452349549c0b400b591d6a0c842f32c9311c1e54a11c412236f16638624466d30a871164a1435ca712fa97a75f980e204cd832ed09b2615ba9c7001649c1841f59cf070d4e0847ab007e35ce5d75669c29879b45a84091169fd439d014b53797b1ca32f7878074742f92320d35a57de3853858bd5e5534438c15868b6ae86a692019b16e139a246e5950149793ed81be4a5f2d3909e114296df38f251fe6568e9adc1dc9241f92db0be4259f3c71993a0a0b6ec81eaf7795727d7b576434435d638b6eda9796a4fe47af5d222fa6814189b242cd98755f07797d7d2d38d586be620b8ac49a482c4172c131486ed71b2e296e256d409e07b1484715be0a3d698e89077301613d40a95498151733753bb98df3a7b7491f9bd07461698871b31b1194e20b273b7c305081e82c8e136103fca18f4a1c6bab73c39e6c9c9231e73b224e0d8aa7730544c46a5e578d086f48a81ddf6f269cbd6bf8a42a7d2b9d567f224bf8ae73426c9a882dbb3a4c6baf582fb09a00d6aca2422671fe95d1052189da63975db6a40706532e7c79422fba48ce73790afe31a02ee93559322771d112a337da81bd0d8e850661c49a5700ca8dd16754a82039c422369093a62964bf897088887ebc31272bea5d4393fd13db73d7aecd84862e8a30e73da493ca6bd4a83e47d969f55d64910b6a940e802f221faf5c04341c24f8266a239e228772b368f8142b08f902bb3e1a71ec240878303d631e88912eaa38920a25985f7f385517c225bb71d172070baa9f7cadc0666b5a270ca913841369809d23b53aeb5fd483f03e4f811c3948688d8a1d3640a6605f600a3f808e630c73209619959212932238a26f8f3321f9a25017d1393140151f4977d09e91a7f1972c2658a0b999995bf5475775f84dcd65164f7d754b96273ee984805f1115b151a4850a54746b1f42d856bd0df96df4899e221d1af646a892230865097c330d0b0a09727f6495b977bf192812a0a3fead79771925580b442edf,
  0x5875753e18436883359225013d110278239a4b569b2c7dee245b9d3e0ed6abc020701d2b85a0a8cb7ef367606a6211afaa7f610594deac7834ca56f5479b75a3589900ae811b9d0a5b6d6cae2eee78e054754ee099a092eb6a307cbf4ecb8cdb5b1d72469999906e7dc28bad8a2f27b9483a5e6b01d47bf595bfa09694b832fc81d07a332a427de40fd57726335d0d930e68767b366d3d458002ab645bea61025bad78ab45725e8124e78729a4eb9dcb4e533ca389135b658c20395486548f0388777571421477290ff1824b9d962d24396f576464c6459105cb78bf626f9bed7a5c76ec61d1146e7770687a91c72172293741867cc992f51e72ad5d21a790e76abe9c92a2234c2b3be764c6344343ed769d253500609e530d47245b00a902af49068119af8c883ea4de4f6b8d3405314dcf84e7220c8c888a585fa6543035cd66f875da098e47f57a3093392a322275817aa0e0b06600839b3f520fa278a03f66ed3ae49f262de607ae24252aa384fd52a734c6015f4bdfa8e67c7881a830b34bb55e329e2d03e4251f795b926c67f7a9867caa26ee8e7f3bae0674ab4f4af6895ea4d804a9533cad502e0803dc1e109a8b52842bd0ae6312f847570cacaa0e9cae60c3926843f130ae5b0498a2379f1be194f575f5b1ff19a148b36deb4ae844c690be4854563d304f1c897cfb1ea189a4756485d878b920679569a2fe8d4e6e1b1f8682e21d271b0e50aa15d08114b21f1b222b6e3fb0aba6666770d71b1a8187a726146b28e823a1183a412c938bb045376238176bf52ad532eb3193563b74356fe85be302d89b71454224220680223137c858f4ac33add427746e3ba6aa22182f87209699109afd9fb05b8405fa0cf128d87ac2220c6b8815493df862a067b19aac481c54ff13022482117c68efa0305ff93cfd77d809fc7a2802be5e487d61720c710735cc51126d4598bb02ba3e2c84e06aa92e4f3da03caa6258af7030ac390197fe21720bdd7cb00b7e2811ab860ebe01e92dd34b658f4d004f1776ab1483af7cda418d2224764f5ec2ad3f0dd9620f6ece61578a4b99ce956d139b30c7ab693c826e190d72720978792ac47933515159aaa0e0414256830ead56c6a9b53928953c7b471858611a74361cb3072c833a3601113e56e58eda6b53276838c61a096edb8d572c3c68d6157d0e7a5c64b208826866cb0ea270757a061e714a445fe161b542a7a9f762fa807f7792831b83709dc434ed1e2926d50fd8781676c56d9c36170ed8934ba5de323b50b11a450b87008a89746705139747a6113da1561ff02718b21884d7329b2e5425e17d2273fc1e5d5514acdf67b99e702d09b13b3743852cad34a8109399959b93515a934cf73c758b4b33bc888492dd7fef8ac9105f50a5017c3ec69394681e49563d4d2da15e402f55312f257372ad44fb8fb06ce0010260259e8ca8263ab5602c,
  0x52e45041836c71f641e358fc7d85202a4cef05a391497cdc6ca744cb0438a2a606323e4671ce98e23d7b34a491be22226b24073733ba30c388640ace0cea5311864a62094f2065c9a72f114d4da5594723385fc366b1a4ba74da37de880c39599c8d25513e72aaba50831db7a11c0c3446b3369a83db607da0ae22ec10b3a2d31f0239667123146c37bb6f2ba7bb995f4c5427912b3a28ba407014770035355f1ba8023553210fb40e040d48789688e67895a71c5ea7651083308c7bafca9b4a19e58db189d605626196aa18aee83a611ead18180dda21444d7a072d564147b93db6614564da1b8240042789ac9f5a3965e9779c03432f56021b0d6c3f1a46ce2c441bdd121c7f2075d242578eb3462f88b88d66a7304feb052a5f50017b8a180a5396528425340f7fc93c06861578ff7683a46783170bee94892f3c77fea66560ad27d33d0f42e450df8f8582c34aab79a955b929e0283b23b750cba41305cb1f3312a54a6c50e35ab293fb3d1a29484c23467f8037a10d0e26b10e02ab1b3d21767fa748fe16804fb19f618d6984ec67ad5cbe80af060897001bd038e1627f8bc687526d35255c4103433e419727d11cfb9375ad8582c49c274b0d4dae944f256e0a3252ea0f3f30ad857c7ff2500c12fa6ba6696b93121a855f6583875ba37f0654a411383b6986af301c2004aa4c22f4a5f59b1a2d13ab77ab9f5f6b22f977ed89fe8a3da3b6a9ed013314a873cd27a00c43111915b70c4f2a2a6f7d455db0443b69207d108c040721146c15353007968473816f0a1fa0905b1d0f175fca1fd59fd7a5645f99a09c6ae79a3c413092f798518e1c1e416712179b2c348776a2ac30d80e97631b18d47e0159eea43a2bf68d91092a03c8197e9a8d0eef072149d33acf20960d52892664a27bcf760921386088a35b037d7d303ad4658a115f3aa638b46b9f1c566b7e91e246e04903741f97df81351a5f95c20cf29dd0996a4f744a9c077892fb0faa737b5d691b66b2521affa4012b146af81dcf766194eb5c83177e6b44150b3e4e777432a431623b4b2d5c4701319aa0c2398a3a9a4812ad4a54252fad550028468b189af657d561f79c5e2751786c4eff196baa52a9ca838c2d0f813f48fb59376cb81614a3fa9d291a3b472460dd9ee91ab4811219a2454e47d79fea26ce92ea336162db18888b7d27918f016ae14d7ba9ec98a366555b7a05af5e8464ce0d4565979e5f1ef14ff2360aabe39c2c8f4227dd509f661518a780c5760198b8a8208b513893aab6a6c95783002c47b82a783a479b1e632c7431448f746603c0189a5c984c262cafacf04b6b611f4fb5a58b00fe8f631ac1930e3328144f12fe91849f3aa9dc0ac5ac0d63689ac8459c576b9fa506fc315038b530d322400320a10d7a6f85fd1c47835a6fcd9c037eac4f3d5039864c06e844b39861158b5ca539ce12475d2909b9,
  0x5f924664522a9f981992942273c4ad38ff7420c263505e046266c917687139b20c882f577471eb2679fab29901d140d04273aa67b4d42ac0e9a2545602d529a56c352f9a1573b731b7089a299e890d33b1e6087518a3d866cc8803b58f883ab2d034c868f587e98782f26254d74104f7d0f7afaa361474717c9961371da1f546b908a057accaa61447f16516ec4416d4664b1db6ae665b6242d4a807cd20c36722b0751a9da097a6e9a3cc10aab114dad3f3f1c96d04c7183685d69a50f57ce18b525101fb70958409219998c7a9a2e6b284f4995dc060997d629a24bbf305d5a6799733ca64505aa00767d3bf8588188ea065ab0d33a6281a234ab094a618a2328922e13b7435c6c8b9b848ba71b577e3b189e91c852641871af9f17044c197f815b275c732e3a2d9a459b70a5575441c94b8e05d3aea471ad333963089721434f5e0d6ee86e3d83c92a981caf9c21adae59a715b84822846834b1225aac7f23f3351556377da2975d325338d949402d584e23964b3faf89ee525b653030dc1bf3a9082fc41874a54e1e6c28382027264f2bab23671568a1d993228c73710c047903f99b643d3c05208a885f2f4cac0afd8f472c01532e4a670781829fa48c0fe7b0e488501d8100a46cf74b1d77205b93aa911cf11d4760038b100a46407b0e28af7524d731ca0904a78261ba22205df1a8ac0e17ab583c2229dc6fe62d81394e539732b940ca2d9230155c708b7f33709ba6827f72e142d670f8738b8b909850071045f91334902a849950e55baf8c9c678a673c2714961e82527a346a6f162327c17d20125e5c9209a25b792003a92b2187383a3dd67b1f45e5a9423f150db56b3d3bb642af2c371a2e43da854d16c2b16602cc11f08e8527be7277ac356ba514e93d36a63a48174215669e85b3b0d501982588945256805408a0f27bda99a21e5e357f56f078317db8aa560dc95b1053f62fcd383e2f1c2bf220bba2fa5b7005ed2c0c1ac8849967805f1a31a2528121b8af7612939d86876e4b2879ca34f73bf17b579af627c025113aac8fc33be62000415d64c6126f41251fe62f035ffa930f4c56702e2e286fb01e4c931454b351ca30a717e6714a27326609594f290e025e9c1e71d10d8f3ce95d3b41bbb00472f688bd8c219b304e4250791ef75d7306158768b15203ff94613d046030b1b706af3a12b06a62098e69abd61a340b8292ff1b3680c03f4c378c686e9ab912a1173c9e38806225059c1d662301074e4d592910329db05ae7195d8f06907bb274820ca3b14c398c0309dc6255324c961a23b4a46c862073eb53bf6c3974c1b219a5e29d773c289cf2060f7c39407e60bbaad65ebd813a38c289b951b85ecf6f774bb94f20232860885d8f0a8401558b6ca6c317cfac28021a67ada0dd9bcf88b240b88485192073ac139a123840de94aba5daaa11a32093dc48896a4d0823]
private def topCoeffPage1 : Array ℕ := #[
  0xb0248a3142868955479d58d55a385b797c873b4e1e2eab1f1beda5651b79652b84cc79de79af99006aad8a2f2003323e520b079b17bf328ca7527a84addc98531dbc3e3682eba6482de98e6aafd17c5e0ec476e6799352699e545b5b5c8880030a215f5349210f95af589e624c787d286cc5547d7dfd699a495d2f4216ea2066734387b47fe56e0711622b114a6f7e5fae2e511b4fbd8478024da1105994758998b072e2955c02712c0c2d4172b25ae740ea1dcd57f4a57c7f0322a29a42852410e384dd754f781914c8384f2f8177625b79854609c06d85713b04811affaf205e2fa9668bc7417c546cafea0569481eb1d329f87dde630386c8623c39fc9cea2282057e948d5ecb9e6c47588c4a2ebc30d5763442b5b0cf09f47b7713cd40723a00aedc27b63caa5c12a58e47f42e80ab3b20fb69f319a17f67a782891f477a129a7bbe391985a23a5f13201dc945f434f30a2987277a3d06db0aad2bdd419d07df3bca431ba92780af2302a30e3e9a78d212c69f1ca252a3f10eab7d83825010bc8f817cb3a43d0c44af821958244536b9911273649e0f72b90cd45d4f4eaa7d1043ce8a45309277a98cbc9185963609c2a8f4423987c20da62ab344ec31959e6222e12939706a076a22482cf52a2696fc27eb3a5b8c1b0de70285323e458db107acd17aba3c8a1fd7386679c6076c1f90735107db8d0d21d675ce9d5d85d684f91a94203658e284a50ca38db494865ba282da7ba1453204862b2396d3959437660d3da3e103d6a40fa5ca140b12916933942c0b4825980aad982c130290a71c6a5a5d561831cf8a33a4f24b7e8fe40e515258a5cb21f232b8a0c287a13c0613991d1aa20e7d0d32398b8722d3ad9e9c1168c5453239fe3b2808f779c781dab1810c380ab1427b8f8517ada539768d2696005e3d79682b388c25ec5b292f0f0b8ba203225251819005856229b64c9e5ad81ba5445a3b95b0a175ca62019600542c408975951682acbe1cc2ab5e91582306a03c783333c83608444388cd6153b17541584ee09dc4184276c77cf766d401a66d7e04d325662640996779f25c337af333de4fa9838a5a093f4ba2ca83c093469c65676771cdaadf28a46f4b40ba054380d587487d6d0de11d4273502d60633ea60a5a9507a045b64d4e9e46882f8d9535b0107632aa08782ec77c635b55204b00cc287b932a07169fbc98a09dbc20a4969f5b1a78859bddb0e07a6379fa321960419e2a2e061c67364457b760702e9c4797223126436f0a35b558ce26f305c4703057c71b0c43247f4244ce589b64daa7f7803d856e1d5b2c9f5ddca2ff54468c3d161cae305ff97a202a2645573da28d307c4f86690c1931c085f33bd4246ba3ab34fc8aa24f28023a8b6f59ad659e4cd51ad35d6396b506b0588c36a2ab7c71feb10faab50399258f675f8e388e8b4ada8184831cb05ba50868cc08ee,
  0x570da3ea847daa88827320474f596f213abb3e8c33b114d861f99d7013c558ff3536310c03162cc16af4125607de2d5271219af26f943b74689c1e7589702698819e01115f0c33a35570039736465d3877b6335eabb41d83138057c86071748047e006992b6b4c1c856c470037da4f2c0e2e771d51f918f64e0131b8b27034e9abe223b47b2a265d94fb5fea87b880a61b9281f683a678b4ad016764015b9547375d71b10df7997e58ed08e9009407eb00868b1facf6293277ed2f2f034f92500d14350997a73f4c732c9d11aa2232f532217a313582303d7ca2637536fb1bc9347b8f6413680fb6827f185b98d888f7995aa8ef74afa7a38b4290c6798c62831a9d563a0ee15a3787db3c62536da456263750c73c447d3f1eb4297c6fc71f8698dc56340387a7066bb784bd87849b759821369944d27d428d3f482007b4a8441a68805770486574920b2797379351ab53255804a0839c4e1b3644e4089d40a544619a8107ec9aaaa04c77f126348aa6489bafd75d165e89636115e41d234be3aeceaee065133b7ca8241a9d41a58ff778210832353d02fc43b21cd305926cbeaac2ab1a94d93abc7f7bb08b0ce02df7601753fa13ac68170aa94af6afe786428436397e9f784296894c8d6c40d4559ea4b30e3d7f1238e6403b9c6b39e48ca2a75376963de89eb558b037d36e4da4e892b0580727b52f1720d305ab4fbe06cd9b1d9566213a93a66a105b5d75759efa75b79e89670762070b766aa55bcd095c1a7656e458e803e266f6aa366c6f4530071f515f0ab0ae0468b447a6705b9557334c86784ebe8b653240823b59776d4258e547539d7da33868393b948c382fc52a3b37e71d8f1a789f599dec83ca82493b1c48726bdd7afb053610e9641f301161b171bf92205dc92654962fa8f12884556477c88b427996a5728d174f173d1983fb8be19ddb5294095794093e000300aaec407f607a7758313f52d554df8d0f630b8c04a39e24925db35563115c818e45dc490d53218eb776111001851d8861a45739ec081829222b1e736e22b97eb80d9f6fe06d328532456f9ee539068aa43aba41b06c5e09cca7b9aa4e4c4f7bdc59386a1a945d5489685f16d53d1f146a2d049cb90cb43ba626073de3420001013f5482c9749b4c7b908c4a851473ac5b5ad507c812a315fa9d7c465a4e0fa79b56d2a6c90256110241971ce681e152c605478fb31c181280af6f424303fd21669f4d8ad5146265af01311db8aae10d3c32382e9e48184618433e5525730c2c6a389e6083100d287f0e23a2c35f22ae7b54971951354774b01d15ad5b443e38240d2d61380f57af3681c9a2e475f14394b0aa579963fb2e7866a80ef723ea2a11507a8ac21dd601b976c11ac5a8939b4943bb0e8ba03e1ec755653faa79a49df8889804cb8bb413dc2d19385c5fa59d757d7a115d6fc167c78ce5082a715b4773,
  0x856fa26b81907f098c23abba85709db4149d2360b2622ce42094771387c92e6913571ce3ad066f2174e31f4ea20d7d6239d7575f5d8d5cef4d73047d3ade7f4161975b3c1383016142c4375d6158aa4f849501e34da2655515146d52537561ad0bcc65135172ad5616bf40bb8db215a9418d59eb7b56530bb0a7852220c138a0afc92b0d8cbd2baf64d91be19c7ca49d4b685f9a71b22ffc696f4ed42318146b9db089057fb3154f9964466756709d6f508358fe95b1625b49bc49255d143a9939c38a47530442f803b9327c30c0120428d859dd2a0c828d2bba913b303c94fea55142cd82e47d5715af0cac824387b491aa84b978b952017988423182ee6da258068e9337b3aedd549a927c738c65a644b879212d022313183f905eab824b5a35b9af4d437036fc0bd8a1ec622e72f821aba04b5ce6113e965013c43ff531c95092859a57477abf6f46788173d5780d5e288b232023569b8d42028e1d0109d802b215b20ec6249a1236453b994e5ef727130930608dad3760d01fea0ec552b87f30909d1688558170b2009c80ce54754441aef438b848a46507145f37637c99678f0a59904284d9425409ef919d7a35120655b996903cee84d842c937259b4556429009248326876569786208c28e0f7841a0f596aa16fb5b5e5f6b2a5b109310576e4b771737612fa1528ca811329238465190acef7f564cdf06ec981e3fd6867524da1eba85a55dda7b7b2f135ca53b951c758d037816045802329b73525f5c593bb0784f18e483d274034fcb994e891e83208b73005f61c9aef4626827a53d7fa952899774fba714092e4a5e088c50d15d967ccb00fa0347491f085b96e330e765b817863425575d873838434be080fd5108997e884298cd0ae9a49791b8755378a6733723b188e86ca60ce592365fe5311d71968a16803812b9404f624306ca3c269ed685316e6c59452d5062ee677881e2932d810a67ea772618f87c4a26d333fb76e44c572b513f36a1a25fef7c798f7a68c4080d9fe64b3ea91518e403563daf8b3c128fac72517c91e01e4a0a3578385afa6bc90df090a4293859a417eb7ca44f3939e08d223636a2a07d1b678b17231abe03ab413c2f88731b10d74218ad849965ab9093ef0b6c7ea0516a52e40e24897837a49f368f833f6d0e6728008dc60cb365804b8e740f6f7a1c583d28a0470f8a440018b308da5c68551dae57610111eb361526d92266a7df2c55395c181e4e412cb46bac55cd25f6229387c93ab021b6511694c2203874a426b85ef886c16d454c1769b7ae9b6b02271e3968321405da949019a81c669ead19da1b821e2a49b105c59161a37e84ea621e2bd03b8887a0552e1a8f09ee9f430fd29362a175612a4ba48ec863aa85a87257275039be349e24a69e20404b2eb2a0d8641f491b44b1729b07739d24213b4b794e48a2bbac1e59862cee8eff554a588a,
  0x7b7d2581adb91df245698b1faad77361708074e683aba8c4901c180860dd824412b02f68119dac0ea39a5a4d4d8172dd267e0f2345b69783adf669892c4639c2425aa638a45684aaaaef45f2a8caaff636850ad239f3306a2bfea37c5d4467a7796670293ab395f3463576754927a10d627f1a0d535925cf8e9451b98bb26e27b08f5c6b74ba330ea28486b83a3b8d58260116cb746514067c6f01c875038c767ac62f08863c70c68399847700174abc405028a06278024543861ef509f68b2c305db1ae5b0e329c80fa451a47ba739f380f2d9037ed416278e8554103ada2f533ce6f31a3e2ade9686901af601e05135d42811f072f57f41b7388775fe2abcc87523f676013440009992bff278890fb3efab06222bbaa6a63fe9bfa4577839087f00dd919419ecf2e2931d88347a18f9a6444d1511aa14fa6941afc2394780e7c1023487e103e2b5b2363de159e7b4118db47d8100b46f886ae4a0837d3ac95a73846cc746da4b0400246214d3f140692a4965ca7047e3623f689a86c78a07d477582c59f7e6a2209ad845360e9093745e94aa472455b4c8810731f5105677d0cb31e8e653a4f6b69fe513d0ccc65e101df74ad62785d342db015970c339e0a63f9509f36986956889e022624cb62bf574017b27e6baef71dbb95cd56f14c1c2aa34fe16c509cd1335e5acb59570f1538477f513e6d66eb325d608b27ea403f90734460ac6b611c43e83b7068372cb30f000ab636fb6c3e3cff46fd7dd985d75753534f331641c100071eea45704bb958339c743bc8289b308056aa07796c65507184fd1a8b68de9952964463cbad130089146a5ff0617c6eb2545792f64e8c27dd14475f726ca734727a2da5c5739f71a90a2872581709a25967de247d401065dd34d15df9324475f069c18b638abb40c822b39822a2ec2e0c962b2c313f2a54db6ab32fc0388b93ed3f246ccf029881f9770176d035476b75155436d15714188da57994bc9d12010c60d48f376cdf2a3d92a60b72294aa6326a4fb183141dada770a86824aead1dd547ec3b515ec81d9457cba44a7ce284513847b1a9245a47e52f6319b09961848325475d69683e447d9a847734972c54e383f23f43912b9f24496f737c4267615f672e70e36a1204e564a700630e048274a2986747692414166e9693bd0d1e20d544bf28cf14a90241869c6fd4294d41d00c484ead57a30200a71f51789d9128a75b922efe165721db30102bb84f9aa291ad9c9a9e95de91bb2b0aa3d7193aa845af843a5b57440b1644c93448904385d6900224ac8a493252034e25e53720740591c254011c97793e3d2a35d1427d64e008c3a9399c91b16a57f0307910f66b1d92fe2cb82a1358b037bc503510be6c62a36a0d76813f80292d17a0867b358dc10bf590c669743dc6155e279f0785b021948c5979114996fb78a98690844c9b324139059c3ee2,
  0x4623315b97a9007a90eb0c24b1a84cf292c3a5da6c5874698465af4a068f1aae104ba5555bf506d132dc91019f8a7d5d74bcaa566dae7d489280ac94aeef5be2216c462142cb00b01c840aca71036ee3858860494d27097da31929e8124d711b9f083dc9182a16273f7a9bf1336887107811394b360d35cc1b87199e4e1191df774995a47cf06b9f8eeb9584169d189381654d4c84e21adf3bb00bffa6ac0b59a96e5dc9a8c8713383af8f9caf9a090538896014a8583aec585ba68380c39fe82a7cafc1a72aa5b64af8779970bd08186ed38b5c4c156b6016e72ad23cfe6fd85df9464f41aa21db295b75b985561698b24599e10744a81364c516c2648a66371e998b86a76ba9551f2d2a7a4ea2727500365a323e4b509b7e5c05eb463d4db35e05205eafae07ffae9255f52f73712a6c8eae1b70d7a53a75c97ea7787e8c8e16fc102e3fe18579138e55fb9f0fa53d0a84202806aa992fac432fd17f33928b056950f4782187cb6f5c265b0e06232f00b7a3e7972a21e248246963692c95281d21833b8b10458c27c755aa7a748d72075208055ca004e99928688e91471e32aded0a476966809e8da28465006c88ae4d17a58dafa756b5a2970bf28d4d00d53eb30e371a6d1a9f06fe6b8f003c1ae9a72847271587ad4178e411d340042a714dc122605fc18e3483ac825b277e5156a8f27b6e066f7ee6210a648698909627822e49bc78d86aa2184c44cd44c49b9695f60e584fc982c667af6d9a600d435e50bb9af111f48596760b486d9dd3774d6fa7008323df4b982fd791ddb1653dcd483604653f21024464f84fde3d9158aa686234af67ca5b10396f37c689a72b4caafcaef545b130283985840e358c16c24c572f2ea75e08fb14524c9481e0a3c82de81a3d4f0971a76d4d1c712a06474648f53d1d625d729e1ed38343735e16f5881b87db572daed513425a5f7e5246da430e3c73134f161e76b79ed3778e7c561a03062d7a8e88a2a1fe41f0a8f721edaef4a8854c292d1843e41cf331da15b23a918cf758cc10e28b428f8b17385d309b2b24b891f137f9a164920c5696544b6f9512ae186452a31fa1957f22179b9c163d027e53e3659c559d011a6798b02518801625128f1c20890d48609827b0bf340e54c30c77771d7df9044410891b8681be56d883a41f12506a660686125e87190d528ca7e22614166e3ab39da3712d4be363985c9f69cea2e290b13f2905860e0e4b1d81f024c1715a257b2f1832082791adaa1ed077e894934dbb6f7755f4493f9959967329063c6f024f90cc74c4b1962c62305927fd116178233b444c6a3616a7510f3e4fe1138b2ec762050a5e569c7522863aa17672555a995e234ded2e070eaa4ae3ae512eb5954810e0952bab3592c71ea28d0684a500cf28114d6b0eeb7d3934ba00f22fb675ad04d64abc79fe2edc2fe9af85492a04530207a888]
private def topCoeffPages : Array (Array ℕ) := #[topCoeffPage0,topCoeffPage1]
private def topCoeff (i : ℕ) : ℕ := ((topCoeffPages[i/8]?).getD #[])[i%8]?.getD 0
private def leadingRowsAt (index : ℕ) : Prop := rowOK data.radix 45691 531 520 (data.digit (topCoeff index)) data.ordinaryWide (oneAt (507+index))=true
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
private theorem leadingRows (i : Fin 13) : rowOK data.radix 45691 531 520 (data.digit (topCoeff i.val)) data.ordinaryWide (oneAt (507+i.val))=true := by
  simpa only [leadingRowsAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append leadingRowsFrom0 leadingRowsFrom2) (rowRange_append leadingRowsFrom4 leadingRowsFrom6)) (rowRange_append (rowRange_append leadingRowsFrom8 leadingRowsFrom10) leadingRowsFrom12)) i)
private def coefficientRows : Matrix (Fin 13) (Fin 531) (ZMod 45691) :=
  fun i d => data.digit (topCoeff i.val) d.val
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem ordinaryInjective :
    Function.Injective (ordinary (33442 : ZMod 45691) data.color data.normal 40).mulVec := by
  let x := fun d : Fin 531 => ((33442 : ZMod 45691)^data.color d)⁻¹
  have phases (i j : ℕ) : (((33442 : ZMod 45691)^(i*j))⁻¹)=(((33442 : ZMod 45691)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (33442 : ZMod 45691) data.color data.normal 40=
      Friedland430Leading.samples x data.normal 40 := by
    ext d tl
    change ((33442 : ZMod 45691)^(tl.1.val*data.color d))⁻¹ * _ = ((33442 ^ data.color d : ZMod 45691)⁻¹)^tl.1.val * _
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
    data.row_cast 33442 rootChecks.2 rootChecks.1,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq
private def packet2x1CoeffsPage0 : Array ℕ := #[
  0x18f93a9802627fe95bd71100afcc155799f2080784fb7e9a274d,
  0x6f698c8d314a329d6b0270862aa01dd0a1de8509167c05e90909,
  0x758568c518fd376e701e03ff47e14df5b24b52b73020a1060802,
  0x1bd44a37ad59893668b5a7495237a2dc1a8ca3c265995192a6c7,
  0x597544fc8a704545823b700f702e581375508a04428b5e844f3d,
  0x6d6f90c528241f542b1f07a672c3086b55484dfe6cdb9b235414,
  0x45b5810188c554c30699643b0ffc6eeaa5440193977289e51bf3,
  0x852e915d39cc03a6253d9efd71f6a23d72e321dc3c2819df660b]
private def packet2x1CoeffsPage1 : Array ℕ := #[
  0xa65c14f2a3445b42a7555b108d2d50a46af47f263dfd5a191529,
  0x6d474efe25942991a439799d7aa03dec27202c745870125ea105,
  0xb0a2892f037e05d379b9244193092bf7287a4dafa4db2c724490,
  0x780585edae05814402aeb1789b2835a5a45f0223a3ee9251894d,
  0x9fc81d94a32300e97d4e89580dff8f040e8798a74c0b8d630ffb,
  0x57000e6358df75be8c068a6f4eaf86f367f74ce3665b3fc87526,
  0x3be84aa20052a4c8158b79e647b86e2f31345c7d19c93b4d0f82,
  0x256565a65cb69f47081953d0415f4139a08c1b4f6196a8870326]
private def packet2x1CoeffsPage2 : Array ℕ := #[
  0x66e3cd8af7f3d930a3d7d4686685a5654ea1cd458c513fd38ab,
  0x104b2777077941592508aca1ae6f5135939c3ca49aaa970478db,
  0x52d2354129902309aff01632854b628c8a3d7e49b18d91d9500f,
  0x3d7c067009b085b17ddc592199546229213aa254afc022137c5a,
  0x1b0190986b0c0b28928a32d87ed25dc20f1e08514589388b37f6,
  0x4163782c149704ba440706409644367b851c4a1e594a009e0882]
private def packet2x1CoeffsPages : Array (Array ℕ) := #[packet2x1CoeffsPage0,packet2x1CoeffsPage1,packet2x1CoeffsPage2]
private def packet2x1Coeffs (i : ℕ) : ℕ := ((packet2x1CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet2x1InvPage0 : Array ℕ := #[
  0x107f663366aa223e2c6a4e45995461db774b8a66073e9d0464c5,
  0x26cc1931823932f49e94a44c01af3f31927b873e4e2b0fd13cf3,
  0x5f7734627681427900fab1fc960f706c73bd443ab1e75ef435bb,
  0x65c10ed9786c2a7f0abd6a1609ae4bc61a4a87f232347aa46e56,
  0x512676fb811093c185ac70c87a6306c26db018e6259e6d8944a5,
  0x27a081e3aa4c1d0aab006bf546617482a2665a5a685228d73092,
  0x813532cb9e07350e183f14db5fdf84da1d285df890707aec7095,
  0x4ebf75e894b64fb657a56b0b68e514f96627901e7aa864786ea9]
private def packet2x1InvPage1 : Array ℕ := #[
  0x93b10e117f0f99ca56dca6041b658b1802187b1e6d208c487075,
  0xa1d31f760ecf56103d7e48cb3b60b1089cf764e9090f8d344ef3,
  0x910097c7764e50a28c800d598954a78c6e56abdf9aa25bb0a2aa,
  0x1d323e4230d9673c147f56b78b8755154b0272ea2212663b5739,
  0x921a174a3a2e2c8e0b193ed89a9f617f8a90422300aa23cf7ae9]
private def packet2x1InvPages : Array (Array ℕ) := #[packet2x1InvPage0,packet2x1InvPage1]
private def packet2x1Inv (i : ℕ) : ℕ := ((packet2x1InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet2x1 : Packet data 2 1 where
  shareDepth := 0
  quotientDepth := 4
  phases := fun i => packPowers (nodeAt i) 1 (data.inversePower (80*data.colors i))
  weights := fun _ => 0x1
  rawRows := packet2x1Coeffs
  quotientRows := packet2x1Coeffs
  leftRows := packet2x1Inv
private def packet2x1SAt (index : ℕ) : Prop := packet2x1.sharedWide index=encode data.radix 13 (data.scalarRow 80 index)
private theorem packet2x1SFrom0 : RowRange packet2x1SAt 0 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom24 : RowRange packet2x1SAt 24 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom48 : RowRange packet2x1SAt 48 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom72 : RowRange packet2x1SAt 72 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom96 : RowRange packet2x1SAt 96 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom120 : RowRange packet2x1SAt 120 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom144 : RowRange packet2x1SAt 144 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom168 : RowRange packet2x1SAt 168 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom192 : RowRange packet2x1SAt 192 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom216 : RowRange packet2x1SAt 216 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom240 : RowRange packet2x1SAt 240 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom264 : RowRange packet2x1SAt 264 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom288 : RowRange packet2x1SAt 288 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom312 : RowRange packet2x1SAt 312 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom336 : RowRange packet2x1SAt 336 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom360 : RowRange packet2x1SAt 360 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom384 : RowRange packet2x1SAt 384 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom408 : RowRange packet2x1SAt 408 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom432 : RowRange packet2x1SAt 432 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom456 : RowRange packet2x1SAt 456 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom480 : RowRange packet2x1SAt 480 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom504 : RowRange packet2x1SAt 504 24 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1SFrom528 : RowRange packet2x1SAt 528 3 := by
  unfold RowRange packet2x1SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1S (i : Fin 531) : packet2x1.sharedWide i.val=encode data.radix 13 (data.scalarRow 80 i.val) := by
  simpa only [packet2x1SAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet2x1SFrom0 packet2x1SFrom24) (rowRange_append packet2x1SFrom48 packet2x1SFrom72)) (rowRange_append (rowRange_append packet2x1SFrom96 packet2x1SFrom120) (rowRange_append packet2x1SFrom144 packet2x1SFrom168))) (rowRange_append (rowRange_append (rowRange_append packet2x1SFrom192 packet2x1SFrom216) (rowRange_append packet2x1SFrom240 packet2x1SFrom264)) (rowRange_append (rowRange_append packet2x1SFrom288 packet2x1SFrom312) (rowRange_append packet2x1SFrom336 packet2x1SFrom360)))) (rowRange_append (rowRange_append (rowRange_append packet2x1SFrom384 packet2x1SFrom408) (rowRange_append packet2x1SFrom432 packet2x1SFrom456)) (rowRange_append (rowRange_append packet2x1SFrom480 packet2x1SFrom504) packet2x1SFrom528))) i)
private def packet2x1QAt (index : ℕ) : Prop := packet2x1.quotientWide index=encode data.radix 13 (packet2x1.quotientAt index)
private theorem packet2x1QFrom0 : RowRange packet2x1QAt 0 12 := by
  unfold RowRange packet2x1QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1QFrom12 : RowRange packet2x1QAt 12 10 := by
  unfold RowRange packet2x1QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1Q (i : Fin 22) : packet2x1.quotientWide i.val=encode data.radix 13 (packet2x1.quotientAt i.val) := by
  simpa only [packet2x1QAt,Nat.zero_add] using ((rowRange_append packet2x1QFrom0 packet2x1QFrom12) i)
private def packet2x1RAt (index : ℕ) : Prop := rowOK data.radix 45691 531 13 (Packet.scaledAt data index) packet2x1.sharedWide (data.digit (packet2x1.rawRows index))=true
private theorem packet2x1RFrom0 : RowRange packet2x1RAt 0 6 := by
  unfold RowRange packet2x1RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1RFrom6 : RowRange packet2x1RAt 6 6 := by
  unfold RowRange packet2x1RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1RFrom12 : RowRange packet2x1RAt 12 6 := by
  unfold RowRange packet2x1RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1RFrom18 : RowRange packet2x1RAt 18 4 := by
  unfold RowRange packet2x1RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1R (i : Fin 22) : rowOK data.radix 45691 531 13 (Packet.scaledAt data i.val) packet2x1.sharedWide (data.digit (packet2x1.rawRows i.val))=true := by
  simpa only [packet2x1RAt,Nat.zero_add] using ((rowRange_append (rowRange_append packet2x1RFrom0 packet2x1RFrom6) (rowRange_append packet2x1RFrom12 packet2x1RFrom18)) i)
private def packet2x1IAt (index : ℕ) : Prop := rowOK data.radix 45691 22 13 (data.digit (packet2x1.leftRows index)) packet2x1.quotientWide (oneAt index)=true
private theorem packet2x1IFrom0 : RowRange packet2x1IAt 0 12 := by
  unfold RowRange packet2x1IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1IFrom12 : RowRange packet2x1IAt 12 1 := by
  unfold RowRange packet2x1IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet2x1I (i : Fin 13) : rowOK data.radix 45691 22 13 (data.digit (packet2x1.leftRows i.val)) packet2x1.quotientWide (oneAt i.val)=true := by
  simpa only [packet2x1IAt,Nat.zero_add] using ((rowRange_append packet2x1IFrom0 packet2x1IFrom12) i)
private theorem packet2x1Good : packet2x1.Good := ⟨by decide +kernel,packet2x1S,packet2x1Q,packet2x1R,packet2x1I⟩
private def packet5x4CoeffsPage0 : Array ℕ := #[
  0x70daa819581506e0496c9b680b13656b37dc942c94fc73af569b12f6986518580b1e84d2b0e97e9a04fa44e848714ce225a82cdc31670dac7f27acc417de1a924a6e31d366417bd57cb4ae74614c6f0a747d3c123695b1b1489ab1bb5da84ca837a62660821aa6c7,
  0x74cf8d47172da1efa4aa752e9ccb30e081a724a39da151163b93a9f300809f4317eaa4201fb529f33c202c420a705fb85c974fca4a560c345c9209a9a83c43dcaec0913845a9668b770396e421dab16982f90e109acba30c24ff4d98236f5bd597314d38424e2394,
  0x3340499e18a58e53c76ffdab2a3fa7174951a3430777ee79ca1a7b3a4f2e1392e9a72f74ad9bbd16de2a73613794ac674ab20e7b8d858d13bb2b4d1e920aeb047d55c3aca987ba200588e8478da29b41f5ab841fa7a5342ddf0db2a7c804fa8dd56a9ea03b9c22,
  0xae6e1e1e36fe843c42507d6d242e24009cde11aa138844ac212e587445ca891454355d1d2da9641872de79815ee97b1d83d07f385349392202eb8764697c254d7c1058255986755c48e1ae8e52fc52699f943f4c12597edf350a185269aa225d7c6960941ebc7c8e,
  0xb1158f6d58784520a29830e9a5ac14121e0e51d8902e9788954e072c6ebf6b699bbe8097a56d37963b20353d0924ac6018424d2d5e908acc0b6305685ee66fdfb1b25384408c4caa50fb90e028ad7194ad76378d43e300d2755b3aad9bd24ce31e1002b52832a183,
  0xace2277b1401a6d11a784a3d68e346ba01198dfb92380d84377d8bdca3d3101f2d26577b5e1955742b9178ad7feb9b0f9ba622a4738ba98a6f4269ec7a3465aa4a99441f690b900606e05a6ca4404473aa5e26941366b0868e92973673ec61dc38a9800c09107087,
  0x901a206191ac3d09371e1c8290c791084fdc9a592bf18e9d7e2baae42182376700b879be7269027b16270d7269b88116117431a988c9468985ec00543882504a053e8285afc08f50adcb84ce13c47b493b5dad779f2652bba492683a063b62f1082b85951d4f2dc5,
  0x228a42a92c2d5f103e03a0e9566d8b0a1ba223d6019b46e4655a81dc467b32064fe2059f8c93a1eb91c2645958b720ba80a420ae62eb2e2e43515698a2c9ad8c755066d75d6b7c22423a3cdd7b849d7312cc958a2bad30013bf1af083e321b482e310900769b0efa]
private def packet5x4CoeffsPage1 : Array ℕ := #[
  0x998eb1d12dd52b4906dda8034f9d567716bc47f188433d5c79bc4c7640566c0f908c10799d5eb092931c41aca1bc19c06c95091d436832483e9d0e169b728cf312208812094859781996169683b14c4caa6c16454ba689ae16cc0ec889525abe5baa844d9ef00dbc,
  0x807870cf36c635abad0327580d7b759b61572c5c36b74a565f2728c70bfb75d63e5422421bde29d11f830c87a844873402d9893caae7076d879b56dc2e1546cca2291e960e0b2df20b4142524f7991d23d663ae5459f82b53d37505d19045cbf2adf313315b886c9,
  0x81256f294da459f546327b3b6c2c639b2cc87f1e1da865f00fe2796a42313bf22d074f43a0a271026ce18da63baea8214b639ac854805e9f19fd1841832a42c224619b79ac61a0927fa20fa58f008c4176719dd069725685430308a775c9488e8c042c943028857c,
  0x9f1f9b09617638c40a8c59c738c430811a494f122cd728e450fe175c360f4ea960867fa5308e8b8f26d993d22e903f3a5b393f574ded622e09218fae51578e8090358a088e45ab249183ad552f96a757186a2da1680259e003c0575397ac41359d562ace4c052454,
  0x99c3731e84f97f4f862e1f63657210433845041c701139c54b1229e21505164e978854d16067165778da9fbd2c6164298c732fcc30a71af69a947e4817ce2c2c0aee6d736da8767133916d1385ae593a53ba22939083557155af09583efa285181cd162ea7c395c8,
  0xb23d3eaf26e1945791e517651d6d4c722d2f07bc29cd82f79c383bfe1cc13316a515a722911c72cc9ef704b5403518dc7fa795017e7c3ef6b117ade744c717ed7f1e2daf4e11af1b5960ab040bf59469957801884b6f6a27ada23bea523b49454749840ba89a7b29,
  0x5924476e40bc88c8396945860d0b3d115018a5ff8610397a2f67ab659be03f3d72427ebb02329b9eab43367921b1477a3feb2c8f3d0408eb2bcd8ca4967498dd774e2b8720f1293a59a285962f46ac4340e86d2b40ff956b3309977184386515405f92cb43829ba9,
  0x913e184ca22677940a6b7f3968c15e28a07d66b789503611317d0cd3737980ab0855a08b7bfb77ca0cdf1f20ae5d148a7d990979a04a4e1623731ec796379f927bee44642f90a56d18d013b882513816a94d1cd883d88d053e1e59b2a27355548c3253a99fce8e99]
private def packet5x4CoeffsPage2 : Array ℕ := #[
  0x7351365e2360a1d1210f22111f16310d6f8a031b2a683a9facda057870311fb6320550b1a25680d968404db7257c725f5f3e8b1238054d2d1616904a42b3561c79a320943ca61cd6657e51f0416d75566c1a1bc42f878c3265661efc7b73127e1c660d6dafcd5854,
  0x868a19524b6b052b8128425259499628663b2453aa964fc92aed889b756a401b8ddbac5b91352b3a678aa06328702736596a59783206535a682c658e001d92876b4a701e4b22793646d84157413885647a9015320a277cf595367072085d957159f786ed30bd3599,
  0xc8f3c5d20a67e7a33628f9ab0c52c9d12d12267976e92ab930c53cc4ecf3e6bafe5398a3c7b2c11407e31569f32824ca47fa6a6989c4fa482bb78cd089a4d5b871899054ae5032c791a2422958a7adb451803126f888d6616ca883e0a750b3c15881230a5399986,
  0x62b520ec63f890cfa8dd60cc9b9c0e8554a119077053300892cf9893487130a96e58202904708a3830954b782c318b1c92b42dc97fe5aa7093da35e914ce18529dd5a54588d39eca9b5932047c31996e3d6213ec8c481c8a26172b1f4f7a25122cdd8f8c09da559c,
  0x46731d0a0d310d03700b6c618b6e2c6a76da83f077ea7f1a11fd0b612e0793c8507397089c3a3406723355a079e64573a56e42ba782a49fa17e287d745301edd3f539dc2378a247e6c20112997395a4102a9893aa5ae1fafa55021a99efa5c4362f08a405b7e49f7,
  0xbce594533c0086587c12b512881691f81bc8971196e7405205d377705cf2d6149040ca4793657c22e3a62bc558c818f8de9913a94a8495b3bae44bb3a50a84812179c6b2a73053c63c2969369ef2b39a72579df1e7f44d44413ae482cc812d65cac170fa75d4ea0,
  0x58663e98efc40463a287f769a7c7a5d3a788ddb5c901c1a94fb81562c6c4c46427aadf859e77956981025560cf1706260dca422a86a8dc9ad6b8fcb41275230783190b11c2c82e75a1889dc9bdb6fe6310746b8b04a31171712861aa6a90ddd94c491ab67aa2fd1,
  0x1665a8774dc291f7788ea11e59c1522144e850e80fa87245035684d039cd11599f3b34d083ad11d468e795dd7bbf584567103e4ea16f487eac01803490907a50345449ef8e4238b1adbc0597b02e88268a1e3d0b39a75ab7a6b595601ea03f7c4fb98cb314bf39a9]
private def packet5x4CoeffsPage3 : Array ℕ := #[
  0x5eb3510e267508cb730b40d381eb0d199f0f70c040d0702c46ca19c96f7479a56a937b432f96a08f63c6588f835997468c9f31282b8c75b2704e798d9e0b112e60e22d78293f31e567f44bdd57bc997f9478788788ab2827126e3caa3d5da9ac477ea88aa15f1947,
  0x64eb8f372cec166320b59cb492e1543e8bd959de9fb4204943261afd3a857da89ef948687a1330fb17182d8e4c794a77228263808db20e7634c5807d109634b45b7b96bf83880f3e61b85917726e75ce9ca9957a743284ad67436b4834fa81f4977da12d48203c35,
  0xb25218f89ee7593a0ebe1651142072713d883c1c3d0b3593aa5728d25a96a9d06596563d495960b416da0af587211145250024e4175b2ff099ad80189bd6a7ae4da21a6d8ecc2c9c1f9a87b14e3b24dc10d180b291ae71099daa67bc71a497ac23321d1977467b97,
  0x55434419635a65bb8e087d703f7786cfa81419a74c73337a753a48c592ed68ae7bb124330ddb2b7b4a886d51588d36153ddc8ea2066c43d4087e1a610c1a6b415f57100571477ce39ec84d7d01684d4f25f9ad173a962d30626678a5a91398b67e628da317501a00,
  0x54797ccbab868bfa2c815e73387c8ae17ef106413d4d040700fdaa703d4f0dde973e078167f1007802e94843a7f051c466f691d2542b31f96627981896fa144777da4eb609ee9ae7040d03000c0e59499bce711516f8ab1ba1d406764dae086115ab01a4354c52b2,
  0x4970fa53fa256eeac396c7631c56bc6187d246009469f2d539c02875b778583a7cd809c9bb39ba9655179f49ceb5cba0aa5576a0ffb96cc844836208db59ed367fb0c468d095f598cd0082b880b3b6ea308738d4f0ba33003070dbba42f3736206c96e5ae255a64,
  0x586e543a11ae1368595436d2674021ec6a5f9fc979a23fd29e868429209e5b6c9626621e213b79333815649204f94c4c08b8525646e1a4bc378e97d7730c2d22903d9d6b5df225ef9a0918b017520ce723001c4c84e32d5f017946c3850a7288968e1c0382f11588,
  0x98c663bc273f7629585f272398950ced08874dad902a6ed6119686153f3f45e26b3dad7f626a29561c6536d849cd270349ae7a347da127935a8b9c4497387ad87b94913165ca04a91562598f47814772abb95793531249ff68a4b1754a4e9cf568e48fea7bf66e79]
private def packet5x4CoeffsPage4 : Array ℕ := #[
  0xa816a0933b77352842058ceba86e0a3161cb2fc57d3d7aea74570d8c8f449c813537ad9350dd258b92a55ebfad476abe210d53398e1a1cdb43de2638989a6a5b02bf623a89d92a3b2af068a60d2f5808265d09062f7b6434acf81ad2a22eab3bae1817bd04ee78fd,
  0x57183c3c559c6baa9a4b9db2977e9753359085909ffd1d5d100b9c8e86f65bec5f1c1ac004fa12d638cf1d377856a4f732095774a6b1b1e37e06814d85e630fd952ba10e04bc572a8e289cd997d518f93a9802627fe95bd71100afcc155799f2080784fb7e9a274d,
  0x7b0d5ab1553b363d736a31d9a5bf578d22c7aadd15015d606e476847806f8c3c40cda9586f398ec330cb989a1d8b5117a314384964b233bfa2cb0d16a86a6ac9115685e65b26201341d234bd220c6f698c8d314a329d6b0270862aa01dd0a1de8509167c05e90909,
  0x17678023aa491f876d71322c6493959cabf64d821665304fa4109589a1e21fd8356d0b3a62541dc496bb6a15a4082515a080361e64b9091804dda065947f391a078103921b087069ae9a5c7f054d758568c518fd376e701e03ff47e14df5b24b52b73020a1060802,
  0x291b3ec277179e6f76434d86a017502e6092271494197ae653c1b1de2b0f124b91f64fa05b54025a603b4ae85b4022263e9010bd912e934c593d20da796695412f4952bb00af5f25274f99d919981bd44a37ad59893668b5a7495237a2dc1a8ca3c265995192a6c7,
  0x295328f4a62835e62844542743af1e5f7fe1a97d092c0fca11d7176153405fcf939ca880954d37df71e79da628f76465890a5b9c7808309903bdadc69e144eec9d620309097b3709852d8ac81e00597544fc8a704545823b700f702e581375508a04428b5e844f3d,
  0x6383ab26599d2d6556b026f1740d99df3a7d4ef35199a47d89d906903f56413609853d4c1c56778b654a959c28f361aea8194d0c3c89201b53358a344d6d4e678baa1ada82701cf5965557f03a2c6d6f90c528241f542b1f07a672c3086b55484dfe6cdb9b235414,
  0x1c7ea653461c6a4e80ba6b7f7e7b290d86ad2e6096a67cac65ac36d43b30a51107010d3e15a9a2a19e6c464d55b1693217e501e2a953700d02411d1f750d954321c454b688a55026a5b5908a7cb045b5810188c554c30699643b0ffc6eeaa5440193977289e51bf3]
private def packet5x4CoeffsPage5 : Array ℕ := #[
  0xa6276f4b909d26e3a06388ea5c7c90dc782c15a979b9856ba96d3152a18a8681637e293aa45131aeb072567c2b6124898a061b20137d75bb8dda289821a236493d19186853c7328c51f27a3b1586852e915d39cc03a6253d9efd71f6a23d72e321dc3c2819df660b,
  0xdcaa2ac8eec46ae68814f8a5a7f6105b071a9a093c28d9d5f94a6559a333d755dd40dab837751b1435525d768e97471000638260821a97087e2af7793537fc61dbe2fda2bb051ff18b3902994b5a65c14f2a3445b42a7555b108d2d50a46af47f263dfd5a191529,
  0x80403d8b7d83177366433a278f611f9ca2dbb0301230752d45162a4ea8ae2ec541dfa6f64e1b9558369d5e990f65b200056a2663034e4b9a68fe998716b2708e9cab2b7a91785f4fa6e57ffb81616d474efe25942991a439799d7aa03dec27202c745870125ea105,
  0x68ae4583500be86fbd5ab459a512ca4a9d7797690334b6813495b8acd8557ca0a93363618653e16be98a7ca8bc93b358567c5947e94776370f626c1fcc4915a0938ba1188e43349caf82407ae5b0a2892f037e05d379b9244193092bf7287a4dafa4db2c724490,
  0x3a5305569f277155717f26eaad354b87471a7c8e3d875152a4af6b63891221f2151a6eda0fee47db36ae4b1d25a099049c2ea11c590883ba061742911b028b225f54167131027262519c3a810756780585edae05814402aeb1789b2835a5a45f0223a3ee9251894d,
  0x3912a8155bae3c085bc7247a43af8a4b0f4b68c429c60895062b4b4c2e4722f655d87e109dff3ced82fb2db93b98971393ed90f48acf201252567f344b18380876490ceb347a4df6a59314c3a1319fc81d94a32300e97d4e89580dff8f040e8798a74c0b8d630ffb,
  0xb61795502cc295521cf27de113d6940986c8be59a93341b36934ea58d9126287b40503c8f60351838462be14ec18895578893792b5620a55aac585e438a35ee93ae4f25154f24ed88da7e68018557000e6358df75be8c068a6f4eaf86f367f74ce3665b3fc87526,
  0x96fc8a5a5a7c36d893a37583168c9533774a79e57671aa714432210a97a856e747d87c3591076155aaaf3f5e63bfa96363550dc684c28b59101d682b5cc8b1c72c024fda81b71c340f4c8c293bed3be84aa20052a4c8158b79e647b86e2f31345c7d19c93b4d0f82]
private def packet5x4CoeffsPage6 : Array ℕ := #[
  0x1e6d47036911a930ac61a24d86209bb750bb7170906a7f3871ccb0f75fc730d652dca48942d83aff14431942057f452806530159a5eb2bc4a0061fde3c582eca968a977c5a01a6d593880e5eab56256565a65cb69f47081953d0415f4139a08c1b4f6196a8870326,
  0x9bc7789908e9019993719a63a4743a41017aa104696d25fc0e5d053d52c1626186bd1c120080707f880aac28081a65f82326471d8ed99ac1abb94b022470b0668e7f290405f02b56973ea21eb145066e3cd8af7f3d930a3d7d4686685a5654ea1cd458c513fd38ab,
  0x9fc8835248e38c757cf7246328f94682925796b346bf3fa29b207f563f236435ac4131fd653ba0f0808010e3081669c120dea79e4fe96fcb819477dea8048e50951c3e26a81d3e791c47285ca90b104b2777077941592508aca1ae6f5135939c3ca49aaa970478db,
  0x70f5c6a8af68a2f5fe69b3a6bec4cdf05ab5b00228da41807d3a1c73736919321ed54987cd88ff362ee517e8d943f9067291a8f7d762c6b940311f701cf2ce878f65e0a5e6f663930ff51da953a52d2354129902309aff01632854b628c8a3d7e49b18d91d9500f,
  0xa2c6690a4997598a80041914a9ff4a35a4aa3e6c47c81f1777ba0f8492ad94b57bb285782d1011631b655b91526459fb4c120a4e2ded0adfa17034a99a706edf10fa580d59e72f6a8a6a523844083d7c067009b085b17ddc592199546229213aa254afc022137c5a,
  0x5d0a25d17c3430a927f33a86204f3d7c293c7e72777a6daa9197984f3220082bafdf919a85a37a3524d316be432368f59b55aa7b53a9419a2f14091e704193934caf7d66973164161b5e50826a521b0190986b0c0b28928a32d87ed25dc20f1e08514589388b37f6,
  0x8336a9f730c98fec532595a7a85b3134814365835d3d714e071fae6b2d8c0cb135342f6095497f599b2a93c97dd228c838cda7fb0a23abcc3e7fa2c854f15c1025a774548209843008093cfc094a4163782c149704ba440706409644367b851c4a1e594a009e0882]
private def packet5x4CoeffsPages : Array (Array ℕ) := #[packet5x4CoeffsPage0,packet5x4CoeffsPage1,packet5x4CoeffsPage2,packet5x4CoeffsPage3,packet5x4CoeffsPage4,packet5x4CoeffsPage5,packet5x4CoeffsPage6]
private def packet5x4Coeffs (i : ℕ) : ℕ := ((packet5x4CoeffsPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x4InvPage0 : Array ℕ := #[
  0x1094122e4a3d032250479bd25c4b41c00a114203a19a2dd091a9591e223201fa51e823265d04209e6ff42e059ee9235a7d5ba2b302cd0dc277495d762712266f0c021c4a99c188728c046c7d063847492f9b086699abb13112465a357c773bbb175b14783f3452ba,
  0x6cbd4450b08378414bc25a4d03d7503032ad43515de45ef5445ba5cead5526faaeab41e85651882e9d5d18e538ce4e9b2d27769b01cd76872c6194e4714a29b734e10de40f823dac3b7f74204779a2f396e9655d5f201b932efb3981486ea73c7cdd021e34d70600,
  0x19251309596b530e3f71ac4e542427a9704691a094bc0dbc63daa819817c2479089269679e4f9ccd67180e954e9b154699593307a495686f33f442c70bb53a781e1981d4ad5f45072f6e879632b12b6d3b26adb60ae764cf76c189b8a89b50f54ca51ffe29dc94e1,
  0x9b2b2d5c6790008c6929923e94c055e7013841d767e7a81c618e43d88269b14113026b3a99f255f98e707c5669bf0e1754e696a346b658822f9909387efc351a56f080c76df8016564ac5c6a962e7f984e75af95a18f31cc03ff778e1a4f7abd411b1af2ad4308e4,
  0x22edac7e7e024de840ebb219539c3185150ea6c7914b117272718eaa095e2f117940605497b378144be58919a2005e8b38665e2024c22e3e46aa7d8c91bf58ad8c900f95516329273e512ad1773510207a43921a81cc5deb004821df8e3037641ef2414957a61fc5,
  0x214a36b905c615410958034805d7797317e53e4d818c449999a5a9ea4f0f8395912c0abf676e846d132b0dcb41a76a704a8156037b158bf189bd9f593a97b21d13e64c9337b194bd3e1680ab7ff293252d66b18caf08314723023b8ea63b21b6a90a763bad320b78,
  0x7448907f3096a706601d48f483aa0088a11e54e82197a5f6149c186397f37ae46b5580482f665aa335a3ad1142f773703495ace03cc8656b05d51873458d575f87871b338d8f2a2fa01e8dfe0d0b7554a1e947af2ad63f1d57e275d32813a4596d216fd81bb2a4cf,
  0xb06465d20946ab7c538e22b146994fb31a37395b1bf78c4176f502e0117f49499bfca34e913d56670f3637746cc04dcd1f2c537d31e19d6d89ce16e1815f8a9905502ef93dc555133fec3f6f96058e2164dea04db1b37a85aac44d4355f00b58a9851a3642212f85]
private def packet5x4InvPage1 : Array ℕ := #[
  0x22f392bc3f0b863e2b8192d9a48346db1d76338c9410387a230e76a754d5623d2d85217698ac0ae22e7356de8dae95ef0fa0697f48840dd18cac73f582c08f7d6b885176716a42ed78ea088b7a1536e720d1a0c9688c808e4a853d52569512387a1a61986110720d,
  0x700ba1d87ffe1132687a58970a8f74d41179434303ec7dc2ac2581f98fb853091aaf149e92d20c45ac5599f494613bdc3c1228a5a83f4c16a9a87a858e312d1f0b8a29bb7320242e1a15aa3a38bf88df8c9840397b96770662ca715b7e6c944b1a9567da0eb522ae,
  0x110687086a1289ad24e86a4a256c608049eb87f5805a8ea591f17a499cec2ce383615d464afd80b8aeb9a76b0e136b7e6e3b830a145494741d1d47243ac18b197f575b38390e9f528d9e6f35020263ea17e3881c6cf31a73805b772455d240c6a16733bd27656418,
  0x93ab2cde5d012c4916ba6e276adf3fde99ee58c80acba9f3020c87316feb9e3279bd57922304980987c67c3f14c9a0562eb343483a18ae246342af3996052f60a322046a6ae22dea6b4975557bdc6ea26faa950c3ff71f1b8c310b2b9c05770b4ea302b714f23cff,
  0x59150f1c41d18cd9566e19965d894b4506df20c97a915282a7a48a147df2365f7cb68fdd5c5a1028a7946f134e2320cf5de87ac4803e94f1813a76ed8725497d093fa186abae6fb227b8216031b4967470b0506d1af27d9a96b9799c55c44ea63d416b5b3d2266e7,
  0x7681952819bca75b13381c128fa25e175e229897849f0b923ecd51cb01836c6aa4f13c6a37fb3f79932c65cc83f696d687fc15525e16116659e001fba29b7d39741e18a0b08d89517e5336fe65f2068893b29b1a86a7aeb743219f1082dd994569546f6c3bd43d9b,
  0x4e9e2096ab33828e5082869710bd02c22f94446d572c4f1c2679b1c3aabcaacc63e74e8a1d5fa1469b998fff82f34fdb6c0563990273a71e88490adca15a5832aebf6e6e27e9a5e681785a0cb1b862579e9b817010a575497fc8991422637c602585244a5dc075cd,
  0x7a86188a203e5fb92b2466566b6b2436654d3a8f5aed1cfc4624250d90bb23793a753d4b810fa6e26d2302324ec60ab280dd5c6a9c7a58c707fc4e861ffc14f67275939d7e5e4db11fdc10cb0d5360fd24b0666162a89c4807e78a7a4f6c8014a29aabe231ca22ef]
private def packet5x4InvPage2 : Array ℕ := #[
  0xa4526f15958c91774dc517cf5108ae3d14af7a085de256696b989294b25c78aa109e19ba5c4b9e12a2f40bc36a609be7851816a68d37387574d40916202b571f90d763b854755d6d1a96737251364cfea9b1038e303d0c58a7203e1e94311b96389b136369618de7,
  0x3914964f7a3743a266c91eab8d2d43d0055224bd2c8013fd66332b77127a1b542627972210397a362c5d67a45314799e27fb75dd037e191d4d5c3fcf5b2c2a2688875b3e271c95db3fbd7a92837714e97395a9b64e1170de95e8738226fe163b9adc9050000555c9,
  0x5ac7451058499a304a6c3dbb99799df738df8ae9838e1c943fc5347d17a79e453eeea889435b341500a826328dc5a5948c3a1406aac805875a8a952a51f220372c49224c64c27771a0889af9796665d4531b10b91c2b6ed77ce99a38273464b206c05e9c32ce654a,
  0x36d18a649d20b25caec87b764aba35d47f4b3a5d8a7d4c84067a78025c45573761535e167d703b37197d23388d7147f988df70bc707308b03b3b86bd54a5508136eba72a9c9115b87cf10a1013cf8e6a89329c798be14a1577a663b45d3eb22f30a3a458985f1243,
  0x2d7b50f3ab409cc191e26e3b96c6b21d26a636043d1d7228410151cdad158374429b17944c1708dc3c6a3ecb70e58e0920a15a9b1fc5442523de99dd55b8131635ec5c7f7a110784afb561566a4d695401c99efa8669313b3c76100694936e8070b27a9ca4e55e8d,
  0x9210a56b01276e1d5f3d323158463e94799b3a6f68786e465097759513cb272359b57aee156963593006259407d09be40d5c4b9f07ec007306d754212e87433397d7a68676c5397321d099317e887d8b7a1d3a0c0d8ba9417a3967287c3d90833f0d450f49692e31,
  0x35ca1e115e8d303cac000bc63bec2f50a574075c1768af5e3244431944f88cf062fe6ecc958242081eee721b180175e94bbf9f32a41fa39d6165277a504b787047e804be74cc2281638402fb01412ca78cc00c4d746c94a026ca32133d1ba29f62ca00f1574a70b5,
  0xaa866cb27b2a187e5e4127dc1c15467723c5ae0f90491fba9d2e893c2ada756d7cd79b692fa32d6527d17872579190fda21f9df343b392b871a10acb887a48e1516a70ec89724c9d42f59a7c35bc4e44ac5e070ea9e6711cb0760cbb04495a3e16459fb425f12cdc]
private def packet5x4InvPage3 : Array ℕ := #[
  0x24044697624e254381c482869c446e0200938e084309913223b144b622955068afbb3e0661fa3661289526191f67a54602ab83f48cbc5674871395d245d422f7a5871600584403ea73b740fe5187a88230ba1f993d2913f7576940c366bc40b3389500f794093496,
  0x7101558927bc158e7f5053a81cec2d0d9e2f01b501d501a3ae517e1646e9a002245b1b5a46f874cb722055d32bf0a1150a8e9c37a3bc9dd147f81671495361b94daa126851654db64f9a375626920fcf662e15123dfa0db99d7f248f3f867a199ced2e0d5d110fb1,
  0x44599f9b5842611bacb04bb69f8c5cfc13f503d78b2686601b7f32b81d871a473a3e4c2230be61553b0009026dcb5d2488375996ace585745f716671955247c457a215678dab4516a5ad86d67dae2e4e141c556880500e573f5e00a7343191191a02a73585e89bc0,
  0xa4137f2f8f032b29a34232065b65176485dc644aa486583a58289371087f9ef14c792366627c25ff2e647e1b1e239ce708dd137d98a56168ad9baeeb45849d0508804b1198ad8f7a310a4747834171b2a0b43caa60ab9edf602678f212231537982b89403083b139,
  0x323f714fa2627321a7f547d4486d2b8688455eb55a37709d894511cd593da36996b39da143ef1a1323287676864d2c68527978773686736909d383428be1047f64602351912a42609d603b2971b442622cf34251a48d769ea9261b5b57c8946599b2329c0df14be0,
  0x51764c4c6898a1dc542950621e61806f866f9e42af4f07a89ba3108f27257981471b85a94f970b78818c63d62aea3f5f4ee18aae5a4797f89db083788b808b0a3045777009e91eba306352c28cd92688253519e31c742c976e41059428da08293a255ecb3c035986,
  0xb13297d35e5c6af39c2c1c5f4572abcd033671a531cba4f2588a78a82bf158851d42019ca5bf66c466d89c6f49392eff8af0965f041b67c1b02a6dd59172805db1eb6cc0a93898203b36081c9032005983854ef57a132d1b471e5f6e18881a4e460476af13d98352,
  0x19709b2972d7856496a869df825723101a3100a47ea71823864683668a06937e09d65a3928fe3ecc72d84aa8512860ea67612b41569856410839845baae08b0668c20c384f819fe9a9659e7360ce2143ab911b98306463026de698fe28ff23ca4aa8abeb393416e4]
private def packet5x4InvPage4 : Array ℕ := #[
  0x9b590e89692086144d0260566be6050a3b263d917624a83821783aa160ec22101aba391d530119ba6c5e0513799a1ccf549b174b810402505578ad7c450e662779c33ae155402f9274418f324b0882372acea15a1eed43a6a1fc6209b0ab0d33a66763b68678a435,
  0x9d6970ce11bf944e86031ebf69152fe51c754f3cab7f1d5e547d7eb9648ab084090480f15e3597b15bd6a0b17783a4582549304588d6a515320289347c5030e62339a95e008b5e1707639f3a9dba56d35e6e89f070379ecc783c9f6c2e7d090041c98413592a4d26,
  0xa1fe5fa2557d99351f474cdaa20fadc35e1c2141165e96c5055258ac99290071878f89aa7a07492116339a1c983c3e0a4a863bf422d42e8e0ddd81027347107aa994a7341453228e0639338c4dbc987e844d1f7706ba85312d5aab8bb140ac7216e1979c595f1143,
  0x515da2449dc6a8956b13762b38f3ab861d4f026f4ed53c2e324e8a09149883a6619c0fc3abc6b0f33e2811d6496720aead628b9b64c30bfe60ce70edacd4077c39a80de906c97befb104482738fa93f19f5a0facae254216780637ec41c268d66f0298b506f00b9c,
  0x6b8a6e36101b39cea1bc60b83c865cc6405a929f3b309bc4ade9116908558fc23ed15f27906676ca34bca4db2532680026d9ac9203189c168faca2cb99fd98088c204d0c64852c01a45d76262c9e8ff20ed1083925793be77811958a2cf6102a091c950117b16e1a,
  0x55ad0d604373a9f30a16736d6ddd836b045c4253a3bfa5b006ca6e315bbc373e53018d4b60ab235c510e9df68d434a38a552527b603163fa2b833227aa7b7598020a43b83cc262fb83973c1b4bf2380e07bf8aeb5dbe7b227b4b4bdc499338918fa6af530ea640df,
  0x719d0fb780d353317a5181fd45b74eb39f3806f8561d5498226a9858a6c64cfc4d524dce6ed860e66cc242bda6fe10d292852f4c232137918bd712d054273b5c74ed445a32fb8ab90ad4adc61b1d427960b374ab7b75698e29e27280ad4734f67fec8299af32a1c5,
  0x1f1667000ee1144d923eae03164d749b47fb34fe2667ace43593a4d0671b387d89c811986fa421c4079144851b1fa2ad8efb1252191d6b958df58cb08aec56ac889daa6136809c3740caa6f5272181459ecf7c4ba7ed264335799676202686ad4e40a0f568ad9299]
private def packet5x4InvPage5 : Array ℕ := #[
  0x820237a447a2802980128de3331d264568fc3a4a6ba683a81cf0b0c3a1d661b100bf2b100195a26a14370fca0a822af73d100e525ca8817267dc7de97c3e46cb3ba79468458f470796ee2ce8a50233666f3459129a7f91fa789400765b6b25e319652227a3b3061a,
  0x66428a67a0bd73df8f6c965766039bf225885b256d5f0ab8a0bd3a0f210082c976eb1b941e9163b066a763c33f833a82a2687e8d29556557963b19e872f29f8b16cc8c5c863623823da910a47b255fd0107344e755e51cf0a6d80f337368ad86a6a884cb27f6511b,
  0x977ba1a921b20ad51f525b1483f917a957c39c522e566289a56621d9a55a122d5a2d27d49bd93d67611e04e0182168738daf7301567869627aa55c37697677ce21ea118ea7a18609b0214a95075f095b18a74fe3a74a2b720b49a683870357719e3a985204972bf1,
  0x232e4c728461159f0daf5ac733efa2531c2caa2e0f708d8f0f6e436197fe56d260bd89469df300595c6610b5285c25824f889fada8b68887a3115c0a4a930b4d385a0940373901fd5ca467ce207b461b07c1a89253abab6c72dc661c35027e1a89182523022398b7,
  0x817997b63421925062d13ffc54d02252743f38c964d87da5981f5a101be845416140a301049185d8534c06647603791b399157f5a33496d16c425ee597af5eb712908c580a2903d745784af64895859c532233597840aa517dea2b3c45602b8e20f858336e951d72,
  0x3e2841581c72a7e003254422b1b2860b6c8b34ea33ac532590d949e8695a633252194c4675883ddc4c329d2a9f707c60a343664531f443327c114fb23ca01209696c678c4ef156eb8b197ce6959b6053147baeb90ecea67f815aa80c64a5aab144c21c0d361f983e,
  0x3e452412a613411227a415c865de0d5ab0bc8185524a5809582b013b5891ab447226901398f5866a358e44bc5f1b9ee7083e4d7206871a5fb19528fa52a22ce212d547419170a1b76056497b2b1aabd70562a87781b7510694181b1944e94caba190751552715c28,
  0x2bb5495452998aeb2633761f62ff8c8f48e14a1c42cba362a3d9803799bc3681009c7197160a5c885014731a22434a624859584380b75fb210ed794d68121b0b16d21b6176688b0598e22a51a2305fdc9ef47a237a0f5eebae5e8ca16d441a6dac636d028df0095a]
private def packet5x4InvPage6 : Array ℕ := #[
  0x2503284d3de5596f3fe7aa086b0633fe3a0089afa8550bac9bd885d871962c2d975f69ee8a596dba19da687d7abb5afe345293704d331401969daca697589b3d6c363779adad32b0058b74615586370d7247362d567f0480807f7ae1411b4ba95905978a2f710b42,
  0x2c077092846f35d019e39f3956e832e9527935a69e242d5335ab2faa1e87307b3f1a87eb3cba77bd0b7611295fea5e6d65e993d66ca3378b90f03ad3a3194431251aa50c0d4408f979d5504c2b76916201db71817af1505594e58f1b9c4f54250547a81955210f0f,
  0x60e481622d9c72a44dc2951317036d191b943be390ef6762a36288077bbc87f3a828214f9278556c1e940cfa2ce6124c1bfe0b62699021bc76b5106242f4a9e50ef2369a249b7d07895873a36d84681a4fce618924b87f2631b2a2b25962031044d884604676710a,
  0x40b4a32e016f51a6885266b634824b78185a117a64a207d964a800219ba60c7c21792d68a6411b0320630b0ea60532c37f967bd93837341b8c2a72a963605aed3f723c7e4ec5962a5d8148f24b5824e003d67d4d51051489a127223f91c294456107309456e9588c]
private def packet5x4InvPages : Array (Array ℕ) := #[packet5x4InvPage0,packet5x4InvPage1,packet5x4InvPage2,packet5x4InvPage3,packet5x4InvPage4,packet5x4InvPage5,packet5x4InvPage6]
private def packet5x4Inv (i : ℕ) : ℕ := ((packet5x4InvPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet5x4 : Packet data 5 4 where
  shareDepth := 2
  quotientDepth := 6
  phases := fun i => packPowers (nodeAt i) 4 (data.inversePower (200*data.colors i))
  weights := fun _ => 0x1000100010001
  rawRows := packet5x4Coeffs
  quotientRows := packet5x4Coeffs
  leftRows := packet5x4Inv
private def packet5x4SAt (index : ℕ) : Prop := packet5x4.sharedWide index=encode data.radix 52 (data.scalarRow 200 index)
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
private theorem packet5x4SFrom480 : RowRange packet5x4SAt 480 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom504 : RowRange packet5x4SAt 504 24 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4SFrom528 : RowRange packet5x4SAt 528 3 := by
  unfold RowRange packet5x4SAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4S (i : Fin 531) : packet5x4.sharedWide i.val=encode data.radix 52 (data.scalarRow 200 i.val) := by
  simpa only [packet5x4SAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4SFrom0 packet5x4SFrom24) (rowRange_append packet5x4SFrom48 packet5x4SFrom72)) (rowRange_append (rowRange_append packet5x4SFrom96 packet5x4SFrom120) (rowRange_append packet5x4SFrom144 packet5x4SFrom168))) (rowRange_append (rowRange_append (rowRange_append packet5x4SFrom192 packet5x4SFrom216) (rowRange_append packet5x4SFrom240 packet5x4SFrom264)) (rowRange_append (rowRange_append packet5x4SFrom288 packet5x4SFrom312) (rowRange_append packet5x4SFrom336 packet5x4SFrom360)))) (rowRange_append (rowRange_append (rowRange_append packet5x4SFrom384 packet5x4SFrom408) (rowRange_append packet5x4SFrom432 packet5x4SFrom456)) (rowRange_append (rowRange_append packet5x4SFrom480 packet5x4SFrom504) packet5x4SFrom528))) i)
private def packet5x4QAt (index : ℕ) : Prop := packet5x4.quotientWide index=encode data.radix 52 (packet5x4.quotientAt index)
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
private theorem packet5x4QFrom48 : RowRange packet5x4QAt 48 7 := by
  unfold RowRange packet5x4QAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4Q (i : Fin 55) : packet5x4.quotientWide i.val=encode data.radix 52 (packet5x4.quotientAt i.val) := by
  simpa only [packet5x4QAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet5x4QFrom0 packet5x4QFrom12) (rowRange_append packet5x4QFrom24 packet5x4QFrom36)) packet5x4QFrom48) i)
private def packet5x4RAt (index : ℕ) : Prop := rowOK data.radix 45691 531 52 (Packet.scaledAt data index) packet5x4.sharedWide (data.digit (packet5x4.rawRows index))=true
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
private theorem packet5x4RFrom48 : RowRange packet5x4RAt 48 6 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4RFrom54 : RowRange packet5x4RAt 54 1 := by
  unfold RowRange packet5x4RAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4R (i : Fin 55) : rowOK data.radix 45691 531 52 (Packet.scaledAt data i.val) packet5x4.sharedWide (data.digit (packet5x4.rawRows i.val))=true := by
  simpa only [packet5x4RAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4RFrom0 packet5x4RFrom6) (rowRange_append packet5x4RFrom12 packet5x4RFrom18)) (rowRange_append (rowRange_append packet5x4RFrom24 packet5x4RFrom30) (rowRange_append packet5x4RFrom36 packet5x4RFrom42))) (rowRange_append packet5x4RFrom48 packet5x4RFrom54)) i)
private def packet5x4IAt (index : ℕ) : Prop := rowOK data.radix 45691 55 52 (data.digit (packet5x4.leftRows index)) packet5x4.quotientWide (oneAt index)=true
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
private theorem packet5x4IFrom36 : RowRange packet5x4IAt 36 12 := by
  unfold RowRange packet5x4IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4IFrom48 : RowRange packet5x4IAt 48 4 := by
  unfold RowRange packet5x4IAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet5x4I (i : Fin 52) : rowOK data.radix 45691 55 52 (data.digit (packet5x4.leftRows i.val)) packet5x4.quotientWide (oneAt i.val)=true := by
  simpa only [packet5x4IAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet5x4IFrom0 packet5x4IFrom12) (rowRange_append packet5x4IFrom24 packet5x4IFrom36)) packet5x4IFrom48) i)
private theorem packet5x4Good : packet5x4.Good := ⟨by decide +kernel,packet5x4S,packet5x4Q,packet5x4R,packet5x4I⟩
theorem rank_from_chart (chart : Chart 45691 10 510 4569 13 531)
    (colors : ∀ d,data.color d=(colour (r:=4569) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,510,4457] 4569 := by
  have W2x1 := chart.marked_light data packet2x1 colors normals (33442 : ZMod 45691) rootChecks.2 rootChecks.1 light ordinaryInjective packet2x1Good (by decide)
  have W5x4 := chart.marked_light data packet5x4 colors normals (33442 : ZMod 45691) rootChecks.2 rootChecks.1 light ordinaryInjective packet5x4Good (by decide)
  let mark (i : Fin 23) := if i.val<1 then 81 else 204
  let width (i : Fin 23) := if i.val<1 then 79 else 199
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i <;> first | exact W2x1 | exact W5x4
end B510Numbers

end

section

namespace B510Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 45691) := ⟨by norm_num⟩
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xa3b008007006005004003002001000
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x23a11c78df46d63591a38cd464631117f8bb45b62c915b8a94526281137897449623911388544061f10ef87343761a90cb86142e61610a784f425611908383d41c60d105f82b413608903b81940a60410178074015ff8ff47f5bf89fb2fd07e3bef9f6afac7d1be69f22f887bfbdd9edaf647adbd49e92f4079bbcb9e4af1d78a3c2de04ef97783b9ddbced57663b0dd74eb17543a7dd2ce8d74239edce4e69730395dc9ce4571e38cdc54e2170c383dc0cdfd6fa37adbc4dd96e8371db7cdb56d6368db34d916c435fdaecd6d6b2356daa4d496a0b4e1a5ed2668eb451a16d0267cb3c59d0cdf66b333598acbc659b2a9942c98647b2198fcc75636318d8b4c51624310186ec2e612b071826c0a600afe17debe65eeaf51796bc25dcaec174eb9e5caae31706b7a5b8ada56c0b575a72d15678b335952c85630b0f5832bf55e8aeb5712b655a0ac755f2ad5558aa354d2a45510a7f53b29b54c8a5b5292925480a375172895438a1350528053f09ef4f327753a89cb4e126e53609a74cf26553189844bda5c92d29604aba53928a93c499a4a9242918487a4191fc8f5476238d1b48d146422fd16c8ad452a27112688a440a1e10de86642ea15109684341d20c505282040ba03900a7fc3f99fa8fc27d83e79f18f7a7b43d59e88f327903c39df8eea76c3b19d68ea274839f9cd8e5a72438d9c48e1270037b9bb8dca6dc36a1b2cd846b93581a9cd3c6953461a0ccf4671334197ccac64d32218ecc64629310185cc1c6052fe17ccbd45e12ec173cb8c5bd2da16acb445992c8161cafc5752b6158cab45512a414fca6c52d292146ca2450928013dc9dc4e526e134c9964c225c92c495049f24b123890a47c23991a88c2458227911887a43421590888324102038ffc7ec3ed1f20f6c7a43c91e00edc75c3a51ce0e4c7143811bc0dbc6cc35d1aa8d3068633a1988ca063e3161868c105f62f21748b805ae2ce1628af05662aa1508a6051e28613e89d04d626212c894048e23e11a88b044621a10888204001f70f707943b81d30e507043701af0d3067432818b0c105e42e01670af055429814309d04c425011f08b04342080fb07903a41c00d706703141780b3055028413008f04301f40ea06c03181680a204801f80d805a02400d8048012000
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x11ed7f7b7c57e69f53fb97e47f61fd8f63fb9be0bf24fa1fd8bf03fa0fe47adfdadef5f8a7ccfea5f71fc87ee3d4fec6f72fc13e47f42fb0fe03f51e97f5b7b57de9f13f997d47ee1f98f43fa9bd8bee4f81fc8be83f60fc479dfd2deb5f6a7bcfe25f31fa87de3ccfe86f52fb13dc7f02f90fd03ed1e57f3b7a57d69ed3f797c47e61f58f23f99bd0bea4f61fb8be03f20fa478dfcade75f4a7acfda5ef1f887ce3c4fe46f32fa13d47ec2f70fc03e51e17f1b7957ce9e93f597b47de1f18f03f89bc8be64f41fa8bd83ee0f8477dfc2de35f2a79cfd25eb1f687be3bcfe06f12f913cc7e82f50fb03dd1dd7efb7857c69e53f397a47d61ed8ee3f79bc0be24f21f98bd03ea0f6476dfbaddf5f0a78cfca5e71f487ae3b4fdc6ef2f813c47e42f30fa03d51d97edb7757be9e13f197947ce1e98ec3f69bb8bde4f01f88bc83e60f4475dfb2ddb5eea77cfc25e31f2879e3acfd86ed2f713bc7e02f10f903cd1d57ebb7657b69dd3ef97847c61e58ea3f59bb0bda4ee1f78bc03e20f2474dfaadd75eca76cfba5df1f0878e3a4fd46eb2f613b47dc2ef0f803c51d17e9b7557ae9d93ed97747be1e18e83f49ba8bd64ec1f68bb83de0f0473dfa2dd35eaa75cfb25db1ee877e39cfd06e92f513ac7d82ed0f703bd1cd7e7b7457a69d53eb97647b61dd8e63f39ba0bd24ea1f58bb03da0ee472df9adcf5e8a74cfaa5d71ec876e394fcc6e72f413a47d42eb0f603b51c97e5b73579e9d13e997547ae1d98e43f29b98bce4e81f48ba83d60ec471df92dcb5e6a73cfa25d31ea875e38cfc86e52f3139c7d02e90f503ad1c57e3b7257969cd3e797447a61d58e23f19b90bca4e61f38ba03d20ea470df8adc75e4a72cf9a5cf1e8874e384fc46e32f213947cc2e70f403a51c17e1b71578e9c93e5973479e1d18e03f09b88bc64e41f28b983ce0e846fdf82dc35e2a71cf925cb1e6873e37cfc06e12f1138c7c82e50f3039d1bd7dfb7057869c53e397247961cd8de3ef9b80bc24e21f18b903ca0e646edf7adbf5e0a70cf8a5c71e4872e374fbc6df2f013847c42e30f203951b97ddb6f577e9c13e1971478e1c97dd36f177c9c03e1171078c1c88dbbee5b76bbd4df9f04b863c50e3c6d9f70dba5de26f8f805c21e2071a36afb76dcaeed37a7bf2e08f0c38b1b47db36e17749bc3df17007841c48d9bed5b6ebb94dd9ef4b7e3c10e1c6c9f68db65dc26e8f785be1e0070a362fb36daaedd3727bb2de8efc3831b07d936d176c9b83dd16f077c1c08d7bec5b66bb54db9ee4b763bd0dfc6b9f60db25da26d8f705ba1de06fa35afaf6d8aecd36a7b72dc8eec37b1ac7d736c17649b43db16e07741bc8d5beb5b5ebb14d99ed4b6e3b90ddc6a9f58dae5d826c8f685b61dc06ea352fab6d6aebd3627b32da8edc3731a87d536b175c9b03d916d076c1b88d3bea5b56bad4d79ec4b663b50dbc699f50daa5d626b8f605b21da06da34afa76d4aead35a7af2d88ecc36b1a47d336a17549ac3d716c07641b48d1be95b4eba94d59eb4b5e3b10d9c689f48da65d426a8f585ae1d806ca342fa36d2ae9d3527ab2d68ebc362fa26d22e993507aa2d60eb836119f7d0b68d74a9a73d496ac75a1af8cf3e81b44ba44d31ea0b543ac0d74675f3eda15d1a694f4e5a91d586b6338f9e6d02e893487a62d40ea835919b7ceb67d7429a33d2969c7521ab8cd3e71b3cba04d11e90b4c3a80d54665f36d9d5cfa684f465a51d386a6330f9a6ce2e793407a22d20e983511977ccb66d73a99f3d0968c74a1a78cb3e61b34b9c4cf1e80b443a40d34655f2ed995cda674f3e5a11d18696328f966cc2e6933879e2d00e883491937cab65d73299b3ce967c7421a38c93e51b2cb984cd1e70b3c3a00d14645f26d955cba664f3659d1cf8686320f926ca2e5933079a2ce0e7834118f7c8b64d72a9973cc966c73a19f8c73e41b24b944cb1e60b3439c0cf4635f1ed915c9a654f2e5991cd8676318f8e6c82e493287962cc0e6833918b7c6b63d7229933ca965c73219b8c53e31b1cb904c91e50b2c3980cd4625f16d8d5c7a644f265951cb8666310f8a6c62e393207922ca0e583311877c4b62d71a98f3c8964c72a1978c33e21b14b8c4c71e40b243940cb4615f0ed895c5a634f1e5911c98656308f866c42e2931878e2c80e483291837c2b61d71298b3c6963c7221938c13e11b0cb884c51e30b1c3900c94605f06d855c3a624f1658d1c78646300f826c22e1931078a2c60e3832117f7c0b60d70a9873c4962c71a18f8bf3e01b04b844c31e20b1438c0c745f5efed815c1a614f0e5891c586362f8f7e6c02e093087862c40e2831917b7beb5fd7029833c2961c71218b8bd3df1afcb804c11e10b0c3880c545e5ef6d7d5bfa604f065851c386262f0f7a6be2df93007822c20e183111777bcb5ed6fa97f3c0960c70a1878bb3de1af4b7c4bf1e00b043840c345d5eeed795bda5f4efe5811c186162e8f766bc2de92f877e2c00e083091737bab5dd6f297b3be95fc7021838b93dd1aecb784bd1df0afc3800c145c5ee6d755bba5e4ef657d1bf86062e0f726ba2dd92f077a2be0df830116f7b8b5cd6ea9773bc95ec6fa17f8b73dc1ae4b744bb1de0af437c0bf45b5eded715b9a5d4eee5791bd85f62d8f6e6b82dc92e87762bc0de82f8f6d6b7adc52e67752bb8de42f716a7b635b96e09723ba15d86f017a8b4bdadadab6f4b89dccaea3770bcc5a1ed4d6c5b725c0ee45741bb05e22cef696b5adb52de7712b98dd42ef1667b435a96d896e3b815c86e81768b2bd9dad2b6b4b69dbcae23730bac591eccd685b525b0edc5701b905d22c6f656b3ada52d676d2b78dc42e6f646b32da12d476c2b70dc02e51617b1b5956ce9693b595b46de1718b03d89ac8b664b41da8ad836e0b8457dec2d635b2a59ced256b1b685be2bcf606b12d912cc7682b50db02dcf5f6b0ad8d2ca7672b48dac2db15c7af35816c49643b315a06d416c8adbd75abeb614b19d94ace3690b5c569eb8d5e5b02588ec85661b405aa2b2f5b6aead7d2c27632b28d9c2d31587ad35716bc9603b115906cc1688abbd65ab6b5d4af9d84ac63650b3c559eb0d5a5ae2578ec05621b20599eaed595ada574ebe5611b185962a8f566ac2d692b875e2b00d882c91537aab55d6b295b3ae957c6c21638a93d51aacb584ad1d70abc3600b14545ea6d555aba564eb655d1af85862a0f526aa2d592b075a2ae0d782c114f7a8b54d6aa9573ac956c6ba15f7a835496a89563ac15686b815e8a6bd3daa2b534aa9d5cab235b0aec531e9cd505a92550eac5581ad0572296f4d6a7ad452a67552ab8d642b714a7a635396a09523aa15586b015a8a4bd2da9ab4f4a89d4caaa3570acc521e94d4c5a72540ea45541ab056228ef496a5ad3529e7512a98d542af1467a4352969894e3a815486a81568a2bd1da92b4b4a69d3caa23530aac511e8cd485a52530e9c5501a90552286f456a3ad2529674d2a78d442a71427a2351969094a3a615386a01528a0bd0da8ab474a49d2ca9a34f0a8c501e84d445a32520e9454c1a7054227ef416a1ad1528e7492a58d3429f13e7a035096889463a4152869814e89ebcfda82b434a29d1ca9234b0a6c4f1e7cd405a12510e8c5481a50532276f3d69fad052867452a38d2429713a79e34f96809423a2151869014a89cbceda7ab3f4a09d0ca8a3470a4c4e1e74d3c59f2500e845441a3052226ef3969dacf527e7412a18d1428ef3869d2cf127c7402a10d1028d13579bb4e567693d39f950468614589a3cd9a70b3a49e1cf8a803420a244cde6ad3759ca4ece7a53f1a0850e264f3469b2ce127473c29f0d00285131799b4d566e93939d94f467e1418983cc9a68b3649c1ce8a7833e0a044bde62d3359aa4dce7253b19e84fe25cf306992cd126c73829d0cf027d12d797b4c566693539b94e467613d8963cb9a60b3249a1cd8a7033a09e44ade5ad2f598a4cce6a53719c84ee254f2c6972cc126473429b0ce0275129795b4b565e93139994d466e1398943ca9a58b2e4981cc8a6833609c449de52d2b596a4bce6253319a84de24cf286952cb125c7302990cd026d125793b4a565692d39794c46661358923c99a50b2a4961cb8a6033209a448de4ad27594a4ace5a52f19884ce244f246932ca125472c2970cc0265121791b49564e92939594b465e1318903c89a48b264941ca8a5832e098447de42d23592a49ce5252b19684be23cf206912c9124c7282950cb025d11d78fb48564692539394a465612d88e3c79a40b224921c98a5032a096446de3ad1f590a48ce4a52719484ae234f1c68f2c812447242930ca025511978db47563e921391949464e12988c3c69a38b1e4901c88a48326094445de32d1b58ea47ce42523192849e22cf1868d2c7123c7202910c9024d11578bb46563691d38f948464612588a3c59a30b1a48e1c78a40322092444de2ad1758ca46ce3a51f190848e224f1468b2c6123471c28f0c80245111789b45562e91938d947463e1218883c49a28b1648c1c68a3831e090443de22d1358aa45ce3251b18e847e21cf106892c5122c71828d0c7023d10d787b44562691538b946463611d8863c39a20b1248a1c58a3031a08e442de1ad0f588a44ce2a51718c846e214f0c6872c4122471428b0c60235109785b43561e911389945462e1198843c29a18b0e4881c48a2831608c441de12d0b586a43ce2251318a845e20cf086852c3121c7102890c5022d105783b42561690d38794446261158823c19a10b0a4861c38a2031208a440de0ad07584a42ce1a50f188844e204f046832c2121470c2870c40225101781b41560e909385943461e111781341160c908385143061c11087fbc05a06b054839c24a1630d087c3f9e00d025822418e1050a186043a1faeff680ac0d20a7072848c2c21b0fc77f3401604904383142061410c87dbbf59feb014819c14a0e309085c3e9df8cfe5802408e08506184042a1f2efb67eabfd2027032828c1c2130f877d33f15fc900381141060c10887bbbe59f6afd47f9c04a06305083c3d9df0cfa57e23f8e00502182041a1eaef767cabed1fa6ff2808c0c20b0f477b33e15f48fc37f1400604104879bbd59eeaf947d9bf49fe301081c3c9de8cf657c23e8df84fe1800409de6cf557ba3e4df64fd17f84061e0ef267a2bd91f06fa27e0bf82010ef778b3cd5ea8f737c93ec5fa0ff8773bc19e4af447b1be09f42fc07f43b5ddecf1579a3d4dee4f917d83f61d8eee6782bc91e86f627c0be81f90eb776b3bd5e28f337a93dc5f20fb8753bb19dcaf04791bd09ec2f807d43a5dd6ced577a3c4de64f517b83e61d0eea6762bb91e06f227a0bd81f0ee9675abb51de6f12798bd41ef0e677433a95d88ee37813c85e80f6872bb9d9d2aeb4769bbc9e22f307ac391dccce857523b0ddc4f017903d21c6ee5673aba51d66ed2778bc41e70e277233995d08ea37613b85e00f2870bb8d9caae74749bac9da2ef078c381dc4ce457323a0dd44ec17703c21beee1671ab951ce6e92758bb41df0de77033895c88e637413a85d80ee86ebb7d9c2ae34729b9c9d22eb076bb799c0ae24721b989d02ea076436ddbacdf570a38cdca4e717483ae1b4edc66f2b811c46e42730ba01d4edb66eab7d1c26e32728b9c1d30d876d33715bc8e037113905cc0e886bbb659b6add46f9b849c62e5073c359db0cda56e2378dc04e2172039a1aaed766cab6d1ba6df2708b8c1cb0d476b33615b48dc36f13805c40e4869bb559aead946d9b749be2e1071c349da8cd656c2368db84de170038a1a2ed366aab5d1b26db26e8b7c1c30d076933515ac8d836d13705bc0e0867bb459a6ad546b9b649b62dd06fc339da0cd256a2358db04da16e037a19aecf668ab4d1aa6d726c8b6c1bb0cc76733415a48d436b13605b40dc865bb3599ead14699b549ae2d906dc329d98cce5682348da84d616c036a192ecb666ab3d1a26d326a8b5c1b30c8765333159c8d036913505ac0d8863bb25996acd4679b449a62d506bc319d90cca5662338da04d216a035a18aec7664ab2d19a6cf2688b4c1ab0c476333215948cc36713405a40d4861bb1598eac94659b3499e2d1069c309d88cc65642328d984ce168034a182ec3662ab1d1926cb2668b3c1a30c0761331158c8c8365133059c0d085fbb05986ac54639b249962cd067c2f9d80cc25622318d904ca166033a17aebf660ab0d18a6c72648b2c19b0bc75f33015848c436313205940cc85dbaf597eac14619b1498e2c9065c2e9d78cbe5602308d884c6164032a172ebb65eaafd1826c32628b1c1930b875d32f157c8c0361131058c0c885bbae5976abd45f9b049862c5063c2d9d70cba55e22f8d804c2162031a16aeb765caaed17a6bf2608b0c18b0b475b32e15748bc35f13005840c475ab2dd5728bb35e92fc5820c38593ad196cab845d1af097c2c006142c5d66cb555ba2e4d764bd15f8306160eb265a2ad91706ba25e0af81810af758b2cd56a8b735c92ec57a0bf8573ac1964ab445b1ae09742bc05f42b5d5ecb1559a2d4d6e4b915d82f6158eae6582ac91686b625c0ae81790ab756b2bd5628b335a92dc5720bb8553ab195cab04591ad096c2b805d42a5d56cad557a2c4d664b515b82e6150eaa6562ab91606b225a0ad81710a7754b2ad55a8af35892cc56a0b78533aa1954aac4571ac09642b405b4295d4eca9555a2b4d5e4b115982d6148ea66542aa91586ae2580ac81690a3752b29d5528ab35692bc5620b38513a9194caa84551ab095c2b00594285d46ca5553a2a4d564ad15782c6140ea26522a991506aa2560ab816109f750b28d54a8a735492ac55a0af84f3a81944aa44531aa09542ac0574275d3eca1551a294d4e4a915582b6138e9e6502a891486a62540aa815909b74eb27d5428a3352929c5520ab84d3a7193caa04511a9094c2a80554265d36c9d54fa284d464a515382a6130e9a64e2a791406a22520a9815109774cb26d53a89f350928c54a0a784b3a61934a9c44f1a809442a40534255d2ec9954da274d3e4a11518296128e9664c2a6913869e2500a8814909374ab25d53289b34e927c5420a38493a5192ca9844d1a7093c2a00514245d26c9554ba264d3649d14f8286120e9264a2a5913069a24e0a7814108f748b24d52a89734c926c53a09f8473a41924a9444b1a6093429c04f4235d1ec91549a254d2e49914d8276118e8e6482a4912869624c0a6813908b746b23d52289334a925c53209b8453a3191ca904491a5092c29804d4225d16c8d547a244d2649514b8266110e8a6462a3912069224a0a58131087744b22d51a88f348924c52a0978433a21914a8c4471a4092429404b4215d0ec89545a234d1e4911498256108e866442a2911868e2480a48129083742b21d51288b346923c5220938413a1190ca884451a3091c2900494205d06c85543a224d1648d1478246100e826422a1911068a2460a3812107f740b20d50a887344922c51a08f83f3a01904a844431a2091428c04741f5cfec81541a214d0e48914582360f8e7e6402a091086862440a2811907b73eb1fd502883342921c51208b83d39f18fca804411a1090c28804539ed8faa7f4409a0c90a287044c1e1cf4c7c53f2200d0448414302220eee7963da9f50fe6812418a1410ee7863d29f10fc6802410a1010d07573bb1e54f687d33f920450608583a39d98f0a7a43e19f890028204241cdceac7753ca1eccfa47f140820dce8c7653c21e8cf847e140020a0e2e7363aa9dd0f267b23e89fc10307073931d14ec87833d11f04fc080837b9c58e6a7543b99e48f627d03fc1b9ce0c7253a21d8cf047a13e01fa0dae6f638a9cd0ea67723c89ec0fb06c73731c14e487433b11e04f407c835b9b58dea7143999d48ee27903dc1a9cd8c6e53821c8ce847613c01ea0d2e6b636a9bd0e267323a89dc0f306873531b14dc87033911d04ec078833b9a58d6a6d43799c48e627503bc199cd0c6a53621b8ce047213a01da0cae67634a9ad0da66f23889cc0eb06473331a14d486c33711c04e4074831b9958cea6943599b48de271039b9918cca6843519b08dc2700394185cc6c65533a1a4cd646d13781c60c0e6263229990d066a23609b80e105f730b18d4ca86733491ac4da06f82f39818c4a6443319a08d426c0374175cbec61531a194cce46913581b60b8e5e63029890c866623409a80d905b72eb17d4c2863332919c4d206b82d39718bca6043119908cc2680354165cb6c5d52fa184cc646513381a60b0e5a62e29790c066223209980d105772cb16d4ba85f330918c4ca06782b39618b4a5c42f19808c42640334155caec5952da174cbe46113181960a8e5662c29690b865e23009880c905372ab15d4b285b32e917c4c206382939518aca5842d19708bc2600314145ca6c5552ba164cb645d12f81860a0e5262a29590b065a22e09780c0e51629a9550ae65922d89740bf04e72831494a885632c11684b805e826b93d8a2a5342a995c8b225b02ec131c9cc505292150cac45812d0172096e4d627a9450a665522b89640b704a72631394a085232a11584b005a824b92d89aa4f428994c8aa25702cc121c94c4c5272140ca445412b016208ee49625a93509e65122989540af046724312949884e32811484a8056822b91d892a4b426993c8a225302ac111c8cc485252130c9c4501290152086e45623a92509664d22789440a7042722311949084a32611384a0052820b90d88aa47424992c89a24f028c101c84c445232120c9444c127014207ee41621a91508e649225893409f03e7203109488846324112849804e81eb8fd882a43422991c89224b026c0f1c7cc405212110c8c4481250132076e3d61fa905086645223892409703a71e30f9480842322111849004a81cb8ed87aa3f420990c88a247024c0e1c74c3c51f2100c84444123012206ee3961da8f507e641221891408f03671c30e947883e320110848804681ab8dd872a3b41e98fc882243022c0d1c6cc3851d20f0c7c4401210112066e3561ba8e507663d21f890408703271a30d947083a31e10f8480042818b8cd86aa3741c98ec87a23f020c0c1c64c3451b20e0c7443c11f010205ee31619a8d506e63921d88f407f02e71830c946883631c10e847803e816b8bd862a3341a98dc87223b01ec0b1c5cc3051920d0c6c43811d00f2056e2d617a8c506663521b88e407702a71630b946083231a10d847003a715b0b545e83131990d446e03981438a9858a2e41818c886823601c409dc52c2b516a0bcc6243311a80de04ce2861528b105c63021908d006d025713b0a545682d31790c44660358123899850a2a41618b886023201a408dc4ac27514a0acc5a42f11880ce044e2461328a105462c21708c0065021711b09544e82931590b445e0318103889848a2641418a885822e018407dc42c23512a09cc5242b11680be03ce20611289104c62821508b005d01d70fb08544682531390a445602d80e3879840a22412189885022a016406dc3ac1f510a08cc4a42711480ae034e1c60f288104462421308a005501970db07543e821311909444e02980c3869838a1e4101888848226014405dc32c1b50ea07cc42423112809e02ce1860d287103c620211089004d01570bb06543681d30f908444602580a3859830a1a40e1878840222012404dc2ac1750ca06cc3a41f110808e024e1460b286103461c20f0880045011709b05542e81930d907443e0218083849828a1640c186883821e010403dc22c1350aa05cc3241b10e807e01ce10609285102c61820d087003d00d707b04542681530b906443601d8063839820a1240a185883021a00e402dc1ac0f508a04cc2a41710c806e014e0c607284102461420b0860035009705b03541e811309905442e0198043829818a0e408184882821600c401dc12c0b506a03cc2241310a805e00ce08605283101c610209085002d005703b02541680d30790444260158023819810a0a406183882021200a400dc0ac07504a02cc1a40f108804e004e04603282101460c2070840025001701b01540e809305903441e0118003809808a06404182881820e0083ffdc02c03502a01cc1240b106803dffce00601281100c608205083001cdff600a80d00a607204882c01affc6ff3001404804303102041400c7fdb7f57fea01401981480e209005bfe9bf8bfe5002008c084061040029ff2dfb5fea7fd002603202881c012ff86fd2ff13fc800301101040c0087fbb7e57f69fd3ff9804806205003bfd9bf0bfa4fe1ff8c004021020019feadf75fca7ecffa5ff200880c00aff46fb2fe13f47fc2ff10004040047f9b7d57ee9f93fd97f47fe201001bfc9be8bf64fc1fe8bf83fe1000009fe2df35faa7dcff25fb1fe87fc002ff06f92fd13ec7f82fd0ff03fc000
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x4fae7d53e99f44f9e7cd3e59f24f8e7c53e19f04f7e7bd3dd9ee4f6e7b53d99ec4f5e7ad3d59ea4f4e7a53d19e84f3e79d3cd9e64f2e7953c99e44f1e78d3c59e24f0e7853c19e04efe77d3bd9de4eee7753b99dc4ede76d3b59da4ece7653b19d84ebe75d3ad9d64eae7553a99d44e9e74d3a59d24e8e7453a19d04e7e73d39d9ce4e6e7353999cc4e5e72d3959ca4e4e7253919c84e3e71d38d9c64e2e7153899c44e1e70d3859c24e0e7053819c04dfe6fd37d9be4dee6f53799bc4dde6ed3759ba4dce6e53719b84dbe6dd36d9b64dae6d53699b44d9e6cd3659b24d8e6c53619b04d7e6bd35d9ae4d6e6b53599ac4d5e6ad3559aa4d4e6a53519a84d3e69d34d9a64d2e6953499a44d1e68d3459a24d0e6853419a04cfe67d33d99e4cee67533999c4cde66d33599a4cce6653319984cbe65d32d9964cae6553299944c9e64d3259924c8e6453219904c7e63d31d98e4c6e63531998c4c5e62d31598a4c4e6253119884c3e61d30d9864c2e6153099844c1e60d3059824c0e6053019804bfe5fd2fd97e4bee5f52f997c4bde5ed2f597a4bce5e52f19784bbe5dd2ed9764bae5d52e99744b9e5cd2e59724b8e5c52e19704b7e5bd2dd96e4b6e5b52d996c4b5e5ad2d596a4b4e5a52d19684b3e59d2cd9664b2e5952c99644b1e58d2c59624b0e5852c19604afe57d2bd95e4aee5752b995c4ade56d2b595a4ace5652b19584abe55d2ad9564aae5552a99544a9e54d2a59524a8e5452a19504a7e53d29d94e4a6e53529994c4a5e52d29594a4a4e5252919484a3e51d28d9464a2e5152899444a1e50d2859424a0e50528194049fe4fd27d93e49ee4f527993c49de4ed27593a49ce4e527193849be4dd26d93649ae4d5269934499e4cd265932498e4c5261930497e4bd25d92e496e4b525992c495e4ad25592a494e4a5251928493e49d24d926492e495249924491e48d245922490e48524192048fe47d23d91e48ee47523991c48de46d23591a48ce46523191848be45d22d91648ae455229914489e44d225912488e445221910487e43d21d90e486e43521990c485e42d21590a484e425211908483e41d20d906482e415209904481e40d205902480e40520190047fe3fd1fd8fe47ee3f51f98fc47de3ed1f58fa47ce3e51f18f847be3dd1b88d045ae2c515d8aac53a26d100878c39e1b90d9859c1e60ed072831413e052ffd
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x9f5cfaa7d33e89f3cf9a7cb3e49f1cf8a7c33e09efcf7a7bb3dc9edcf6a7b33d89ebcf5a7ab3d49e9cf4a7a33d09e7cf3a79b3cc9e5cf2a7933c89e3cf1a78b3c49e1cf0a7833c09dfcefa77b3bc9ddceea7733b89dbceda76b3b49d9ceca7633b09d7ceba75b3ac9d5ceaa7533a89d3ce9a74b3a49d1ce8a7433a09cfce7a73b39c9cdce6a7333989cbce5a72b3949c9ce4a7233909c7ce3a71b38c9c5ce2a7133889c3ce1a70b3849c1ce0a7033809bfcdfa6fb37c9bdcdea6f33789bbcdda6eb3749b9cdca6e33709b7cdba6db36c9b5cdaa6d33689b3cd9a6cb3649b1cd8a6c33609afcd7a6bb35c9adcd6a6b33589abcd5a6ab3549a9cd4a6a33509a7cd3a69b34c9a5cd2a6933489a3cd1a68b3449a1cd0a68334099fccfa67b33c99dccea67333899bccda66b334999ccca663330997ccba65b32c995ccaa653328993cc9a64b324991cc8a64332098fcc7a63b31c98dcc6a63331898bcc5a62b314989cc4a623310987cc3a61b30c985cc2a613308983cc1a60b304981cc0a60330097fcbfa5fb2fc97dcbea5f32f897bcbda5eb2f4979cbca5e32f0977cbba5db2ec975cbaa5d32e8973cb9a5cb2e4971cb8a5c32e096fcb7a5bb2dc96dcb6a5b32d896bcb5a5ab2d4969cb4a5a32d0967cb3a59b2cc965cb2a5932c8963cb1a58b2c4961cb0a5832c095fcafa57b2bc95dcaea5732b895bcada56b2b4959caca5632b0957caba55b2ac955caaa5532a8953ca9a54b2a4951ca8a5432a094fca7a53b29c94dca6a53329894bca5a52b294949ca4a523290947ca3a51b28c945ca2a513288943ca1a50b284941ca0a50328093fc9fa4fb27c93dc9ea4f327893bc9da4eb274939c9ca4e3270937c9ba4db26c935c9aa4d3268933c99a4cb264931c98a4c326092fc97a4bb25c92dc96a4b325892bc95a4ab254929c94a4a3250927c93a49b24c925c92a493248923c91a48b244921c90a48324091fc8fa47b23c91dc8ea47323891bc8da46b234919c8ca463230917c8ba45b22c915c8aa453228913c89a44b224911c88a44322090fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f08f7c7ba3b11cf8e346f63691ab8d146663211878bf45d62d91638ad454629113f89b44b624911b88944262010f787743961b90d386543061710af853427612908b84141e60e106782f415609904381d40c605101f80b40360091ed7f9bfa9fc2fd87e7bf19f7afb47d5be89f32f907c3bdf9eeaf6c7b1bd69ea2f4879fbcd9e5b1ec78e3c4de14f0177c3bbddccedd76a3b2dd84eb97583a9dd3ce957463a0dcf4e71734397dcace4d72238edc64e29710385dc1ce056fe37cdbd4de16ec373db8cdbd6da36adb44d996c8361dafcd756b6358dab4d518f5b501a6ed2e692b471a26d0a680c7a99e0ce766f33563d2cc465db2c9952ca064bb23a3d0c7d63a31ad8c4c59628479d87ec36616b091836c12604b0017eebee5f2af717a6bca5e0aee175eba65ceae51716b825bcc7996d0b5f5ab2d35688b3b5992ca5640b175872c155f8af35752b855b0acf5632af5568aab5512a65520a8753f29d54d8a6352d2945490a3f51b28b5448a1b50928254009f74f727953b89d34e527053709af4d326753291e54c1a5e92e29684afa55929a94449da4c925292048ba43a3c88fd47a23ad1c48d9468231d17c8b58f1a291136892444a2010ee86e432a1710a71e242120e63c282840fa05901a8043fd9fc8fd27e03eb9f38f8a7bc3d99ea8f427983c79e18efa7743b59d88eb27503a39cf8e6a72c3919c68e2270837f9bd8dda6e48f01b4cd946c135c1abcd4c69d34a1a2cd04679338199ccbc655326190cc74631314187cc2c60d30217ecbe45e92f0175cb9c5c52de16ccb545a12cc163cb0c57d2ba15acac45592a8151ca7c535296148ca3451128413fc9ec4ed272136e3be4ca260c7789604a724f477491a48423d91c88d246022b913888a43c21990a8842418207c7707fc3f51f60f8c7b43d11e40efc76c3ad1d20e6c7243891c00ddc6dc3658ed8d5069634219c8cc064e31e18a8c306062fa1788ba05be2d61668b105762b21548a8052e28e14289f04e626a130896049e24611e88d045622210c88423b41ff0fb07b43c81db0e907243801b70d706943381930c506042f016f0b305742a814b0a104e426012708f045421810307d03c41d00df06b03341880bb05902a414009704702163b207403581880b205002380f806a02c01180680220088ebc73a38b1bc8d9c6aa3431988c7c61a2fb1748b5c58a2b31508a3c4fa26b12c891c46a22310887fc3da1db0e486dc34a1930c085bc2ba14b09c849c22a103078837c19a0bb054825c10a073030813c07a02b00c801bfedfe4fe97f03f5df9cfc57de3ecdf54fa17cc3e3df0cf7d7ba3dadec4f597a83d1de7cf357963c91e36f12784bc01deeeee772bb71da6eca760bae1d5eea674eba51d16e8273cb9c1ccee5e72ab931c86e3a718b8a1c3ee16706b811bf6df26f4b781baedce6e2b6f1b66daa6d0b661b1ed866beb5d1ad6d626acb541a90d3f69b34b5a48d1b6893425a00cf8677b3999bacd4666330d974cb1654327d92cc8d642b1f18e6c6a630b16189ec4761f30d5858c2360d3045810bff5fb2fb57c8bdb5e92f25780bb75d72e95738b935c52e056f0b705b3ad796aab4c5a1ace9662b2858fac5961ab0457dabc95d2ae056bab3958aabc559aaa9542a98547aa194faa74535a9894b2a50523a8f946aa2c511a869422a084ffa7d93da9e44eda7493929c04dba6b934a99c4c9a62d3049794b8259d2bc9554a6250d274931494247d22c90d482a3f11e68ea470a36119e8c645ea2d11588a344d224511087f43b21b50c885b4292129082838418209d03c815406200cff47f13f41f7cfac7cd3e21eecf647a93d01e5cf1c7853be1dcced47613ac1d3ce8c73d39a1cace447193881c1cdfc6f53761b8cdb66d23649b00d6e6ae3529a70d2668a34099e0cde66632e9950c9664231c98c0c4e61e30a9830c065fa2f897a0bbe5d62e69710b765b22d49680b2e58e2c295f0ae656a2b09560a9e54629e94d0a5652228c9440a0e4fe27a93b09c64da26913249804b8257929893a495246120c8f4471234117c8ac44d22210ec864429210105c81c4061fe8fd07d63e21ec8f4078e3be1da8eb074639a1c88e206fe3761b68d906b83531a50d0467032f1930c7462830b1810be45e02e716f0b545982c315d0ac455029f14b0a3450827b13909a44c02571270914478233115088443020f10387f83ea1ec0f187683a21c80df86d835a1a40cd86483121800bb85b82ca15c0a98528282138097849823a11408584081f20f007383781aa0cc06182e81620a804f825811a08403e01cc0d406102c013c08c03d01a00ac044019008001e3ad1cd8e246ee3651a98d0465e31d1858be45ce2d51618ac453e28d13d89a44ae245119888441e1fd0f5876438e1b50d186442fe16d0ad852426e12508984041de0dd06582e414e09504181c40be04d01d80a402e004ffa7f8bfa1fbefd67e6bf11f76fb27d4be81f2ef8e7c2bdf1ee6f6a7b0bd61e9ef4679ebcd1e56f2378d3c45e10eff77b3bb5dc8edb7693b25d80eb77573a95d38e937453a05cf0e6f7333975ca8e4b72138e5c60e2770f3855c18e036fd37c5bd0ddf6eb3735b88dbb6d936a5b40d976c73615af8d736b53585ab0d4f6a3b4f9a6ad2c691b469a22d0867fb3dd9dcce566e334d996cc265cb2c194ec9e64ab231908c7b63931a58c0c57627311987ac34615b089832c10603aff97eabec5f1af697a2bc85dfaed975aba45cdae49712b805bbadbd6ccb5d5aa2d2d684b395982c9d63cb155862c0d5f4af15742b7d5acacd5622aed564aa95502a5d51ca8553e29cd4d4a6152c293d48ca3d51a28ad444a19508281d3fc9f54f6278d3b49d14e426fd36c9ad4d2266d32498a4c0a5e12de9664aea55129694249ca4c124e91e48aa4312088fb47923a51c08d746723151788b3455a289132890443a1f90ea86c431a1690a284942020dd05e82640ea0510168023fc9fc0fce7de3ea9f30f867ba3d89ea0f3e7963c69e10ef67723b49d80eae74e3a29cf0e6672a3909c60e1e70637e9bd0dd66e236d1b44d906bf35b1ab4d4869b3491a24d006773371994cb86533251904c7062f3131874c2860b30117e4be05e72ef1754b985c32dd16c4b5059f2cb1634b0857b2b915a4ac05572a71514a785332951484a3050f28313f49e84eb27113649a24c825f92dc95c4a524e125091648223c91c08ce45e22a913088643a21890a083e41620690147f83f31f50f847b03cf1e30ef47683ab1d10e647203871bf0dd46d83631ad8d4869234019b8cb864a31c1898c286022f81778b985ba2d41658b085722b01538a7852a28c14189e84e226812f895849a24411d88c845222010b883840c1fd0fa07ac3c41d90e8071c37c1b50d6068c3341910c405fc2ec16d0b2056c2a41490a004dc25c12508e044c21410107c03bc1cc0dd06a032c1840b9058029c13c095046020c0f607203481800ae04e02280f006602a010806001e0068eac7323871ba8d8c6a233f1968c6c6122f71728b4c5822af14e8a2c4f226712a890c46221f10687ec3d21d70e286cc34218f0be85ac2b214709a848c2220ff076836c1920b7052824c10206f02e812c07202700a800bfe5fe0fe77ef3f55f98fc37dd3ec5f50f9f7cb3e35f08f7b7b93da5ec0f577a73d15e78f337953c89e32f10783bbf9deaeec771bb69da2ec875fbad9d5aea474dba49d12e8073bb9b9ccae5c729b929c82e38717b899c3ae14705b809bf2df06f3b779baadcc6e1b6e9b62da86cfb659b1ad846bdb5c9ad2d606abb539a8cd3d69a34ada44d19688341d9fccf6676b3919b6cd26653305970caf6533275928c8b641b1e98e2c6862fb15989ac4561e30cd854c2160c303d80cbfd5fa2fad7c4bd95e82f1d77cbb55d62e8d734b915c42dfd6ecb6e5b2ad716a6b4a5a0ace165eb2658eac51616b0257cabc15ceade56aab31586aba558aaa153ea96546aa114f6a72534a9814aea4e522a8f1466a2a510a86141ea064fea7d13d69e24eca74138e9be4daa6b134699a4c8a6253009774b725952b89534a5250527092f493247522890b481a3e91e28e846fa35919a8c445da2c91548a144c223d10c87d43a21ad0c4859428212107e83641720950388134052004ff07ef3f31f74fa87cb3e11ee4f607a73cf1e54f187833bd1dc4ed075f3ab1d34e8873b3991ca4e407173871c14df86f33751b84db26d03639af8d6a6ac3519a68d2268833f99d8cda66432d9948c9264031b98b8c4a61c3099828c025f82f79798bba5d42e59708b725b02d39678b2a58c2c195e8ae25682af9558a9a54429d94c8a5252028b9438a0a4fc27993a89c24d8268131c97c4b6256929093649324512048f046f23311748a844b22110e486042720f10548184041fd8fc87d23e01eb8f3878a3bc1d98ea87423981c78e186fa3741b58d886b43511a40cfc66c32d1920c6c6243091800bdc5dc2e516e0b4c5942c115c0abc54c29d14a0a2c504279138099c4bc255126090c474231114087c42c20d10287f03e61ea0f0876039e1c60de86d03561a20cc864030e17e0ba85b02c615a0a8852027e136096849023611208484001ee0ee07283701a60ca06082e015e0a604e825011608203d01c40d005f02b013408803b01900a404001700700163a91cb8e146e63611a78cf46563191838bd45c62d115f8ab453628913b89944a624111788744161f90f387543861b10cf86342f61690ab851426612108783f41d60d906382d414609103f81b40b604901b8094026000ff87f7bf99fbafd47e5bf09f72fb07d3be79f2af8c7c1bde9ee2f687afbd59e9af4479dbcc9e52f2178c3c3de0cefd77a3baddc4ed97683b1dd7ceb57563a8dd34e9174439fdcece6d732396dca4e4972038ddc5ce2570e384dc14e016fc37bdbccddd6ea372db84db96d8369db3cd956c6360daf4d716b4357daacd4d6a2b4f1a66d2a690b461a1ed0667eb3d59d8ce366d3345992cc065bb2b994ac9c649b229904c79638319d8bcc556263111876c32614b08182ec0e602aff17e6bea5f0af6179ebc65deaed1756ba25ccae4170eb7e5baadb56c8b5b5a92d25680b375972c95638b135852c055f0aef5732b755a8acb5612ae5560aa754f2a55518a8353d29c54d0a5f52b2935488a3b51928a5440a1750728153f89f34f527853b09cf4e326f53689ab4d126653209884bfa5d92da9644ada54929294049ba4b924a91c489a4292048f9478239d1bc8d5466230d1748b1454a28112e88e442a1f10e686a430a16109e84741f20d505a82440da0490128003fb9fb8fca7dc3e99f28f827b83d79e98f3a7943c59e08ef27703b39d78eaa74c3a19ce8e6272838f9c58e1a70437d9bc8dd26e036c1b3cd8c6bd35a1aacd446993481a1ccfc675336198ccb465132418fcc6c62d312186cc2460930017dcbdc5e52ee174cb945c12dc16bcb4c59d2ca162cb045792b8159cabc5552a6150ca74531294147ca2c50d28213ec9e44e9270135c99e4c625e92d49584a324d124891248023b91b88ca45c2299128882438217909883a414205900c7f43f11f40f7c7ac3cd1e20eec7643a91d00e5c71c3851be0dcc6d43611ac8d4068e33e19a8cb064631a1888c205fe2f61768b905b62d21648b0056e2ae1528a7052628a14089e04de26612e895049624211c88c044e21e10a88304081fb0f907a43c01d70e707143781b30d5068433018f0c305f42e816b0b105642a014709f04d425812308d04442100ff07b03b41c80db06903241800b7057029413809304502040f207003381780aa04c02180e806202800f805801a0048e9c72a3831b88d7c69a33b1948c5c60a2f31708b3c57a2ab14c8a1c4ea26312888fc45a21b10487dc3ca1d30e086bc33a18b0bc859c2aa143098847c21a0fb074835c18a0b3050823c0fa06b02c811c06a0230087ffbfddfdcfe57ee3f4df94fc17dc3ebdf4cf9d7ca3e2df04f797b83d9debcf557a63d0de74f317943c81e2ef0e782bbf1de6eea770bb61d9eec675ebad1d56ea274cba41d0ee7e73ab9b1cc6e5a728b921c7ee36716b891c36e12704b801beedee6f2b771ba6dca6e0b6e1b5eda66ceb651b16d826bcb5c1aced5e6aab531a88d3b69934a5a40d1768734159f8cf4675b3899b2cd066432fd96ccad652326d924c89640b1e18dec6662eb151896c4361d30c5850c1f60b3035808bfb5f92fa57c0bd75e72f15778bb35d52e85730b8f5c32df56e8b6c5b1ad696a2b4859facd965ab2458dac49612b0057babb95caadc569ab29582ab8557aa9953aa94545aa094f2a70533a9794aaa4c521a8e9462a2850fa85941aa044fda7c93d29e04eba73938a9bc4d9a6a93429984c7a61d2fc9754b6258d2b49514a424fd26c92d492246d224909480a3e11de8e646ea3511968c245ca2c115089f44b223510887b43921a50c0857427211907a834416208d0348114041ffcfec7ed3f21f6cfa47c93e01edcf5c7a53ce1e4cf147813bc1dbcecc75d3aa1d2ce847393981c9ce3c7153861c0cdf46f13741b7cdae6ce3629af0d666aa3509a60d1e68633e99d0cd666232c9940c8e63e31a98b0c4661a3089820bfe5f62f69790bb65d22e49700b6e5ae2d29670b2658a2c095e0ade5662ae9550a9654229c94c0a4e51e28a9430a064fa27893a09be4d626713149784b4255928893249124411fc8ec46d232116c8a444922010dc85c42520e104c8144021fc8fc07ce3de1ea8f307863ba1d88ea073e3961c68e106f63721b48d806b034f1a30cf466832b1910c6462030717f0bd45d82e316d0b445902bf15b0ab454829b1490a2450027713709944b8253125090447022f113087442820b10187e83e21e80ef875839a1c40dd86c83521a00cb863830a17c0b985a82c21580a7851827a134095848823211008383f81ea0ec07183681a20c805f82d815a0a404d824811208003c01bc0cc05d02a012c084039018009c03c015006000e3a51c98e046de35d1a58ce464e3151818bc45be2cd15d8aa452e285139898449e23d115886440e1f50f1874437e1ad0cd86242ee1650a9850425e11d08583e41ce0d506182c413e08d03d81a40ae045019808401dffcff67f6bf91fb6fd27e4bf01f6efae7d2be71f26f8a7c0bde1edef667aebd51e96f4279cbcc1e4ef1f78b3c35e08efb7793ba5dc0ed77673b15d78eb37553a85d30e8f74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b5bc8ddb6e93725b80db76d73695b38d936c53605af0d6f6b33575aa8d4b6a1b4e9a62d2868fb459a1ad0467db3cd9d4ce166c333d98ecbe65ab2b1946c9a648b221900c7763731958b8c536253109872c30613b07982ac0c601afe97e2be85efaf5979abc45ddaec9752ba05cbae3970ab7c5b9adad6c4b595a82d1d67cb355962c8d634b115842bfd5ecaed5722b6d5a4ac95602add55caa554e2a4d514a8153c29bd4cca5d52a292d484a39518289d43ca15506280d3f49f14f4277d3ac9cd4e226ed3649a94d0265d31c9864bea5d12d69624aca54128e93e49aa4b124691a488a4212008f747723951b88d346523051708af453a27912a88c441a1e90e286842fa15909a84541e20cd05682240ca04100e7fe3fa9fb0fc67da3e89f20f7e7b63d69e90f367923c49e00eee76e3b29d70ea674a3a09ce0e5e72638e9c50e1670237c9bc0dce6de36b1b34d886bb3591aa4d406973471a14cf86733351984cb064f32318f4c6862b3111864c206072ff17d4bd85e32ed1744b905bf2db16b4b4859b2c91624b005772b71594ab85532a51504a7052f2931474a2850b28113e49e04e726f135499a4c425d92cc9544a124c124090e47e23a91b08c645a228912087e436216909083641220490047f03ef1f30f747a83cb1e10ee47603a71cf0e547183831bd0dc46d035f1ab8d3868a33c1998ca86423181878c185fa2f41758b885b22d01638af856a2ac1518a6852228813f89d84da26412d894849224011b88b844a21c10988284041f90f8079c3bc1d50e6070c3741b10d4067c32c18d0c205ec2e41690b0055c29c14509e04cc25412108c043c20c0fd07a03ac1c40d9068031c17c0b5056028c13409104401fc0ee06e03281700a604a02080e005e02600e80500160028e8c72237f1b68d6c6923371928c4c6022ef16e8b2c5722a714a8a0c4e225f12688ec45221710287cc3c21cf0de86ac3321870ba858c2a213f096846c2120f7072834c1820af04e822c0f206702a810c06201f0067febfd5fd8fe37ed3f45f90fbf7db3eb5f48f9b7c93e25f00f777b73d95eb8f537a53d05e70f2f7933c79e2af0c781bbe9de2ee876fbb59d9aec475dbac9d52ea074bba39d0ae7c739b9a9cc2e58727b919c7ae34715b889c32e10703b7f9beadec6f1b769ba2dc86dfb6d9b5ada46cdb649b12d806bbb5b9acad5c6a9b529a84d39698349da3cd15686340d9f4cf2674b3819aecce66332f5968cab6513265920c8763fb1d98dac6462db149892c4161c30bd84cc1d60a302d804bf95f82f9d7bcbd55e62f0d774bb15d42e7d72cb8d5c22ded6e4b6a5b0ad6169eb4659eacd1656b2258cac4160eafe57aabb15c6ada568ab2157eab6556aa91536a92544aa014eea6e532a9714a6a4a520a8e145ea2650ea851416a024fca7c13ce9de4eaa7313869ba4d8a6a133e9964c6a6152f89734b525852b094f4a324f526892b491246522090747fa3d91da8e446da3491928c045ba2b914c89d44a222d104879438219d0bc8554262111076832415208503080f4031ff4fe87eb3f11f64fa07c73df1ed4f587a33cd1e44f1077f3bb1db4ec875b3a91d24e807373971c94e387133851c04df06ef3731b74daa6cc3619ae8d626a834f9a58d1a68433d99c8cd266032b9938c8a63c31998a8c426183079818bfa5f42f59788bb25d02e396f8b6a5ac2d19668b225882bf95d8ada5642ad9548a9254029b94b8a4a51c2899428a024f827793989ba4d4266130c9744b2254928092e48f24311f48e846b23111648a044721f10d485842320d10448104001fb8fb87ca3dc1e98f287823b81d78e9873a3941c58e086f23701b38d786ac34d1a20cec6643291900c5c61c30517e0bcc5d42e116c0b3c58c2bd15a0aac5442991480a1c4fc275136098c4b425112408fc46c22d112086c42420910087e03de1e60ee87503961c20dc86c034e19e0ca863030617a0b885a02be1560a68510276132094848022e10e08283f01e60ea070836019e0c605e82d01560a204c824010e07e03b01b40c805b0290124080037017009403801300500063a11c78df46d63591a38cd464631117f8bb45b62c915b8a94526281137897449623911388544061f10ef87343761a90cb86142e61610a784f425611908383d41c60d105f82b413608903b81940a60410178074015ff8ff47f5bf89fb2fd07e3bef9f6afac7d1be69f22f887bfbdd9edaf647adbd49e92f4079bbcb9e4af1d78a3c2de04ef97783b9ddbced57663b0dd74eb17543a7dd2ce8d74239edce4e69730395dc9ce4571e38cdc54e2170c383dc0cdfd6fa37adbc4dd96e8371db7cdb56d6368db34d916c435fdaecd6d6b2356daa4d496a0b4e1a5ed2668eb451a16d0267cb3c59d0cdf66b333598acbc659b2a9942c98647b2198fcc75636318d8b4c51624310186ec2e612b071826c0a600afe17debe65eeaf51796bc25dcaec174eb9e5caae31706b7a5b8ada56c0b575a72d15678b335952c85630b0f5832bf55e8aeb5712b655a0ac755f2ad5558aa354d2a45510a7f53b29b54c8a5b5292925480a375172895438a1350528053f09ef4f327753a89cb4e126e53609a74cf26553189844bda5c92d29604aba53928a93c499a4a9242918487a4191fc8f5476238d1b48d146422fd16c8ad452a27112688a440a1e10de86642ea15109684341d20c505282040ba03900a7fc3f99fa8fc27d83e79f18f7a7b43d59e88f327903c39df8eea76c3b19d68ea274839f9cd8e5a72438d9c48e1270037b9bb8dca6dc36a1b2cd846b93581a9cd3c6953461a0ccf4671334197ccac64d32218ecc64629310185cc1c6052fe17ccbd45e12ec173cb8c5bd2da16acb445992c8161cafc5752b6158cab45512a414fca6c52d292146ca2450928013dc9dc4e526e134c9964c225c92c495049f24b123890a47c23991a88c2458227911887a43421590888324102038ffc7ec3ed1f20f6c7a43c91e00edc75c3a51ce0e4c7143811bc0dbc6cc35d1aa8d3068633a1988ca063e3161868c105f62f21748b805ae2ce1628af05662aa1508a6051e28613e89d04d626212c894048e23e11a88b044621a10888204001f70f707943b81d30e507043701af0d3067432818b0c105e42e01670af055429814309d04c425011f08b04342080fb07903a41c00d706703141780b3055028413008f04301f40ea06c03181680a204801f80d805a02400d8048012000
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 7 0x52e5ac53ab325c882c94a8
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x20e8360a82207816017fdfe7f5fc7edfa7e1f77d9f57d1f37c1ef7b9ed7adea7a5e8799e5791e3789e1781de775db761d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x84a118420f8320b826068120380a007e5f27c5ec79ddf771da76547
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0x2128461083dfc7ee0e835fa831f97e20b7de0a826087da077d5f47cdf27c5f0819ef7b9ed7b1eb7aa05811e97a1e779a03795e478de2809e1781df779dd771db805da76600761ff7f9d7759d5751d3749d1741cf739cd731cb729c9721c7719c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521477f5465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1fac3783c9ecbc64b51c3035a33552d99c4f8f0a1884c0e29a84ca4d48549488c67e45c6ea5752d452976eef9428967ec0ec9160e88d08359e57944c25bdf0bcff70ee8b39f00b6a72be907ec3117d046df1ff97db05d4e97a2e98ed26fc0564cb53b5e6d3c3b27e1d2e37c112f273420d2120309f11319a85ccb112a4db3ba4ea1597ac392357b9e321fd5f91e31408ef3bfdf7d437a4cd7b829abc1e081bb2c500c09b9c8fedf2bf76395c8c45bb41fcdc572b554a49a4e8e89d864b0db064ac94cc8147478f25e43c5e9d712a14e8f6aed9328163ea0dc895ce68f05f55e37845421bbe8379f30ce9b31ec096b70b8005ed31801036ef27fd7baf5dce7713196ace8036960d56b28a65313926e152a35c212723321fd191c3d970b715a65bcac51a2da3b24a24d87a4352156b963e16d4f89c31607c3da1cefc42fa8cb7a821afc3df813b6c77e1f8c277bc5eabb6434dc10259b3150d89bcf4eea087cbce0994c4a0d28448c84c47d4546aa3742cc4e956def13e8766eb8e88f5fe80cc8158e4f904e24bd707cdf60e68f37ef0aeab29e8076c7137c03ee321fa7d301d6e879ae570d16f37562ca532966b3b3aa7a1b2d374152d2633a091f1f3017d1118a7dc8af11a45afb84da0d93aa3822d779c311855b8fe21488af1c0defd035a5ccfb427acc260419b3c58080bbac97f1f0be76b99c6c55b33dfedb57ab156a399ce4e69c85cacd9074a490ca8046c74f45d4345a9b702a94a8d69ed12e7f62e98d8875be60f45d54e2f805620bb67f3df20c69f2feb08ebb0d7f056d71a00
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x24046b524368dae2282f45698031cdc04e5d8a52c0438b7898e2a8794a6c01726c12ebacf1a69a187df3d357e24cb3f0dbd79eabc2986761778f2d4f812ecdc26ed767194458be5ecaf3191122d892db3700526265c12dba7001a5450ba26b7ce4054b8a9784f709d13207035cfc14eddca72d04b8f7a999091ed691dab6c032525dbd2bb96f816524fb9dc89d280237b7094e3a8efa599983fb8b8c91ba90247f761698e3551040faea2c31466a0071edd056618c53c0c3cb98a8c117a701477775739337d244affecad71e6ba2885f7d558e2ccf410efb995a4405686def65e95035b1bc4621ea63680f95619433ccc2ce1e2a42e847897d983a5385504ef2eb2870a509a01da5b640d9eb63e84fb5719c37cf0a18550f59efa34355171ed87fad9d9a3ed2458ffe5abaf45fe9adfb6bc74876746ec7608c8e10acd6520c6fead1d5a1d0d601e45be0ccd344e29f6696b111621f463e4ced4213eed3d6c688164fe363648eb41123df86a6b91489b18fe33f367ea50b151dd7ebc3a1cd77e2cdd3a0d055c1c44bd8c8d11fab034877a188c3ce9e6a62f84f8d7f993ad3c5705efaef2a71a589fc8c0cd1daa02c837817996818a69bed64e8cff591ac3fd2c5cf9eeaa3185f95839b3bd445b07f0af72e7339530510280f6d6f9136bf44747a3089f9d659630d1420f3e1efd156e1cc73d0cbcf9aa9c1bc02d3ae92bb10649f069e9ce55610c05f9c855deeb08cd4b77f52f2790a4bf16a6810753a7869fbc9565e0b72efd377528cac0ee1dda5ee24d9380dbbb749c8c936db712a4800
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1fcc478bcdfcc465355fd046535555049ccfcf30488cfcf30488cfcf28688cfcf28688cfea77688cfea776f04fea776f00f2a776f00f2a776f079aa776be79bd1f8be6f3d1f8be6f3d1f8be6f329f8be6f329fe7f311e2f37f31194d57f41194d555412733f3cc12233f3cc26233f3ca1a233f3ca1a233fa9dda233fa9ddbc13fa9ddbc03ca9ddbc03ca9ddbc1e616ddaf9e6f47e2f9bcf47e2f9bcf47e2f9bcca7e2f9bcca7f9fcc477bcdfcc765356030465355af049ccfcf30488cfcf30988cfcf28688cfcf88688cfea77688cfea776f04fea776f00f2a776f00fea776f07985b76be687d1f8be6f3d1f8be6f329f8be6f329f803ef329fe7f311dee87f31d94d580c1162d66bc12733f3cc12233f3cc26233f3ca1a233f3e21a233fa9dd8af3fa9ddbc13fa9ddbc03ca9ddbc03fa9ddbc1e616ddaf9bcf47e2f9bcf47e2f9bcca7e2f9bcca7f9fcc478bcdfcc465355fd046535555049ccfcf30488cfcf30988cfcf28688cfcf28688cfea77688cfea776f04fea776f00f2a776f00f2a776f07985b76be79bd1f8be6f3d1f8be6f3d1f8be6f329f8be6f329fe7f311def37f31d94d580c1194d56bc12733f3cc12233f3cc26233f3ca1a233f3e21a233fa9dda233fa9ddbc13fa9ddbc03ca9ddbc03fa9ddbc1e616ddaf9c1f47e2f9bcf47e2f9bcca7e2f9bcca7e00fbcca7f9fcc477ba1fcc765356030458b59af049ccfcf30488cfcf30988cfcf28688cfcf88688cfea7762bcfea776f04fea776f00f2a776f00fea776f07985b76be6f3d1f8be6f3d1f8be6f329f8be6f329fe
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a9b90a451a8942a04fba13a9c4db9132984bb81be9449b71b6da47a3b608c45a29128843a190a8441a0902803f9f8fa7c3db10f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c52968b37b2b958aa9e29948a29ab91389a964a92adc9248a408a4446d94828a1f8f90e3caf0e906381b8d86a34198c8627a178b85a2c158a8e628138984a24a308842200f8783a1c0d86832180b9802a1409848b610078381a0c059501208039409e04019309600249208e46fcfe08642fa903e7f21efc0763a1cfb221eaf4fa3cfe6f28c3c7e2f0f83bfde14c07b7daecf6047d6eaf53a6f7e8f439fcee6f339616e4f21d9c608ba7860ee0f037e0adeef3760602ee36e020080367b2d8ec35faed6eb357aad4ea34fa6d2e9347a2d0e833ec3cee73379acce632f96cae532792c8e431f8ec6e33178ac4e230f86c2e130782c0e03937ebedf2f77abcf0aef76baefae772b8eeb736eb6edb6bb4b4da36366b2a26c76243582bf5e41572b75aacd62af56aae7aa752a8d429f4e39532974aa4d228f46a2d128742a0d027f3e9ecf2765f9cce26f36bfcd2677c98cc25f7896cb25774b9ca24f70b7c92db6cb5daa3f1eb3d9a37648cc62c316af8e6bb1288c421f0e86c32175484c220f0682c129b0280c01fefea3bf1f6fa7cbe1eef67abd1e6f278ce9deee76bb26aea74835cee672cb9c6e270caa52de6ec9a4a00
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac48530982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a9b90a451a8942a04fba13a9c4db9132984bb81be9449b71b6da47a3b608c45a2a348843c5d0a8441c4d02803f9f8fa7c3dfd0f2783b9d8ea7439c0ce270379b8da6c359a8d26833998ca6431988c26078178ba5c52968b37b2b958aa9e29948a29ab91389a964a92adc9248a408a4446d9483fc1f8fbfa3caf0ebe2381b8d86a34198c8627a178b85a2c158abda28138984a24a308842200f8783a1c0d86832180bf482a1409848b6100783a440c059501208039409e04019309600249208e46fcfe08642fa903e7f21efc077f68a7b221eaf4fa3cfe6f28c3c7e2f0f83bfde14c07b7daecf6047d6eaf53a6f7e8f439fcee6f33961675f75d9c608ba78732e0f037e0adeef3760602ee36e0200f1367b28efef5faed6eb357aad4ea34fa6d2e9347a2d0e833ec3cee73379acce632f96cae532792c8e431f8ec6e33178ac4e230f86c2e130782c0e03937ebe963957abcf0aef76baefa43c5b8eeb73c791edb6bb4b4da3631cfd226c762435822bf741572b75aacd62af56aae7aa752a8d429f4e39532974aa4d21fbeba2d128742a0d027f3e9ecf2765f9cce26f36bfcd2677c98cc25f7896cb25774b9ca24f70b7c92db6cb5daa3f1eb3d9a37648cc62c316af8e6bb1288fbe1f0e86c32175484c220f0682c129b02f2401fefea3bf1f6fa7cbe3dcf67abd1e6f278ce9deee76f5e6aeaee035cee672cb9c6e270caa52de6ec9a4a00
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0x18000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000400000400000000001600000000000400000000000000000000000000010000000000000000000000000000000000000000000000a0004400000c000000000000000000000060000000000000000000000000000a00000000000070000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000001a400000000100000000000000000001a00010300000000000000000000000000000000000000000000000000000000000000000000000000000128000000000041100001f08000000000214000000008c0000000000000000000000000000000000a1000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000380000000000000c4000000000000001c000a80000000000000000000000
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x11f8f46e33188b44a210f87436190b84c220f0682c1203007fbf9f8fb7d3e5eef67abd1e6f278bbddcec74f09cee672ef9c6e270eeb72de6eedb6bb46cb61aed66ab51a6d268b419ece66b3196ca64b218ec662e7986c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab156aa54aa14ea6bfa9146a250a813f784ea7137744ca612f70b7a51276cb5da91e8eb3a31176444a22c28642a12ba8240a00fe7e3e9f0f7543c9e0ee763a9d29a72389c0de6e369b0d66a349a0ce6632990c66230ce8be5e2e9726a5a2c95cac559714ca451954a49c4d9349495239148640452247638418d0fc7d171e45629131c0dc6c351a0cc6431850bc5c2d160ac55031409c4c25123f444211007c3c1d0e06c34190c05de0150a04c24eb0803dd00d0602dc8090401dc0df0200db8db6d7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f1787c1dfef777b9dbed767b1d7eb757a9d3e9747a1cfe773799cbe529791c7e371789c34f70781bf4d6f779bb4b25771b74924521b3d923761afd76b759abd56a751a7d369749a3d1687419f3d677399bcd6673197cb6572993c9647218fc7637198bc56271187c36170983c1607005bbf5f4b17bbd5e4a977bb5d4a04fb95c4984bb71249047235a6d043215948163b10f6c03baf0e6b95bad566b157ab5546153a9546a14fa70a6994ba55269023a35168943a1506813f9f4f6793b0b4e671379b0466933994c6612f054b6592b0301651270100649c9d8df2e76db357e8f11813e1daea622290e8339980740e
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1dced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ec28b95c2dd6cb55a75964b1587495cad5673b9aa95472b93c85228c26a15027d3c9d4e26d34994c25d2c954a24d2491486c91c8d4622d14894421d0c854220d0481401fcfc7d3e1ecf4793c1dcec753a1cce471c99bcdc12361acd58c3419ccd880898cc584c197c2180bfdf8b459bd83cad782a14eea510713ee24d2612c94492411c8d682210c8441200fec23d1e0ec7439068dc6c351a0cc6431180bc5c2d1653854291409e92251208c44211050c3c1d0e4fe7c190c4ee74159c4de6d35fe7ee6531fd4bff3f8967de5529947d819f5fa7cfe5f1f847fdfeef6fb3d7ea8c02fd3e8f3f9a25e5f278fc40af0f83bfdeeef73b705ed76413d880023aefdeaf53a6f9e8f439ef57a73396f1783bf8fc6e2f1387c2e0f037fbedeef377badcee36fb6daed36607d8ec35faed6eb357aad4ea34fa6d2e9347a2d0e833f9ecee73379acce632f96cae517592c8e431f8ec6acf178ac4abf0f86c2aad5582c0a9d4ca5bedf1457abc81aef7602dd2e772025c2df6eb6db2d76ab4a3ecf66b2d92c76201d82bf5eaed72b75aacd62af56aad52a752a8d429e02a6d32974a385228e6da35168869a15068065324f67861304e4bc5d2e16e69332c15e6055974b4a52b280049d279349649239148640458f476391b8d4647d178b45629131c446210f87436190b854261107830ae0903814044cff7f001f8fb7d07df0f77b06c34f37905c2c00
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0x4467000004000000081119c922010200004208cde6970081040021223380000000000004088ce4000080000001223379a54020410008408cc10000
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x400000000001000000000004000000000010000000004000000000010000000000004000000000010000000045a000000000004000000010480000000001000000000001000000045a600000000000400000000001000000000004000005500a8000000000010000000005200000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000000040005500a128000000052000000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000004005500000a8000000000400000000001000000000001005500000a200000000040000000000004000000001180000000000100000000000455000002268100000000002000000119000000000004550000022681000000000020000001190000000000045500000226810000000000040000000002800000119455000002268100000000000400000000001000000000400000000001000000000004000000000010000000004000000000010000000000004000000000010000000045a000000000004000000010480000000001000000000001000000045a600000000000400000000001000000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000000040005500a128000000052000000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000004005500000a8000000000400000000001000000000001000000000001055000002220000000000400000000118000000000010000000000045500000226810000000000200000011900000000000455000002268100000000002000000119000000000004550000022681000000000004000000000280000011945500000226810000000000040000000000100000000040000000000100000000000040000000005800000000400000000000004000000010480000000001000000000001000000045a60000000104800000000010000000020a454000005500a8000000000400000000001000000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000004600005500a9800000000520000000000010000000000040005500a128000000052000000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000001005500000a200000000040000000000100000000000100000000000105500000222000000000040000000000010000000119200000000004550000022681000000000020000001190000000000045500000226810000000000040000000002800000119455000002268100000000000400000000001000000000400000000001000000000004000000000010000000004000000000010000000000004000000000010000000045a000000000004000000010480000000001000000000001000000045a600000000000400000000001000000000004000005500a8000000000400000000001000000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000004600005500a980000000052000000000001000000000004000000000010005500002a0000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000001005500000a200000000040000000000100000000000100000000000105500000222000000000040100000000002000000119000000000004550000022681000000000020000001190000000000045500000226810000000000040000000002800000119455000002268100000000000400000000001000000000400000000001000000000004000000000010000000004000000000010000000000004000000000010000000045a000000000004000000010480000000001000000000001000000045a600000000000400000000001000000000004000005500a8000000000010000000005200000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000000040005500a128000000052000000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000004005500000a80000000004000000000010000000000010000000000010550000022200000000004000000001180000000000100000000000455000002268100000000002000000119000000000004550000022681000000000020000001190000000000045500000226810000000000040000000002800000119455000002268100000000000400000000001000000000400000000001000000000000400000000058000000004000000000010000000000004000000000010000000045a000000000004000000010480000000001000000000001000000045a600000000000400000000001000000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000000040005500a128000000052000000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000004005500000a800000000040000000000100000000000100000000000105500000222000000000040000000000010000000119200000000004550000022681000000000020000001190000000000045500000226810000000000040000000002800000119455000002268100000000000400000000001000000000400000000001000000000004000000000010000000004000000000010000000000004000000000010000000045a000000000004000000010480000000001000000000001000000045a60000000000040000001058800000020a454000005500a8000000000400000000001000000000004000005500a800000000001000000000520000000000400000000000400005500a9800000000520000000000400000000000400005500a9800000000520000000000010000000004600005500a980000000052000000000001000000000004000000000010005500002a0000000001000000000004000000000010005500002a000000000100000000000400000000001000000000004005500000a8000000000400000000001000000000001005500000a2000000000400000000001000000000001000000000001055000002220000000000400000000000100000001192000000000045500000226810000000000200000011900000000000455000002268100000000000400000000028000001194550000022681000000000004000000000010000000005500000a2200480000000000000001182280000011902a00000119405a00000000104880000005500a12a00000004200000000004680005500002a80000000001080550000022285500a8800001008000000045a200000001059a80000000000420000000000006001058a00000020000000001
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 16 0x750004b275b276b273b25ab26eb26eb264b26700750004b274b277b271b25eb26cb26eb265b26600750004b274b276b274b25bb26db26eb265b26600750004b275b275b274b25bb26db26eb264b2670000000000000001b279000100000000000000000000000000000001b2790002b2790001000000000007b2770000b27a0000b27600010000b27900040000000000000001b27a0000b27a0001000000000007b2770000b27ab27ab279b27ab27ab27a00040007b2770000b27ab27ab27ab279b27ab2790005000000000001b27a00000000b27a0002b279000100000000000000000000b27a00010001b27a000000000000000000000000000000000001b27900010007b277b27a0000b27ab27ab279b279000100030007b277b27a0000b27ab27ab279b2790001000300000001b27a0000b27a00010001b2790001000000000001b27a0000000000000000b27a000100000000000000000000b27a00010001b27a000000000007b27600000000b27ab27ab279b27a000000030000000000000000b27a000100010000b27900010000000000000000000000000001b27ab27a00010000b27a0001000000000001b27a000000000000
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 16 0x35fc00009d8b889b73aa5eba49ca34da1fea0afa000000000000000000000000000000000000000000000000000000000000000000000000000000007c75000015362a6c3fa354d96a0f7f45947ba9b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b27100000046008c00d20118015e01a401ea023000000000000000000000000000000000000000000000000000000000000000000000000000000000362e00009c2d85de6f90594242f42ca61658000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f2200007274326ea4e264dc24d5974a5744173ea58d00005a8302895d0c05145f97079e62210a2899a30000ade9a957a4c5a0339ba1970f927d8deba29500006f4a2c1b9b6558351504844f411eb069237800006cad26de938b4dbc07ee749a2ecc9b7938b800008a6762533a3e122a9c90747c4c682454
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x246d23491948c245d22c91548a244d224911488243d21c90d486242d2149093851c24e107073831c14e087033811c04e006ff37f1bf4df84fd27e13ec9f44f927c13dc9ec4f527a0bd45e82f31790bc45e02ef1770bb49d44e91750ba45d00e9074039c1cc0e5072038c1c40e1070037c1bc0dd06e036c1b40d906c035c5a82d31690b445a02cf1670b345982cb1650b245902c71630b145882c3161030c1840c106002fc17c0bd05e02ec1740b905c02dc16c0b505a02cc1640b105802bc15c0ad05602ac1540a9054029c14c0a5052028c14429f14f0a7453829b14d0a6453029724a124c9244912481a34d1868b3451a24d10687343220d1046833411a0490448133f19f48fc47d23e11ec8f447923c11dc8ec47523a11cc8e447123811bc4e026f13709b44d826b234119c8cc465232118c8c4461230117c8bc45d22e09744b825b12d09644b025712b09544a825312909444a024f127093449824b12509244902471230914488243121090448023f11f08f447823b11d08e447003901c00dc46823311908c446022f11708b445822b11508a4450227113108c844421210107c83c41d20e106c83461730b1854c286133091844c2060f30718350148094042815408805402200d0048014001ffcffc7fd3fe1fecff47f93fc27d53e89f34f927c53e09ef4f727b53d89eb4f527a53d09e74f327953c89e34f127853c0bdd5ee2f6d7b4bd95ec2f5d7acbd55ea2f4d7a4bd15e82f3d79cbcd5e62f2d794bc95e42f1d78cbc55e22f0d784bc15e02efd3809bf4df26f53789bb4dd26e53709b74db26d53689b34d926c53609af4d726b53589ab4d526a4f547a93d426953489a35d02e7d73cb9d6cd3665b30d976cb3655b28d936c93645b20d8f6c73635b18d8b7c43e1df0cf857c23e0df04f817c03dfdefcf7d7be3dedef4f797bc3dddeed1738b945c62e116f8b745b62d8f6d7b63daded4f697b43d9deccf656b33595ac8d636b12d8d6c4b615b02d7d6bcb5d5ae25752b895b4ad25652b09573ac25552a89534a925452a094f4a7253529894b4a525252909474a325152889434a1250528093f3a01cfce7c73d39e1cece7473939c1cdce6c73539a1ccce647313981cbce5c72d39624a52509274932495248923491248524091f48f24752381c90d885f02e616e0b3057c28e11108103e01da0ea062022810e083039818007400e
def alpha (i : Fin 10) : ℕ := alphaCode i.val
def beta (j : Fin 510) : ℕ := betaCode j.val
def colour (e : Fin 10 × Fin 510) : Fin 4569 := Fin.ofNat 4569 (alpha e.1+beta e.2)
def pivotCell (g : Fin 4569) : Fin 10 × Fin 510 := finProdFinEquiv.symm (Fin.ofNat 5100 (pivotCode g.val))
def freeCell (d : Fin 531) : Fin 10 × Fin 510 := finProdFinEquiv.symm (Fin.ofNat 5100 (freeCode d.val))
private def opposite (d : Fin 531) : Fin 10 × Fin 510 := finProdFinEquiv.symm (Fin.ofNat 5100 (negativeCode d.val))
private def forward : Fin 4569 ⊕ Fin 531 → Fin 10 × Fin 510 := Sum.elim pivotCell freeCell
private def backward (e : Fin 10 × Fin 510) : Fin 4569 ⊕ Fin 531 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<4569 then .inl (Fin.ofNat 4569 i) else .inr (Fin.ofNat 531 (i-4569))
private abbrev pivotInversePred (i : Fin 4569) : Prop :=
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
private def pivotInverseUntil4569 : CriticalFifthIdentity.Read pivotInversePred 4569 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil4550) 19 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 4569) : pivotInversePred i := pivotInverseUntil4569.holds i i.isLt
private abbrev freeInversePred (i : Fin 531) : Prop :=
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
private def freeInverseUntil531 : CriticalFifthIdentity.Read freeInversePred 531 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil512) 19 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem freeInverse (i : Fin 531) : freeInversePred i := freeInverseUntil531.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 4569 ⊕ Fin 531) ≃ (Fin 10 × Fin 510) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)
private abbrev pivotColourPred (i : Fin 4569) : Prop :=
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
private def pivotColourUntil4569 : CriticalFifthIdentity.Read pivotColourPred 4569 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil4500) 69 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 4569) : pivotColourPred i := pivotColourUntil4569.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 4569) : colour (pos (.inl g))=g := pivotColour g
def norm (d : Fin 531) (l : Fin 13) : ZMod 45691 := B510Numbers.data.normal d l
def probe (l : Fin 13) : Fin 531 := Fin.ofNat 531 (probeCode l.val)
def ch (c : Fin 22) : Fin 531 := Fin.ofNat 531 (chordCode c.val)
def cycles (d : Fin 531) (c : Fin 22) : ZMod 45691 :=
  let v := cycleCode (d.val*22+c.val)
  if v=2 then -1 else (v : ZMod 45691)
def arm (i : Fin 10) (c : Fin 22) : ZMod 45691 := (armCode (c.val*10+i.val) : ZMod 45691)
def recov (c : Fin 22) (i : Fin 10) : ZMod 45691 := (recCode (c.val*10+i.val) : ZMod 45691)
private def tree (t : Fin 509) : Fin 531 := Fin.ofNat 531 (treeCode t.val)
private def forestForward : Fin 509 ⊕ Fin 22 → Fin 531 := Sum.elim tree ch
private def forestBack (e : Fin 531) : Fin 509 ⊕ Fin 22 :=
  let j := forestInverse e.val
  if j<509 then .inl (Fin.ofNat 509 j) else .inr (Fin.ofNat 22 (j-509))
private abbrev treeInversePred (i : Fin 509) : Prop :=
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
private def treeInverseUntil509 : CriticalFifthIdentity.Read treeInversePred 509 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil450) 59 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 509) : treeInversePred i := treeInverseUntil509.holds i i.isLt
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
private def forest : (Fin 509 ⊕ Fin 22) ≃ Fin 531 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)
private def height (v : Fin 510) : ℕ := label v.val
private def stop (v : Fin 510) : ℕ := finish v.val
private def parent (v : Fin 510) : Fin 510 := Fin.ofNat 510 (parentCode v.val)
private def prev (v : Fin 510) : Fin 510 := Fin.ofNat 510 (prevCode v.val)
private def jumps (v : Fin 510) : ℕ := jumpCode v.val
private def child (t : Fin 509) : Fin 510 := Fin.ofNat 510 (childCode t.val)
private def down (t : Fin 509) : Bool := downCode t.val==1
private def head (d : Fin 531) : Fin 510 := (freeCell d).2
private def tail (d : Fin 531) : Fin 510 := (opposite d).2
private abbrev heightInvPred (v : Fin 510) : Prop :=
  Fin.ofNat 510 (dfsCode (height v))=v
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
private def heightInvUntil510 : CriticalFifthIdentity.Read heightInvPred 510 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil450) 60 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 510) : heightInvPred v := heightInvUntil510.holds v v.isLt
private abbrev childInvOkPred (t : Fin 509) : Prop :=
  Fin.ofNat 509 (childInv (child t).val)=t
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
private def childInvOkUntil509 : CriticalFifthIdentity.Read childInvOkPred 509 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil450) 59 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 509) : childInvOkPred t := childInvOkUntil509.holds t t.isLt
private abbrev verticesPred (v : Fin 510) : Prop :=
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
private def verticesUntil510 : CriticalFifthIdentity.Read verticesPred 510 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil480) 30 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 510) : verticesPred v := verticesUntil510.holds v v.isLt
private abbrev edgesPred (t : Fin 509) : Prop :=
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
private def edgesUntil509 : CriticalFifthIdentity.Read edgesPred 509 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil480) 29 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 509) : edgesPred t := edgesUntil509.holds t t.isLt
private abbrev treeRowsPred (t : Fin 509) : Prop :=
  ∀ c : Fin 22, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 45691) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 45691) height stop child down t (tail (ch c)))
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
private def treeRowsUntil509 : CriticalFifthIdentity.Read treeRowsPred 509 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil504) 5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 509) : treeRowsPred t := treeRowsUntil509.holds t t.isLt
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
private abbrev oppositeOkPred (d : Fin 531) : Prop :=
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
private def oppositeOkUntil531 : CriticalFifthIdentity.Read oppositeOkPred 531 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil480) 51 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 531) : oppositeOkPred d := oppositeOkUntil531.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 531 → ZMod 45691)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 45691)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 531) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 510 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 510 => Fin.ofNat 509 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 22, arm i c=CriticalFifthIdentity.fold 531 (fun k =>
    let d := Fin.ofNat 531 k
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
  ∀ j : Fin 22, (if c=j then (1:ZMod 45691) else 0)=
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
theorem chordEq (c j : Fin 22) : (if c=j then (1:ZMod 45691) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j
private abbrev normNumeralsPred (d : Fin 531) : Prop :=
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
private def normNumeralsUntil531 : CriticalFifthIdentity.Read normNumeralsPred 531 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil528) 3 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 531) : normNumeralsPred d := normNumeralsUntil531.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 531) (l : Fin 13) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 510 → ZMod 45691)
    (zero : ∀ g : Fin 4569,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 510) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 45691) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e
end B510Physical
namespace B510Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 510 → ZMod 45691)
    (zero : ∀ g : Fin 4569,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 13 → ZMod 45691,∀ d : Fin 531,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 45691) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col
end B510Physical

end

section

namespace B510Physical
open CriticalOrbitVerifier
def chart : Chart 45691 10 510 4569 13 531 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity
end B510Physical
namespace Friedland510
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
local instance : Fact (Nat.Prime 45691) := ⟨by norm_num⟩
private abbrev projectedColor (d : Fin 531) : Prop :=
  B510Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=4569) B510Physical.chart.α B510Physical.chart.β (B510Physical.chart.pos (.inr d))).val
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
private def colorThrough531 : CriticalFifthIdentity.Read projectedColor 531 :=
  CriticalFifthIdentity.extend projectedColor (colorThrough512) 19 (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
private theorem colors (d : Fin 531) : projectedColor d := colorThrough531.holds d d.isLt
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,510,4457] 4569 :=
  B510Numbers.rank_from_chart B510Physical.chart colors (fun _ _ => rfl)
end Friedland510

end

end CaseTop510

namespace Friedland510

theorem rank : Arxiv.«0805.3777».IsGenericRank [10,510,4457] 4569 :=
  CaseTop510.Friedland510.rank

end Friedland510
