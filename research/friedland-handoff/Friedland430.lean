import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Generic complex rank of 10 by 430 by 3766 tensors

The finite-field tangent certificate uses a cyclic character of order 3852
in the field of order 3853. Colour pivots reduce the two factor equations
to 448 free cells. A spanning forest on the 430 columns reduces the
remaining equations to ten signed normals.

The ordinary evaluation matrix has 44 vector coefficients of dimension
ten. Ten packed rows recover the highest coefficient. Multiplication of
these rows by the character nodes recovers each lower coefficient in
turn. An eight-row annihilator and a checked 40-by-40 inverse finish the
five-group packet. Seventeen width-219 packets and one width-43 packet
span the tangent at exactly the parameter-count ceiling.

The main theorem is Friedland430.rank. -/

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

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage0 : Array ℕ := #[
  0xf0cf0cf0c000000,
  0x1001f0cf0c000000000000000000,
  0x1000f0cf0cf0c000f0cf0c000001,
  0xf0cf0cf0c000000000,
  0xf0cf0c001001001001001001001000,
  0x2002001000f0c000000,
  0x1001001001001000000f0c001,
  0xf0c000002002002002000000000001]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage1 : Array ℕ := #[
  0x1000f0c000000000000000000000,
  0xf0c000001000000000001001f0c000,
  0x1000f0bf0af0af0bf0c000000f0c,
  0x1000f0cf0cf0c000000000001000,
  0xf0c000002002002002001001000001,
  0xf0c000000000000000000000f0c000,
  0xf0cf0cf0c000000000000,
  0xf0c000000000000000000001000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage2 : Array ℕ := #[
  0x1000000000000000000000000000,
  0xf0c000000000000f0c000000000f0c,
  0x1000000f0c,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage3 : Array ℕ := #[
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage4 : Array ℕ := #[
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000,
  0xf0cf0c000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage5 : Array ℕ := #[
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage6 : Array ℕ := #[
  0xf0cf0c000000,
  0x1000000,
  0x1000000000,
  0x1000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0c000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage7 : Array ℕ := #[
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0x1000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage8 : Array ℕ := #[
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000f0cf0c000000,
  0xf0c000001000000000001001000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage9 : Array ℕ := #[
  0x1001001001000000000001,
  0x1001f0cf0cf0cf0c000000f0cf0c,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000,
  0xf0c000001000000000000000f0c000,
  0x1000f0cf0c000000000000001000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage10 : Array ℕ := #[
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage11 : Array ℕ := #[
  0x1000000,
  0x1000000000,
  0x1000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage12 : Array ℕ := #[
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0bf0cf0c000f0c,
  0x1001000f0c,
  0x1,
  0x1000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage13 : Array ℕ := #[
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0xf0c000001002002001001000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage14 : Array ℕ := #[
  0x1001001001000000000001,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage15 : Array ℕ := #[
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage16 : Array ℕ := #[
  0x1000000,
  0x1001001001000000000,
  0xf0cf0c000000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage17 : Array ℕ := #[
  0x1000f0cf0bf0bf0cf0c000000000,
  0xf0c000002003003002002001000000,
  0x1000f0bf0bf0bf0bf0cf0c000000,
  0xf0cf0c000000,
  0x1001000f0c,
  0x1,
  0x1000000000000,
  0x1000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage18 : Array ℕ := #[
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage19 : Array ℕ := #[
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000,
  0xf0c000001001000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage20 : Array ℕ := #[
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1001001001000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage21 : Array ℕ := #[
  0x1000000000000000000,
  0xf0cf0c000000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage22 : Array ℕ := #[
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1000000,
  0x1000000000,
  0x1000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage23 : Array ℕ := #[
  0x1000000000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0b000000000f0b]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage24 : Array ℕ := #[
  0x1,
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage25 : Array ℕ := #[
  0xf0c000000000f0cf0c000000,
  0xf0c000001000000000001001000000,
  0x1001001001000000000001,
  0x1001f0cf0cf0cf0c000000f0cf0c,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage26 : Array ℕ := #[
  0xf0c000001000000000000000f0c000,
  0x1000f0cf0c000000000000001000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage27 : Array ℕ := #[
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1000000,
  0x1000000000,
  0x1000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage28 : Array ℕ := #[
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0bf0cf0c000f0c,
  0x1001000f0c]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage29 : Array ℕ := #[
  0x1,
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage30 : Array ℕ := #[
  0xf0cf0bf0bf0cf0c000000000,
  0xf0c000001002002001001000000000,
  0x1001001001000000000001,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage31 : Array ℕ := #[
  0x1000000000000000000000,
  0xf0cf0c000000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage32 : Array ℕ := #[
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1000000,
  0x1001001001000000000,
  0xf0cf0c000000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage33 : Array ℕ := #[
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0cf0cf0cf0b000000000f0c,
  0xf0cf0c000000,
  0x1001000f0c,
  0x1]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage34 : Array ℕ := #[
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage35 : Array ℕ := #[
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0xf0cf0c000000,
  0x1001001001000000,
  0x1000000000000000000,
  0x1000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage36 : Array ℕ := #[
  0xf0cf0c000000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage37 : Array ℕ := #[
  0xf0cf0c000000,
  0x1000000,
  0x1001001001000000000,
  0xf0cf0c000000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage38 : Array ℕ := #[
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0xf0c000002003003002002001000000,
  0x1000f0bf0bf0bf0bf0cf0c000000,
  0xf0cf0c000000,
  0x1000000,
  0x1000000000,
  0x1000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage39 : Array ℕ := #[
  0x1000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage40 : Array ℕ := #[
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage41 : Array ℕ := #[
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000f0cf0c000000,
  0xf0c000001000000000001001000000,
  0x1001001001000000000001,
  0x1001f0cf0cf0cf0c000000f0cf0c,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage42 : Array ℕ := #[
  0x1001001001000000,
  0x1000000000000000000,
  0xf0c000001000000000000000f0c000,
  0x1000f0cf0c000000000000001000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage43 : Array ℕ := #[
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1000000,
  0x1000000000,
  0x1000000000000,
  0x1000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage44 : Array ℕ := #[
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage45 : Array ℕ := #[
  0x1000f0bf0bf0bf0bf0cf0c000f0c,
  0x1001000f0c,
  0x1,
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage46 : Array ℕ := #[
  0x1000000000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000f0cf0c000000,
  0xf0c000001000000000001001000000,
  0x1001001001000000000001,
  0x1001f0cf0cf0cf0c000000f0cf0c,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage47 : Array ℕ := #[
  0x1001001001000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage48 : Array ℕ := #[
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1000000,
  0x1001001001000000000,
  0xf0cf0c000000000000000,
  0x1000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage49 : Array ℕ := #[
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0bf0cf0c000f0c]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage50 : Array ℕ := #[
  0x1001000f0c,
  0x1,
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage51 : Array ℕ := #[
  0x1000000000000000000000000000,
  0xf0cf0bf0bf0cf0c000000000,
  0x1002002002001000000001,
  0xf0c000001001001000000000000000,
  0x1000f0bf0bf0bf0b000000000f0b,
  0x1,
  0xf0cf0c000000,
  0x1001001001000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage52 : Array ℕ := #[
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000,
  0xf0c000001001000000000000000000,
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage53 : Array ℕ := #[
  0x1001002002001001000f0c000,
  0xf0cf0cf0cf0cf0c000000001000,
  0xf0cf0c000000,
  0x1000000,
  0x1001001001000000000,
  0xf0cf0c000000000000000,
  0x1000000000000000,
  0xf0c000001001000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage54 : Array ℕ := #[
  0x1000000000000000000000000000,
  0xf0c000000000000000000000f0c000,
  0x1000,
  0x1000f0cf0bf0bf0cf0c000000000,
  0xf0c000002003003002002001000000,
  0x1000f0bf0bf0bf0bf0cf0c000000,
  0xf0cf0c000000,
  0x1000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPage55 : Array ℕ := #[
  0x1000000000,
  0x1000000000000,
  0x1000000000000000,
  0x1000000000000000000,
  0x1000000000000000000000,
  0xf0cf0c000000000000000000000000,
  0x1000000000000000000000000,
  0x1000000000000000000000000000]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def ordinaryPhaseNode (i : ℕ) : ℕ :=
  CriticalCyclicPacked.digitB 12 0x95b3da059c71385af5b1cddba116a2993a7f0df98718c95c5da0e567a4d43acdb42566fdaf700fef38340d5494b218ce7d1d8baa4eabeb634e650b22ace85d794bf3762241a24e884ea285aaf6918202febdfc8965e90893b00ecf37a86cc34535d636449ba3cf11d42da0137e6a647139d0c174216e461e170d9059725aefdd2764d291495d2195a1daeda35b236331884a5332d084823bfca5572d19cb42e9aad0c5d45678950015e7aaacc9b533e2351317f813d1de7cd58b87486d97a5a6240824dfcae11362eb98389972cea9ab6584981499614b8a818509451c9624411711f2126723e1e591386eb5115441e9ec0b8f30b7c5498414afee0f3bab9a9fedc9e3c36c61cc7dc78278ec9741b82725152dc443c0b05d55f23be48dc2e4fa46b46216fb9050b851dae5633b519a742d82b5fc66b9f9ff0bcec8c8276b5340036001a4c353ed83f7c8a985b88262efbf945558947475565b3081c52f46ec7115d0aff1024465a3b4d6801c76f4804a3086eb7a632b569736b3d794be4d31acd2884d5ae333c84b6b64c32289e21f258afdc0f32e284bdea895d2eff21a765841bc8bb0bf25621b510ed39c33efa7274a97fa53d2f6aec8298efd9d17d976cb30101e68c09eb5e33d8b66b59066857aa1bdc6894babe0e896ea3114b87e0d713cb07343d2b0661f0850dc51ec6882653215c72585b8152501dcd90cf7a17d9e7ef04c1aa2188834655d6c2d5fcf25a864093c20ed7f1b181bb095f59be6319568e7caac2ac0723bd31b40a9a9b893e60ee974d0ab9b84b251c1a014bc0d3094a095af533d1057479bae6b365a74408b0805c308fa58378140dc0ba3b0542710c9aae49152172aaa999e2656e341e0e447a4489a3db9c569b9b3e34d450a961b870eedd1e8e1eb774d9252b55533a1788ebd9c2b8c97df3356384c665d9856aa i

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packOrdinaryPowers (node : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packOrdinaryPowers node n (x*node%3853)) <<< 12)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def phaseWords (i : ℕ) : ℕ := packOrdinaryPowers (ordinaryPhaseNode i) 44 1

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def annWordsPage0 : Array ℕ := #[
  0x148b3127019fb266a90880e62458574b2da5c8d50cd2b82a70c5a613490836807f76b06596b5866134d17c97071dcfe534f4b75761a0202d9b3de1b7f1219ddcdbb1e5049e07e59ea75a7e9a541f1587ae9826979ed27d431433738d1587f2b06e2411484ad22ec7002c6d98978a667d0861188383fdfe5b3d0d5476d63b462c65e74502eb66d161f772e4600197336524b01f5dd05822b46bf505658943262e085f5cddb02649829c7106bba51939ccb56a9dc2e1691243160d7de114d99c6e74c2902a795903dfd1745270aa1311690ec6d5909c6d42789262b451c481924dc6aa19ae598b58e6fc5d5a2474ad66282af1c65d4c51b8d20ff98353287d5342734b65b4ccb1b288403cc227ee58815b89c8b78e453c84280fd5392d11b5d98071d3a0a427c2eaf866eeaaec3ce2d1adfea273d97c67e069e57a586efb0a849f5a9163d26eb7bf65a044daa5450e16a292f4cd79999754e935358c820ad5dc26f90a8a41bfbadb7031769b721c9d1897b226961606fe0ca6184c91a7a5fbdd649dc5b65339169cfdd8d6139b4501a298826417f7c621da15248eeb8a90745d28aa18b7bda8cbe124facdd7c7e899d0759dedb7ac38ba69de9080ca55fc995ae8acb157503ad854aa589cdf53bf33ce168ae19f891d3856cbb234d7708e0218ebe6425566d66ca0ea997a0415fdb6ef317fdb1a6ebe05fb90ae758af2bd88abb575839f4fe68144d68f2f6a9e20632525b8336dab7065ea1309c5eb491013c34d22d9de14361a466b01262ebb349a24abe6480c56c6ea4cca87d563d419888aa5a1a18d993b61b679f03379a592994f2bd141f95183957ecc1add271a7890b5a24846b1c016d286d56b114cd1be41d790b83c1ba1283faabf3f530410612e024e8d6b4194991cb17e972cb2689831527d69ce5648f,
  0x100054f1125ea5dc2965d2d7770310ded67044d13b86c09d791e38ab1e7f47000f15e922fc7fbcedec46cde7631bca45704e0c9a9ba515b7190efa5e1b8372864eaad3a253a2e9b9b9d24108883c07e0aa9816a0b52e4a4c29117adf258b6238b0299acc917ddb8fd4416e8fe2ab8a9ea39bbcb8c047ad02e25e2de130c2a2e9206b22b0c6e888ad0a3de7a38acc857a1d226162357dca0f722d3d4109d3a58b1f48128506f8e23171df1867f2e4710d73baa60ad06b7ccb022e4e11a8f13a9380ac55fdcea89d6861cabb57dbbe7f12aa273d2b2c87645ecc34b60192d64410ef54b24e95573f6431c82e903fb07993a1d485d3fbb92e7001cb4006c7fa68b3a9b4784a5fbcafce075c7fddec4858fad2fb0b886e833589d3abe5c930ae9f8513294dc2e2e7edc514ddf0d74c46c9c395dd920ae8850e8ee83b3975416384273b7a955d91f26f583161aee15fa83d5072db2077b0c2f12d38168612e7e4828af08c73cc8ae2db5d9c6fa40552d2b36a93138e6e8e27e0d6fa6fcc232bb177c8971b20dee8639577638e00285bca4d5e71cb6a5b185896b5e31302310a022c42a715529056513fc502d0acbbabf3a562175296ac4c4a49e7ac0a841217c47a4dc5a5808fbeea67d79d6114d261ecc6c093dcd7438053548e5e86206f85480f859d83905a1ecb8e07ba23546f1614700ceb10c11269999b8bf5fc03d8cca4046d5b33b143e45d0e86109f4932957bcbe50bf7576a654a9196ad5798db83850ba4e206d17b2e2a6415b9381d95bd7c3693e340ee73eeaddef195b31035b25567683c53a32e77b8d7ed53dcbb460e1064ff0326d1afe37a028b6152146774bab54b8e30ebc4479d99ec42c1bbe3e86b63b2eeb403fc2384da5c6b9b4b8dd2bbd116268132d3479a5dbe96cbb7a6fba2715f71b023c9e6d0,
  0x1000000256160149ab2eac2261829e8bf26b7604dd9cb8b65761e66e25665826cad699a26c0ec470a9c129fbe485a3ae253e99f5934970a4972a257dd3322645edefaaece383b379cef7c6531aa66789eacb52a6704c87b185bba9f797fa9e8fd30280d4c319b27c9d836e8eca5fee190b8adb5b9e15540f7330738a0ddddcf79c281d6d9dba7e768ae1757e1a83c644b3e4a3539cad896aeb796ac3e9eac273f68a00ad72b84585f25bd61083602bff23d05704eb4d0eb2b28d996136d8422c0445aa5379dfab8bdd909ece3bc9a3915f789da70ea9236d76d69c2e247dbba6ca04a7c9f787d5d987c03924a5a5f77bda63b6c493466587ce4b760a25bf0a7c187943e86f7d142a6b898c8172a21c9094f5f62f17314ad59ebe211e6823924b7927650e5ccb29f4df36e655839b59d4c0491ab9a6ae4cd59a770ba1c38f56686df093a7500def2e812b2deaba3efc79b0f998ecba0a8258ef22c8e1750516faee669348926d61caa9a21aa2c9084e473f1be9ccdb7851708ca4236b4589463f71737b04905661bc3cbe39815e5d4080c8eee422378661657a1420b4aa1855d71c61dece296139754b529cd14206a8b52c9939bc186c555bc3d66b62d2843ac0062345b0b1a2f40b04d9a8b7dca8fba5aa76b534a0a32985cee880fdcf91138f760e4343e171f6210a093426e65e019bd1eb2d9118a716e0ec1fbe59ef7dfbf676e0a8758cfb957b6f6722ef5b03ad95917aeafc2ed0349cdd3e9bdd2710ba4b18ec7d7724c9aec6588d9d9b194788e9b7e1a545b5ac6a63253e8c7cd670dc87bb5dce803241d46c79b107531083d576d62b95ac0c41632d07a53c94ee7d1a5c00d70cdb5e552324a4e2e930adc243a925255524e61efc9fde499b10322666f4de8f1b54e56e8ae847cb572893da2a034a28ff479ee0973,
  0x1000000000207cb49b56be67c8a5b6d0a4aaab2524f71cd8dbb7b3b9cad33e60295d364fe4fa6b62d3169419c91c45dab87ec2eb2f4b8bbb78d9187667d3c681c1b7dab4a4acb3a3e154bdd0fa1bac96e1ed83449b648b68b1af658dc0c1e4e87410d04b8c0cb836a2ed24b7e01c8da2abd776923a9a397ef668d986342ef25a1dedc4a51b8a8811865cf9a146ccec07b5f724d6a4c05ca9ce25eb3316b41baa47cb8d3c6b238c7cd9126d6a5c897667b827a366acc91e02295d7c0251dd4f7312521602ae348822650a3a739b39c19e10d21a612994c89b268df0916eed7a1833a14877eea65af1694388884bf797561dc0d238e05ae5e9b43415bd22a232944fbf12404f00152f9a5ec33c6e5211fa5828df9b3c6ce103453bbe3c9314542102e203334f3d12c59addaba0d7083758399e5a410f11bf21db33ad8d7ca8897d029da8b91961353a1cbfa9d503039e364e12c70e142f2a0787b8d472ab7a2a9cc97c50c0ea2cb19a92e984576166fac57e0aed7be2cb91a0ed4c8a4a099bd10db28d5d1e38184c83c2dab55d93de2ee0c263e9e82a03881f3612d5e80dcf6c2315f8804d8ee0bc6799e84ec0c9bca2d9c67312e5acd45cad8d38dbecf741698636480412c29274458d1a06a0aad314e47bee0867a5f665fc586493af05facbdb825e7ce307dab41f3642181eadce03834da629260069081a26328c8ce078a5f4ce5448a343db52da0c82c45f67f7e660cdb256fd6a231b05b7a97950772d9d3e5cb0abcbc8a620742806da4de07231cde24bb93ee5955e99e811162a57ce18d92366a85c937a09ee90943f80a3eac68ebb97721e6990cb16eb028852c70dac51a1c6ddedba053cbc94da7150f076c7bd2a1c3a7a235d10756593123637c96003d1c4b5fa5e0590c15e7befb340978908723c027b68fac9aa6d,
  0x1000000000000314b5d71586204aa8e96765c8a90ba0fccc54af20abc07315530b85cbeff81f22a20dce66c79e3a556b2f079a8355a4293557663e06d2348f3d8c9806945bd8ff2867a293b7b21050e7b4e1d836f707a8cb24059d525adb229c606032b3436f7c79c9473c308daf97b2f71a12cf1c31cb57c079e2a54a605dc169112ebf95ea96c8e468a51b351af09a1546d58389c466b66ae02933cc033bb23ca790f4d38073c610864ac3c6c1bcddda29e90eb595ab1bfca9619fb246e083d2e894266054fe9483428bacf77a89319ce1bb77a420b1c00ecbbc6bb6e821dc2310848b6515a920f30d33acc241b7231339adee53008aed8e5b4ab65bc244d1e1c891df45755ab5d2d4572e0209540b2a6eed0eece07c4d4537c91edce8ebc78b1edf04e6e6f15ba2ebf5518472e5e9de7e8ef0767073b525c14fc3c52dbe0d1c6bbe7d08f2825cb373fd032f5d40bc59fd20d6bd2b96e4630733295ce013bd101735dd04ad9ac53d4713a885a3f4d7e185ce0c5cd018cb84b3281c310a06efedcba1337d4d593077c81260faaeb75494716d9d18a2b80b3c8808600dc55258e3e41e5a286fe3118da1ece02bec2e1f0edc51187f7364ccaef78f6eb8451fd8512326c6d68146d3627a53ea3647f3f225a4ae62548fc55e7cb4e748aa6eb0bf86769d87afbedeff1db70e9265f6422b01724550ba19c81b14f352416ea72db2e50e3c0eee57d06acf2bb99059616cc9d69ea2f3f16ab6ce6915a46cfb2ccdb6de7f049e7e1458363490046455377a70025e5a53aeb2a6e88eb23e31e20c0565f88bc0e3f0646792115be167c8fd2402f1dc1f05d051c1da276a53f6ef37649617e5c152e6db3c57d88d4d78ec8c94a0c8ceac6a3480ab57380e2ee7de517218c1d4e857a181732ba5729f3e1f980ced905ac17335372a16b0114,
  0x1000000000000000cfd3492839324647078f38a54a825c4058ee8f2098b5aaa488b8d7a57675231745515b49af6dd61ef080ede9ab6892e0edb2ec3f58f5196b3a383c1dd45ab82849abd3e17abe5cf795adb238692c9feeb0d5ab9258d0d232d621deb59d8dd3d2747c828e4831b0e44ab165a36a1b3e2a8f0a666e6287e983e186a3b7d43dc39dacd66033cd58743d478e215111eb677b528e2acda527978604c96db4a4cc83b2ce92dce21c8f316598de5868d56152645e3c0640adde0405d44e8111885b52550372734d07057a2a0171d4371e3b5d88a52a26331ec9d712d2b62153dab17e6101aad82a2b84cd3df410297b9252711c3b4024e08d5306b26e83f822b9aadae5edb461711c74d64a094032614eb7ae22dbc1c168b478fb57c6358282b07e27b8490e6613c3ea95fbff22866e463155681a87e6fc169be26a57b2faa3e2071b7c6d61636da139e830b6b481939497dabd9baaafd45bff48a7d74115152d1161668b31edd2cb026695b8c2195299c30465fa80088c8064264322b3b19702ea754a3e23b36afb5aae750b2544753b3e5ef029a394a9803f6bdd38d731ba28f33a8b896439be2674818667a01c1bf6200558afa87648a8b67bf796be78b25fed34b6f839bf281ce92c2095c7c0aafd4d1f281db6fe4a4ffb8e06c3a05e69394d11e745c5fa4a068fb54ec9e46a709b3a795f017a9edc7edbf2b29fb6df78dc06c801bd1fd663c0d92b0af90b8236982ebd4d981559b857ded8785bac526359684640bb57aa8cee59b4876b691c3003f667b4073b7c6b1dc725094918b1f1b9994a2e8db2478721c14839b536f31a42c80bcd8b235ff87ca7ab869218043e6826dd1bffc9f6da10208d08986f386d76338941bb6992080b01becce8ca9d39e86e2d53c6d0e1d6a8341096b88174440d476202cf94bcf1,
  0x1000000000000000000b8d69eb9a2734f3231a030086ab0ac5b186c9f382ea5754566e9d32ade465f9d7f2462464f76100b027b34a671ef6518512cc0e95c653b7155637480e5cc27a05829bbf1dd8f355aa6477975250533e1bf76b37e3cc1dada84620d003d623239c0dc8834c282b83e8b0d9d9849e375eb0975d234e8ab412b2d8a4b72fcb15f17b8a46c9ce11994d5076603b0e43ff474b85ca2972ac9390aefc5723d0017235442f245944297d93748f93d8a45b6efd4c9257d5ebca9a672859b50f43d06a74e5a9ed8082238d4fe772db93eaa4ef5c0e4be552221b5c6e5f0715907aafb2e34531155d5d36da072ed6ec09a8a62454fde0bdccfd4320da55f981e51ba3b4a54204d828e2f229492735b0fc260aaaba902d6044a0c7bba7f37a347e754a7bb3f7c67efd9b360b8facdb0941f5f55b3abf9cbc255c75dc149d86dbab01c2d66fd28cb55d4b2b6159ec6197bfab818ff00e7bc5598ae3c104a21765b5436ebf43a79c3529a41747ca9c422ceab628fa75d8b3f7d252db6b926e79e1367b79e33592fa4ce1acc3fcfbb22dc7ebb25e32759d86b0ad8030bd2991d77b2328a20683364de232cd7a118405410c62cc90df7724934f947e732d9fc1a5b3672bc371059a979e05123658a4f60b9dd44a52ca13a1511624b66369988e5787ca8a0621dc5da35a580c8bb88ec96adbd5345fa6c9d25bb9d534e552ebbee776a90a1d03b3b92c7b880d05832085824894183288ad9485b5c1f08bcb6b08f844b9671b4513a63632dbbb1333a0eb64615c739ca6281b3e3e1027595880af9e8a08e1576eca8528798d65084392b859f50a1373c1106256c7562284e9e512fb0da6d84e543fefe00410be04a95908ba766d120e47d6d0a066dc00b540563ccc65c66ee6576a8f95d4a0eafc138c4d98b2c1d810eba0dfb723eb0,
  0x10000000000000000000009163f265eee96a34004b5e1acaf66485ecba7b864384ce0e6b8c27def06b36548d9ac9918a12fb841e6e1892c748a48dc0cbae0b9d56cc3365601813cf2a38b71b501b38c790beef3a31803c3840a755e224f260448e7c8ff810435e46763c528cd5d814f91188503031144d9c5377c1b834eb09c4eaba35dc953ed7f5d92e0eb9b8cea94d1034dc91492cd24599398db53e8900dbf72540767ef043a26e9c94f792d8c8198b06e72dd5f17708af1c20959cc18e754a188650daab9672eae5e1862060b58bbf35f0675d34c52942792ae826373833007335a0a9757b764a3f45ae2e33cfcdabca6e5bd96ffd2a359b32beb740a8f6cf2cfd6db489013d9ddb8051ca23495cee20ab07610679460324375469867fb015e9c6a5d869aca5791744d37d8a9c29904bfabb7d42a834c7e09216b8e5b9477229c3d3d3ec21ea6e9ebbc081e8c4dcd8611b2aac0c2b509c0efc289d9f98f65c6de8f2b62e6d9f0b401ffa023690368080d06cf80ae775578415d6b4d6b889f94568809d31999ebf62884221c738b8cdeca0fea253842b46cf46d3a33a92a617d63f76498526cb8c7abd558c6562ee98babd2da61a85009cf57073a9559baa938d1c651c74f09a7008077958b167a1d1f6d457d5aa74092d82f825d984a211f6f3ec3581052b91be3ef0243ec9dc570578e0bc4880ab72643da3a03c0361ca7de6070a011dc346644d87b432a5e88700b4a05c733724736cfe148cf38f7671b08929b6d2f2bec090b694cbda399dd69c722f61ad6d8ba7e7b4e3e36e6d487a3e304e5903e5b1f11852d9e72202cbb5e4e9f7c8365dc92d1a290d78d01641a4a9e66243f1f915279f72c348d09bee9a18ff32dea1e50b97129b4eea782d72328f188508efb18fbad6dadae282e6b32f0a399edd49e16706806c65e21fecd0]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
def data : Basis 3853 3852 10 448 44 8 where
  bits := 12
  lane := 45
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x787b4a5a5a59cb3de06f03781bc0de06f7be3df9764bb9e44f22798c3be85f42fa17d845ba9d5be3471a38d94dc2dd9de55eb1edfef677bb445a22d18efbfe5ffa86543a2851428a145829b9bd546aa355931c1fd966cbaec5762bb8e44722398a3bd85ec2f617b84442221188fbce5e7a7a53da25c99dd3e7073839c1ce0e77fa3fd985c49dabe5c72e3979524a99dbc7463a31d915c11d8fe4e727b1a58da4dcadddde75ec1ee7efa77db45d29e1be9474a3a5959c33da06d03681b40da06d7bdb65d39e23e9874c3a61d387043821c10e0877ca3e5979c43da86d436a1b5861bb7d626b1adfcf667bac45622b18dfbf65fba845422a18d7bf25f9a83cc8664332199853bb05d82ec1760bb7e43f21f9883bc85e42f2179843ba85d42ea175841ba7d5a6adaddcf5e01e87eca765b39d23e1870c3861c386843421a10d80db8dd4de2de9ded5ef1efff06783b485a42d216983bba45d22e98fbc04602301907c0a605a89ccbdec6f637b9444a22518afbde5efa7e53fa26513a105082841420a17d7b725b9a63cb865c32e19785242999bc5462a315911c0fd8e6c7aea575a41ca7dda6edafdd05e09e8becc7663b39604b025812c09604b7ac3d61eb87c43e21f89644b9ac4d626b8bc45e22f89e44f9ae4d79f24f9a03c8864432219184fbae5d7a72539a23c9864c32619385042821410a0857c9b6bd3c69e34f92e4979d24e99fbc84642321917c12609a8bccc6663339204902481240920497abb5c5ae2d78f24799c3c6863431a18d84dbadd5de35ea1ed7ef2779b43d2869434a1a5859bb3d606b03581ac0d606b7bc3de1ef87e43f9a64d39f04f827c13e09f7d63eb97c4be25f8b645b9b44da26d8bdbe5d79e43ea87543aa1d5871bbfd666b3ae05702b815c0ae0577b23d9973c406203101880c406203179fb565aba5c52e2978d24699bbc64632319913c106083041820c17e7b7a5bda65cb9de3e7873c39e1cf86e4379a24d19efc7e63faa6553a3051828c1460a37d83ec1f60fb804402201887bca5e5a79cc3de86f437a1bd865bb9d63e3871c38e1c786a4359a1c57db26d9af3d006803401a00d006803401a00d78db4dd2de1de95ed1eefefe77fb465a3a5852c29614b82c41620b88c44622389844c2261138104082041020817c7b6a5b5a61cb7de26f1affd06683ac85642b2159833ba05d02e81740ba05d7b5b61d37e22711b0fd0e687aca565a39ca3dd86ec3761bb864432219893bd05e82f417a0bd7e5b79d43e2871438a1c5869bbbd646b2359933c206103081840c20617b7b625b1a5fcb665bab455a2ad8ddbf5d81e47eaa755b31d1fe1670bb0c5862c38e847423a11d815b91d4fe2e717b12589a4bcac65632b91c48e2478aa4559b1c5fdb66dbaf457a2bd8e5bf9d83e487243921c986bbbc5de2ef8fe47f9c64e39f84fc27e13f8264139904c82641320997d3b705b82dc16e0b77e23f197fc46623a9854c2a615383041820c1060837c83e41f20f9803b885c42e217183fba65d3a7053829c14e0a77da3ed97dc45da9e5beb475a3ad95dc35da1e57eb2759b33d206903481a40d20697bbb645b22d98f3c006003001800c006003001800c0060037883c41e20f17ffb865c3a6853429a14d82db9dd55e31e9fed676bb3c59e2cf8ee4779c24e19f7c82641aa7cda66dabdce5df9e83ec87643b21d9873bc05e02f01780bc05e02f79e3cf96e4b79e24f19ffc86643aa85542aa155831b9fd566abadc56e2b78e24719bfc66633aa05502a81540aa0557b1b5fd3669bad456a2b58e1bf7d826c1ae7cfa67dac5ce9dfbe847423a1957c32619a93cd066833419a0cd7edb7dd45e29e9bed476a3b5961c37da26d1aefcfe67fac6563a3851c28e14782a415991c4fdae6d7af2579a43ca865432a195851bafd5e6afade56fa3e51fa1650ba0c5062838c8464232119813b905c82e41720b97e3b785bc2de16f83e41f9964cb9ec4f627b8c446223189fbd65eba7c53e29f8d646b9bc4de26f8be45f9b64db9f44fa27d8c5be9d7be4472239194fc2e617a92549a2bc9c64e32791a48d9cdc6ddbde65eb9ee3ef877c3be1df87643b9a44d22698bbbe45f22f9903c08604302181847baa5d5a71cbfde66f3b005802c01600b005802c01600b78c3c61e387843c21e10f80e40798a4c59e9c7bdc46e237193fc26613a905482a41520a97dbb745ba2dd8f5c01d87e4a725b19d13e107083841c20e17f7b825c1a67cba65dab5ce1df7e82741b27d1a68dacdceddfde85ec9eebefc77e3bf9664b39e04f027813c09e04f7ae3d79724b99e3c7863c31e18f84e42799a4cd9edc7ddc5e69ebbee47723b9963c3861c30e18784a425999c53db06d836c1b60db7f43fa1fd885bc9d6be3c71e38f94e4a79da4ed9fdc85dc9e6bebc75e3af95e4af9de4ef9fe4ffa06503a08504282141827b9a5cda6dcbdde5e79ec3ee87743ba1dd875bc1d67e3a71db15d11e0fe8e747b2a595a51cafdde6efafe57fa46523a1850c28614382841420a105809b8bd4c6a635393049824c1260937d03e81f40fa07d7c5b69d3be2471238994bc2c61630b90c4862438a845422a115811b8fd4e6a7ada56da3dca5dd9e73ec07603b01d80ec07603b7a43d21e987bbc45e22f18ffc06603a885442a215182fb9e5cfa6e537a22511a0fc8e647aaa555a31c9fdd66ebafc57e2bf8e64739c04e027013809c04e02779a3cd96dc3dda5e59eb3ee07703b81dc0ee0777c23e1977c42621a97cd2669abbce4672339923c1860c30618384842421210980bb8c5c62e38f847c23e11f81640b98c4c62638b845c22e11781240998bc4c6263139104882441220917cfb6e5b7a62531a1fc9664baac5562ab8dc46e2378a24519afc5e62fa9e54fa2e517a12509a0bc8c64632391848c24612381840c206103808404202101807b8a5c5a69cbbde46f2379943c2861430a185849babd5c6ae3579324999d3c7063831c18e0c77ea3f5981c47daa6d5af1cffe06703b085842c2161837ba25d1a6fcbe65fab655ba3451a28d8cdbedd7de45ea9edbef477a3bd965c39da3e5872c3961cb86c43621b89444a225899bd3d706b835c1ae0d77f23f9983c4862431218984bbac5d62eb8fc47e23f8a64539b04d826c13609b7d43ea1f5881bc7d6a6b5ae1cf7e02701b07d0a685ac9cebdfc6fe37f9464a39d84ec27613b82441220988bbcc5e62f390048024012009004802401200978bb4c5a62d38f047823c11e08f7ce3e797a4bd9e5c79dc3e6873439a1cd86dbbdd65e39ea3ed876c3b61db87443a21d895bd1d6fe3e71fb1658ba4c5262938d046823411a08d7cdb6dd3de25e99ed3ef07783bc1de0ef7fe3ff9864c39e84f427a13d825b99d53e3071838c1c60e37f83fc1fe0ff8064039884c426213181fb965cba6c53629b8d446a2358a1bd7d726b9ae3cf867c33e19f85642b99c4ce2678ba45d9b5c61db7e62731b1fd1668bacc5662b38e047023811c08e0477aa3d5971c3fda66d3af05782bc15e0af7de3ef97e4bf9e64f3a005002801400a005002801400a005789b4bd2c69634b92c49624b8ac45622b89c44e22789a44d9adc5ddb5e61eb7ee2771b3fd26693ad05682b415a0ad7ddb75d41e27e9a74db2dd1de15e91ecfeee777b425a1a57cb2659ab3ce067033819c0ce0677ba3dd975c41da7e5a72db1dd15e11e8fece767b3a59da55cb1ddfe7673bb245922c98ebbfc5fe2ff9064839c84e4272139823b985cc2e6173840420210108084042021797b525a9a5bcb465a32d91dc15d91e4feae757b32599a53cb065832c1960cb7ec3f61fb884442221897bd25e9a7bcc466233191fc1660ba8c5462a38d846c23611b81440a205889bcbd6c6b635b93449a24d8adbddd75e41ea7eda76db3dd25e19e93ed07683b41da0ed7fdb85d49e2be9c74e3a795a4ad9ddc75dc1e67eba75db35d21e17e92749b2bd1c68e34792a4959d1c6fdbe6dfaf657ba445222918cfbee5f7a82541a27c9a64daadcdddf5e81ec7eea775b41d27e1a70db0dd0de0de8decdeedefdf05f09f0bf0c7863c39684b425a12d81db95d51e2fe9e74fb2e597a52529a1bc9464a325919c13d906c83641b20d97f3b805c02e01700b805c02e0177923c996bc3c61e30f90e4879ca4e59f9c83dc86e43721b9863bb85dc2ee177842421997c52629a9bcd466a335921c17d926c9aebcfc67e33f9264939d04e827413a09d7d5b71d3fe26713b105882c41620b17dfb765bba645322998d3bf05f82fc17e0bf7e63f39804c026013009804c0260137903c81e40f20797c3b685b42da16d83dba5d59e33ea07503a81d40ea0757c1b67d3a69dad5cf1dffe86743b285942ca165839ba3d586ac3561ab85c42e2178924499abc5c62e3179124899cbc6c63631b91448a2458a9bdbd746ba35d935c21d97e52729b1bd1468a345929c1bd946ca365939c23d986cc3661b386043021810c0860437a83d41ea0f5801b87d4a6a5ad9cf3e007003801c00e007003801c00e00778a3c5969c3bda46d236993bc2461230990bc0c606303908484242121817b925c9a6bcbc65e32f91e48f9ce4e79fa4fda05c89dcbe6c73639b9544aa2558b1bdfd766bbae45722b98e3bf85fc2fe17f8464239984cc2661338204102081040820417a7b5a5ada5dcb5de1e77ec2761b37d22691acfcee677ac2561a37ca2651aafcde66fabe55fa3651ba1450a2858c9bebd7c6be35f93649b9d44ea2758c1be7d7a6bdae5cf9e03e887443a21d186fbbe5dfa7653ba245122898cbbec5f62fb9044822418a7bda5eda7dcc5de9e7bec47623b195fc3661ba9454a2a58d9bf3d806c03601b00d806c03601b7943ca1e5879bc3d686b435a1ad85dbb5d61e37ea2751b2fd1e68face567a3a51da15c91dcfe6e737b22591a4fcae657ab2559a33ca06503281940ca0657b9b63d3869c34e1a785a42d99dc55db1e5feb675bb3459a2cd8edbfdd85e49eabedc76e3b79624b19dfc7663baa45522a98dbbf45fa2fd905c09d8be4c7263939504a825412a0957d1b6fd3e69fad656ba3c51e28f8ce4679ba4dd9f5c81dc7e6a735b21d17e12709b0bd0c68634392849424a125819b93d506a83541aa0d57f1b7fd466a3ad856c2b615b83441a20d88dbcdd6de3dea5ed9ef3f007803c01e00f007803c01e00f78e3c796a4b59e1c77dc26e1af7d02681ac7cea675ac1ce7dfa6fdb05d09e0be8c7463a39584ac25612b81c40e20788a4459a9c5bdb46da36d93dc25d99e53eb07583ac1d60eb7fc3fe1ff8864439a84d426a135821b97d526a9adbcf467a33d925c19d93e507283941ca0e57f9b83d486a43521a985bbb45da2ed8fdc05d89e4beac7563ab95c4ae2578b24599b3c6063031818c0c60637b83dc1ee0f7802401987c4a625a99cd3df06f837c1be0df7f63fb9844c22618b7be25f1a7fcc6663ab855c2ae157832419993c5062831418a0c57e9b7bd446a235192fc1e60fa8e547a2a515a11c8fdce6e7afa57da45ca9ddbe7473a39d955c31d9fe5672bb1c58e2c78ea4759c1c67dba6ddaf5d01e07e8a745b29d1be1470a385949c2bd9c6ce36793a49d9d5c71dbfe66733b205902c81640b20597b3b605b02d816c0b605b7b43da1ed87dbc5d69e3bea47523a995bc3461a30d90dc0dd8de4deadeddef5f01f07f0a785b49d2be1c70e38794a4a59d9c73dc06e03701b80dc06e0377a23d196fc3e61fa9654ba2c51628b8cc4662338a045022811408a0457a9b5bd3469a34d92dc1dd95e51eafede76fb3e59fa5652ba1c50e2878ca4659b9c63db86dc36e1b786243199fc5662ba9c54e2a78da46d9bdc65db9e63eb875c3ae1d78724399a3c5862c31618b84c4262138904482241120897cbb6c5b62db8f447a23d8a5bd9d73e407203901c80e40720397a3b585ac2d616b83c41e20f88e4479aa4d59f1c7fdc66e3af857c2be15f83641b9944ca2658b9be3d786bc35e1af85e42f99e4cf9ee4f7a02501a07c8a645aa9cdbdf46fa37d945c29d9be5472a395951c2fd9e6cfaee577a42521a17c92649aabcdc66e3379224919cfc6e637aa2551a2fc9e64faae557a32519a13c906483241920c97ebb7c5be2df8f647b9c44e22718bfbe65f3a805402a01500a805402a015791b4fd2e697ad2569a3bca465232991bc1460a305909c0bd8c6c636393849c24e12781a40d98dc4ddade5deb5ee1ef7f02781b47d2a695ad1cefdfe6ffb06583a4852429214982bb9c5ce2e78fa47d9c5c69dbbe64732399953c3061830c1860c37e83f41fa0fd805b89d4be2c71638b94c4a62538b045822c11608b7cc3e61f388044022011008804402201178fb4e5a7a5a52da1dc95dd1e6febe75fb3659ba5452a2958d1befd7e6bfae6573a405202901480a405202979bb545aa2d58f1bffd866c3ae85742ba15d835ba1d57e32719b13d106883441a20d17efb7e5bfa66533a205102881440a20517afb5e5afa5e52fa1e50fa0e507a0a505a09c8bdcc6e63739404a025012809404a025799b53d3069834c1a60d37f03f81fc0fe07f7c63e39784bc25e12f81e40f98e4c79ea4f5a01c87dca6e5af9d03e087043821c1867bba5dda75cc1de7e7a73db25d19e13e907483a41d20e97fbb845c22e18f7c02601a87cca665ab9ce3df86fc37e1bf8664339a04d026813409a04d7adb5dd35e21e97ed2769b3bd2469234992bc1c60e30790a4859c9c6bdbc6de36f93e49f9d64eb9fc4fe27f8c64639b84dc26e13782241198fc4e627a9a54da2dc9ddd5e71ebfee6773b405a02d01680b405a02d79db55d31e1fe9674bb2c5962cb8ec47623b8a445222989bbd45ea2f5901c07d8a6c5ae9cfbe04702381947c2a615a91ccfdee6f7b02581a47caa655ab1cdfdf66fbb045822c18e7bfa5fda85cc9debe7c73e39f9564ab9dc4ee2778c24619b7c62631a9fcd666babc55e2af8de46f9be4df9f64fba045022818c7bea5f5a81cc7dea6f5b01d07e0a705b09d0be0c7063839484a425212981bb945ca2e58f9c03d886c43621b185fbb65dba7453a29d8d5bf1d7fe46723b1858c2c616383841c20e10780a405989c4bdac6d636b93c49e24f8ae4579b24d99f3c806403201900c8064032019793b505a82d416a0b57e1b77d426a1ad7cf2679ac3ce867433a19d855bb1d5fe3671bb1458a2c58e9bfbd846c2361937c22611a8fcce667aba55da35ca1dd7e72739b23d1868c3461a385842c21610b80c40620388844422211180fb8e5c7a6a535a21c97dd26e9afbd04682341927c1a60da8dccddede7dec5ee9efbf047823c1967c3a61da95cd1defe7e73fb26593a5052829414a0a57d9b73d406a03501a80d406a0357a1b57d32699ad3cf067833c19e0cf7ee3f79824c19e7c7a63daa5cd9df3e807403a01d00e807403a01d795b51d2fe1e70fb0e587a4a525a19c93dd06e83741ba0dd7f5b81d47e2a715b11d0fe0e707b0a585a49cabddc6ee3779424a19d7c72639aa3cd866c33619b85442a215891bcfd6e6b7ae2571a3fca6653ab05582ac1560ab7dc3ee1f78824419a7c5a62da9dcd5df1e7fec6763b3859c2ce16783a41d995c51dafe5e72fb1e58fa4e527a1a50da0dc8ddcde6debdee5ef9f03f087843c21e1877bc25e1a77cc2661ab7ce2671abfce6673ac05602b01580ac05602b79c3ce1e787a43d9a5c59db3e607303981cc0e60737c03e01f00f807c03e01f7963cb96c4b625b8b445a22d89dbd5d71e3fea6753b305982cc1660b37e03f01f80fc07e03f7a63d39704b825c12e0977d23e997bc4462231190fc0e607a8a545a29c9bdd46ea375941c27d9a6cdaedcfde05e89ecbeec7763bb9644b22598b3be05f02f817c0be05f7b63db9744ba25d8b5be1d77e42721b17d12689acbcec67633b9244922498abbdc5ee2f79024819c7c6a635aa1cd7df26f9b03d086843421a1857bb25d9a73cc06603301980cc0660337a03d01e80f407a03d7a5b59d33e207103881c40e20717bfb665b3a6053029814c0a60537b03d81ec0f607b7c43e21f187fbc65e3a7853c29e14f82e4179924c99ebc7c63e31f91648b9cc4e62738c046023011808c0460237983cc1e60f3800400200100080040020010008004002001
  colors := CriticalCyclicPacked.digitB 12 0xa79a70a67a5ea55a4ca43a3aa32a29a20a17a0ea059fc9f39ea9e19d89cf9c69bd9b49ab9a299999098797e97596c96395a95194893f93692e92591c91390a9018f88ef8e68dd8d48cb8c28b98b089f89788e88587c87386b86285985084783e83582c82381a8118098007f77ee7e57dc7d37ca7c17b87af7a679d79478b78277977076875f75674d74473b73272972071770e7056fc6f36ea6e16d86cf6c66bd6b46ab6a369a69168867f67666e66565d65464b64263963062761e61560c6035fa5f15e85df5d65cd5c55bc5b35aa5a159858f58657d57456b56255955054753e53552c52351a5115084ff4f64ed4e44db4d24c94c04b74ae4a549c49348a48147846f46645d45444b44243943142841f41540c4033fa3f13e83df3d63cd3c43bb3b23a93a039738e38537c37336a36135835034733e33632d32431b3123093002f72ee2e52dc2d32ca2c12b82af2a629d29428b28227927026725e25524c24323a23122821f21620d2041fb1f21e91e01d71ce1c51bc1b31aa1a119818f18617d17416b16215915014713e13512c12311a1111080ff0f70ee0e50dc0d30ca0c10b80af0a709e09508c08307a07106805f05604d04403b03202902001700e005f08effef6eedee4edbed2ec9ec0eb7eaeea6e9de94e8be82e79e70e67e5ee55e4ce43e3ae31e28e1fe16e0de04dfbdf2de9de0dd7dcedc5dbcdb3daada1d98d8fd86d7dd74d6bd62d59d50d47d3ed35d2cd23d1ad11d08cffcf6cedce4cdbcd2cc9cc0cb7caeca5c9cc93c8ac81c78c6fc66c5dc54c4bc42c39c30c27c1ec15c0cc03bfabf1be8bdfbd6bcdbc4bbbbb2ba9ba0b97b8eb85b7cb73b6ab61b58b4fb46b3db34b2bb22b19b10b07afeaf5aecae3adaad2ac9ac0ab7aafaa6a9da94a8ba82ec4dc0d3ad29cfdc9bbfab35b00aefa578c37e27c858953942c058035
  normals := normalWords
  ordinaryPhases := phaseWords
  ordinaryLeft := fun _ => 0
  annihilator := annWords

end B430Numbers

end

section

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def basisPrepAt (index : ℕ) : Prop := data.ordinaryWide index=encode data.radix 440 (data.scalarRow 0 index)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom0 : RowRange basisPrepAt 0 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom3 : RowRange basisPrepAt 3 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom6 : RowRange basisPrepAt 6 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom9 : RowRange basisPrepAt 9 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom12 : RowRange basisPrepAt 12 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom15 : RowRange basisPrepAt 15 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom18 : RowRange basisPrepAt 18 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom21 : RowRange basisPrepAt 21 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom24 : RowRange basisPrepAt 24 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom27 : RowRange basisPrepAt 27 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom30 : RowRange basisPrepAt 30 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom33 : RowRange basisPrepAt 33 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom36 : RowRange basisPrepAt 36 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom39 : RowRange basisPrepAt 39 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom42 : RowRange basisPrepAt 42 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom45 : RowRange basisPrepAt 45 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom48 : RowRange basisPrepAt 48 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom51 : RowRange basisPrepAt 51 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom54 : RowRange basisPrepAt 54 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom57 : RowRange basisPrepAt 57 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom60 : RowRange basisPrepAt 60 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom63 : RowRange basisPrepAt 63 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom66 : RowRange basisPrepAt 66 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom69 : RowRange basisPrepAt 69 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom72 : RowRange basisPrepAt 72 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom75 : RowRange basisPrepAt 75 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom78 : RowRange basisPrepAt 78 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom81 : RowRange basisPrepAt 81 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom84 : RowRange basisPrepAt 84 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom87 : RowRange basisPrepAt 87 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom90 : RowRange basisPrepAt 90 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom93 : RowRange basisPrepAt 93 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom96 : RowRange basisPrepAt 96 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom99 : RowRange basisPrepAt 99 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom102 : RowRange basisPrepAt 102 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom105 : RowRange basisPrepAt 105 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom108 : RowRange basisPrepAt 108 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom111 : RowRange basisPrepAt 111 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom114 : RowRange basisPrepAt 114 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom117 : RowRange basisPrepAt 117 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom120 : RowRange basisPrepAt 120 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom123 : RowRange basisPrepAt 123 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom126 : RowRange basisPrepAt 126 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom129 : RowRange basisPrepAt 129 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom132 : RowRange basisPrepAt 132 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom135 : RowRange basisPrepAt 135 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom138 : RowRange basisPrepAt 138 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom141 : RowRange basisPrepAt 141 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom144 : RowRange basisPrepAt 144 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom147 : RowRange basisPrepAt 147 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom150 : RowRange basisPrepAt 150 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom153 : RowRange basisPrepAt 153 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom156 : RowRange basisPrepAt 156 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom159 : RowRange basisPrepAt 159 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom162 : RowRange basisPrepAt 162 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom165 : RowRange basisPrepAt 165 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom168 : RowRange basisPrepAt 168 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom171 : RowRange basisPrepAt 171 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom174 : RowRange basisPrepAt 174 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom177 : RowRange basisPrepAt 177 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom180 : RowRange basisPrepAt 180 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom183 : RowRange basisPrepAt 183 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom186 : RowRange basisPrepAt 186 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom189 : RowRange basisPrepAt 189 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom192 : RowRange basisPrepAt 192 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom195 : RowRange basisPrepAt 195 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom198 : RowRange basisPrepAt 198 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom201 : RowRange basisPrepAt 201 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom204 : RowRange basisPrepAt 204 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom207 : RowRange basisPrepAt 207 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom210 : RowRange basisPrepAt 210 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom213 : RowRange basisPrepAt 213 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom216 : RowRange basisPrepAt 216 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom219 : RowRange basisPrepAt 219 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom222 : RowRange basisPrepAt 222 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom225 : RowRange basisPrepAt 225 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom228 : RowRange basisPrepAt 228 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom231 : RowRange basisPrepAt 231 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom234 : RowRange basisPrepAt 234 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom237 : RowRange basisPrepAt 237 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom240 : RowRange basisPrepAt 240 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom243 : RowRange basisPrepAt 243 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom246 : RowRange basisPrepAt 246 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom249 : RowRange basisPrepAt 249 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom252 : RowRange basisPrepAt 252 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom255 : RowRange basisPrepAt 255 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom258 : RowRange basisPrepAt 258 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom261 : RowRange basisPrepAt 261 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom264 : RowRange basisPrepAt 264 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom267 : RowRange basisPrepAt 267 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom270 : RowRange basisPrepAt 270 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom273 : RowRange basisPrepAt 273 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom276 : RowRange basisPrepAt 276 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom279 : RowRange basisPrepAt 279 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom282 : RowRange basisPrepAt 282 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom285 : RowRange basisPrepAt 285 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom288 : RowRange basisPrepAt 288 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom291 : RowRange basisPrepAt 291 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom294 : RowRange basisPrepAt 294 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom297 : RowRange basisPrepAt 297 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom300 : RowRange basisPrepAt 300 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom303 : RowRange basisPrepAt 303 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom306 : RowRange basisPrepAt 306 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom309 : RowRange basisPrepAt 309 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom312 : RowRange basisPrepAt 312 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom315 : RowRange basisPrepAt 315 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom318 : RowRange basisPrepAt 318 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom321 : RowRange basisPrepAt 321 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom324 : RowRange basisPrepAt 324 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom327 : RowRange basisPrepAt 327 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom330 : RowRange basisPrepAt 330 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom333 : RowRange basisPrepAt 333 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom336 : RowRange basisPrepAt 336 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom339 : RowRange basisPrepAt 339 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom342 : RowRange basisPrepAt 342 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom345 : RowRange basisPrepAt 345 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom348 : RowRange basisPrepAt 348 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom351 : RowRange basisPrepAt 351 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom354 : RowRange basisPrepAt 354 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom357 : RowRange basisPrepAt 357 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom360 : RowRange basisPrepAt 360 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom363 : RowRange basisPrepAt 363 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom366 : RowRange basisPrepAt 366 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom369 : RowRange basisPrepAt 369 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom372 : RowRange basisPrepAt 372 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom375 : RowRange basisPrepAt 375 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom378 : RowRange basisPrepAt 378 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom381 : RowRange basisPrepAt 381 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom384 : RowRange basisPrepAt 384 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom387 : RowRange basisPrepAt 387 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom390 : RowRange basisPrepAt 390 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom393 : RowRange basisPrepAt 393 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom396 : RowRange basisPrepAt 396 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom399 : RowRange basisPrepAt 399 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom402 : RowRange basisPrepAt 402 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom405 : RowRange basisPrepAt 405 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom408 : RowRange basisPrepAt 408 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom411 : RowRange basisPrepAt 411 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom414 : RowRange basisPrepAt 414 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom417 : RowRange basisPrepAt 417 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom420 : RowRange basisPrepAt 420 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom423 : RowRange basisPrepAt 423 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom426 : RowRange basisPrepAt 426 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom429 : RowRange basisPrepAt 429 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom432 : RowRange basisPrepAt 432 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom435 : RowRange basisPrepAt 435 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom438 : RowRange basisPrepAt 438 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom441 : RowRange basisPrepAt 441 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom444 : RowRange basisPrepAt 444 3 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisPrepFrom447 : RowRange basisPrepAt 447 1 := by
  unfold RowRange basisPrepAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem basisPrep (i : Fin 448) : data.ordinaryWide i.val=encode data.radix 440 (data.scalarRow 0 i.val) := by
  simpa only [basisPrepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom0 basisPrepFrom3) (rowRange_append basisPrepFrom6 basisPrepFrom9)) (rowRange_append (rowRange_append basisPrepFrom12 basisPrepFrom15) (rowRange_append basisPrepFrom18 basisPrepFrom21))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom24 basisPrepFrom27) (rowRange_append basisPrepFrom30 basisPrepFrom33)) (rowRange_append (rowRange_append basisPrepFrom36 basisPrepFrom39) (rowRange_append basisPrepFrom42 basisPrepFrom45)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom48 basisPrepFrom51) (rowRange_append basisPrepFrom54 basisPrepFrom57)) (rowRange_append (rowRange_append basisPrepFrom60 basisPrepFrom63) (rowRange_append basisPrepFrom66 basisPrepFrom69))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom72 basisPrepFrom75) (rowRange_append basisPrepFrom78 basisPrepFrom81)) (rowRange_append (rowRange_append basisPrepFrom84 basisPrepFrom87) (rowRange_append basisPrepFrom90 basisPrepFrom93))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom96 basisPrepFrom99) (rowRange_append basisPrepFrom102 basisPrepFrom105)) (rowRange_append (rowRange_append basisPrepFrom108 basisPrepFrom111) (rowRange_append basisPrepFrom114 basisPrepFrom117))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom120 basisPrepFrom123) (rowRange_append basisPrepFrom126 basisPrepFrom129)) (rowRange_append (rowRange_append basisPrepFrom132 basisPrepFrom135) (rowRange_append basisPrepFrom138 basisPrepFrom141)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom144 basisPrepFrom147) (rowRange_append basisPrepFrom150 basisPrepFrom153)) (rowRange_append (rowRange_append basisPrepFrom156 basisPrepFrom159) (rowRange_append basisPrepFrom162 basisPrepFrom165))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom168 basisPrepFrom171) (rowRange_append basisPrepFrom174 basisPrepFrom177)) (rowRange_append (rowRange_append basisPrepFrom180 basisPrepFrom183) (rowRange_append basisPrepFrom186 basisPrepFrom189)))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom192 basisPrepFrom195) (rowRange_append basisPrepFrom198 basisPrepFrom201)) (rowRange_append (rowRange_append basisPrepFrom204 basisPrepFrom207) (rowRange_append basisPrepFrom210 basisPrepFrom213))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom216 basisPrepFrom219) (rowRange_append basisPrepFrom222 basisPrepFrom225)) (rowRange_append (rowRange_append basisPrepFrom228 basisPrepFrom231) (rowRange_append basisPrepFrom234 basisPrepFrom237)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom240 basisPrepFrom243) (rowRange_append basisPrepFrom246 basisPrepFrom249)) (rowRange_append (rowRange_append basisPrepFrom252 basisPrepFrom255) (rowRange_append basisPrepFrom258 basisPrepFrom261))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom264 basisPrepFrom267) (rowRange_append basisPrepFrom270 basisPrepFrom273)) (rowRange_append (rowRange_append basisPrepFrom276 basisPrepFrom279) (rowRange_append basisPrepFrom282 basisPrepFrom285))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom288 basisPrepFrom291) (rowRange_append basisPrepFrom294 basisPrepFrom297)) (rowRange_append (rowRange_append basisPrepFrom300 basisPrepFrom303) (rowRange_append basisPrepFrom306 basisPrepFrom309))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom312 basisPrepFrom315) (rowRange_append basisPrepFrom318 basisPrepFrom321)) (rowRange_append (rowRange_append basisPrepFrom324 basisPrepFrom327) (rowRange_append basisPrepFrom330 basisPrepFrom333)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom336 basisPrepFrom339) (rowRange_append basisPrepFrom342 basisPrepFrom345)) (rowRange_append (rowRange_append basisPrepFrom348 basisPrepFrom351) (rowRange_append basisPrepFrom354 basisPrepFrom357))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom360 basisPrepFrom363) (rowRange_append basisPrepFrom366 basisPrepFrom369)) (rowRange_append (rowRange_append basisPrepFrom372 basisPrepFrom375) (rowRange_append basisPrepFrom378 basisPrepFrom381))))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom384 basisPrepFrom387) (rowRange_append basisPrepFrom390 basisPrepFrom393)) (rowRange_append (rowRange_append basisPrepFrom396 basisPrepFrom399) (rowRange_append basisPrepFrom402 basisPrepFrom405))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom408 basisPrepFrom411) (rowRange_append basisPrepFrom414 basisPrepFrom417)) (rowRange_append (rowRange_append basisPrepFrom420 basisPrepFrom423) (rowRange_append basisPrepFrom426 basisPrepFrom429)))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom432 basisPrepFrom435) (rowRange_append basisPrepFrom438 basisPrepFrom441)) (rowRange_append basisPrepFrom444 basisPrepFrom447)))) i)

end B430Numbers

end

section

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def basisKillAt (index : ℕ) : Prop := rowOK data.radix 3853 448 440 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom0 : RowRange basisKillAt 0 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom1 : RowRange basisKillAt 1 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom2 : RowRange basisKillAt 2 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom3 : RowRange basisKillAt 3 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom4 : RowRange basisKillAt 4 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom5 : RowRange basisKillAt 5 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom6 : RowRange basisKillAt 6 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem basisKillFrom7 : RowRange basisKillAt 7 1 := by
  unfold RowRange basisKillAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem basisKill (i : Fin 8) : rowOK data.radix 3853 448 440 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [basisKillAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append basisKillFrom0 basisKillFrom1) (rowRange_append basisKillFrom2 basisKillFrom3)) (rowRange_append (rowRange_append basisKillFrom4 basisKillFrom5) (rowRange_append basisKillFrom6 basisKillFrom7))) i)

end B430Numbers

end

section

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
local instance : Fact (Nat.Prime 3853) := ⟨by norm_num⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 3853)=(data.digit data.powers index : ZMod 3853)*2 ∧ (data.digit data.powers (index+1) : ZMod 3853)≠1

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom0 : RowRange successiveAt 0 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom32 : RowRange successiveAt 32 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom64 : RowRange successiveAt 64 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom96 : RowRange successiveAt 96 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom128 : RowRange successiveAt 128 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom160 : RowRange successiveAt 160 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom192 : RowRange successiveAt 192 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom224 : RowRange successiveAt 224 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom256 : RowRange successiveAt 256 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom288 : RowRange successiveAt 288 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom320 : RowRange successiveAt 320 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom352 : RowRange successiveAt 352 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom384 : RowRange successiveAt 384 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom416 : RowRange successiveAt 416 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom448 : RowRange successiveAt 448 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom480 : RowRange successiveAt 480 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom512 : RowRange successiveAt 512 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom544 : RowRange successiveAt 544 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom576 : RowRange successiveAt 576 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom608 : RowRange successiveAt 608 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom640 : RowRange successiveAt 640 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom672 : RowRange successiveAt 672 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom704 : RowRange successiveAt 704 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom736 : RowRange successiveAt 736 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom768 : RowRange successiveAt 768 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom800 : RowRange successiveAt 800 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom832 : RowRange successiveAt 832 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom864 : RowRange successiveAt 864 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom896 : RowRange successiveAt 896 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom928 : RowRange successiveAt 928 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom960 : RowRange successiveAt 960 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom992 : RowRange successiveAt 992 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1024 : RowRange successiveAt 1024 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1056 : RowRange successiveAt 1056 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1088 : RowRange successiveAt 1088 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1120 : RowRange successiveAt 1120 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1152 : RowRange successiveAt 1152 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1184 : RowRange successiveAt 1184 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1216 : RowRange successiveAt 1216 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1248 : RowRange successiveAt 1248 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1280 : RowRange successiveAt 1280 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1312 : RowRange successiveAt 1312 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1344 : RowRange successiveAt 1344 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1376 : RowRange successiveAt 1376 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1408 : RowRange successiveAt 1408 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1440 : RowRange successiveAt 1440 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1472 : RowRange successiveAt 1472 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1504 : RowRange successiveAt 1504 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1536 : RowRange successiveAt 1536 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1568 : RowRange successiveAt 1568 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1600 : RowRange successiveAt 1600 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1632 : RowRange successiveAt 1632 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1664 : RowRange successiveAt 1664 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1696 : RowRange successiveAt 1696 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1728 : RowRange successiveAt 1728 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1760 : RowRange successiveAt 1760 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1792 : RowRange successiveAt 1792 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1824 : RowRange successiveAt 1824 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1856 : RowRange successiveAt 1856 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1888 : RowRange successiveAt 1888 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1920 : RowRange successiveAt 1920 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1952 : RowRange successiveAt 1952 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom1984 : RowRange successiveAt 1984 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2016 : RowRange successiveAt 2016 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2048 : RowRange successiveAt 2048 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2080 : RowRange successiveAt 2080 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2112 : RowRange successiveAt 2112 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2144 : RowRange successiveAt 2144 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2176 : RowRange successiveAt 2176 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2208 : RowRange successiveAt 2208 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2240 : RowRange successiveAt 2240 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2272 : RowRange successiveAt 2272 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2304 : RowRange successiveAt 2304 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2336 : RowRange successiveAt 2336 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2368 : RowRange successiveAt 2368 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2400 : RowRange successiveAt 2400 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2432 : RowRange successiveAt 2432 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2464 : RowRange successiveAt 2464 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2496 : RowRange successiveAt 2496 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2528 : RowRange successiveAt 2528 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2560 : RowRange successiveAt 2560 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2592 : RowRange successiveAt 2592 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2624 : RowRange successiveAt 2624 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2656 : RowRange successiveAt 2656 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2688 : RowRange successiveAt 2688 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2720 : RowRange successiveAt 2720 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2752 : RowRange successiveAt 2752 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2784 : RowRange successiveAt 2784 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2816 : RowRange successiveAt 2816 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2848 : RowRange successiveAt 2848 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2880 : RowRange successiveAt 2880 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2912 : RowRange successiveAt 2912 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2944 : RowRange successiveAt 2944 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom2976 : RowRange successiveAt 2976 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3008 : RowRange successiveAt 3008 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3040 : RowRange successiveAt 3040 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3072 : RowRange successiveAt 3072 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3104 : RowRange successiveAt 3104 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3136 : RowRange successiveAt 3136 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3168 : RowRange successiveAt 3168 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3200 : RowRange successiveAt 3200 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3232 : RowRange successiveAt 3232 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3264 : RowRange successiveAt 3264 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3296 : RowRange successiveAt 3296 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3328 : RowRange successiveAt 3328 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3360 : RowRange successiveAt 3360 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3392 : RowRange successiveAt 3392 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3424 : RowRange successiveAt 3424 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3456 : RowRange successiveAt 3456 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3488 : RowRange successiveAt 3488 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3520 : RowRange successiveAt 3520 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3552 : RowRange successiveAt 3552 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3584 : RowRange successiveAt 3584 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3616 : RowRange successiveAt 3616 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3648 : RowRange successiveAt 3648 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3680 : RowRange successiveAt 3680 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3712 : RowRange successiveAt 3712 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3744 : RowRange successiveAt 3744 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3776 : RowRange successiveAt 3776 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3808 : RowRange successiveAt 3808 32 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem successiveFrom3840 : RowRange successiveAt 3840 11 := by
  unfold RowRange successiveAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem successive (i : Fin 3851) : (data.digit data.powers (i.val+1) : ZMod 3853)=(data.digit data.powers i.val : ZMod 3853)*2 ∧ (data.digit data.powers (i.val+1) : ZMod 3853)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom32) (rowRange_append successiveFrom64 successiveFrom96)) (rowRange_append (rowRange_append successiveFrom128 successiveFrom160) (rowRange_append successiveFrom192 successiveFrom224))) (rowRange_append (rowRange_append (rowRange_append successiveFrom256 successiveFrom288) (rowRange_append successiveFrom320 successiveFrom352)) (rowRange_append (rowRange_append successiveFrom384 successiveFrom416) (rowRange_append successiveFrom448 successiveFrom480)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom512 successiveFrom544) (rowRange_append successiveFrom576 successiveFrom608)) (rowRange_append (rowRange_append successiveFrom640 successiveFrom672) (rowRange_append successiveFrom704 successiveFrom736))) (rowRange_append (rowRange_append (rowRange_append successiveFrom768 successiveFrom800) (rowRange_append successiveFrom832 successiveFrom864)) (rowRange_append (rowRange_append successiveFrom896 successiveFrom928) (rowRange_append successiveFrom960 successiveFrom992))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom1024 successiveFrom1056) (rowRange_append successiveFrom1088 successiveFrom1120)) (rowRange_append (rowRange_append successiveFrom1152 successiveFrom1184) (rowRange_append successiveFrom1216 successiveFrom1248))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1280 successiveFrom1312) (rowRange_append successiveFrom1344 successiveFrom1376)) (rowRange_append (rowRange_append successiveFrom1408 successiveFrom1440) (rowRange_append successiveFrom1472 successiveFrom1504)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1568) (rowRange_append successiveFrom1600 successiveFrom1632)) (rowRange_append (rowRange_append successiveFrom1664 successiveFrom1696) (rowRange_append successiveFrom1728 successiveFrom1760))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1792 successiveFrom1824) (rowRange_append successiveFrom1856 successiveFrom1888)) (rowRange_append (rowRange_append successiveFrom1920 successiveFrom1952) (rowRange_append successiveFrom1984 successiveFrom2016)))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom2048 successiveFrom2080) (rowRange_append successiveFrom2112 successiveFrom2144)) (rowRange_append (rowRange_append successiveFrom2176 successiveFrom2208) (rowRange_append successiveFrom2240 successiveFrom2272))) (rowRange_append (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2336) (rowRange_append successiveFrom2368 successiveFrom2400)) (rowRange_append (rowRange_append successiveFrom2432 successiveFrom2464) (rowRange_append successiveFrom2496 successiveFrom2528)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom2560 successiveFrom2592) (rowRange_append successiveFrom2624 successiveFrom2656)) (rowRange_append (rowRange_append successiveFrom2688 successiveFrom2720) (rowRange_append successiveFrom2752 successiveFrom2784))) (rowRange_append (rowRange_append (rowRange_append successiveFrom2816 successiveFrom2848) (rowRange_append successiveFrom2880 successiveFrom2912)) (rowRange_append (rowRange_append successiveFrom2944 successiveFrom2976) (rowRange_append successiveFrom3008 successiveFrom3040))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3104) (rowRange_append successiveFrom3136 successiveFrom3168)) (rowRange_append (rowRange_append successiveFrom3200 successiveFrom3232) (rowRange_append successiveFrom3264 successiveFrom3296))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3328 successiveFrom3360) (rowRange_append successiveFrom3392 successiveFrom3424)) (rowRange_append (rowRange_append successiveFrom3456 successiveFrom3488) (rowRange_append successiveFrom3520 successiveFrom3552)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom3584 successiveFrom3616) (rowRange_append successiveFrom3648 successiveFrom3680)) (rowRange_append (rowRange_append successiveFrom3712 successiveFrom3744) (rowRange_append successiveFrom3776 successiveFrom3808))) successiveFrom3840)))) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem rootChecks :
    (∀ i : Fin 3852,(data.digit data.powers i.val : ZMod 3853)=(2 : ZMod 3853)^i.val) ∧
    IsPrimitiveRoot (2 : ZMod 3853) 3852 :=
  CriticalSixthNumeric.Power.of_steps (2 : ZMod 3853) (by decide : 0<3852)
    (fun i => (data.digit data.powers i : ZMod 3853)) (by decide +kernel) (by decide +kernel) successive

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem lookup : ∀ i : Fin 3852,(data.digit data.powers i.val : ZMod 3853)=(2 : ZMod 3853)^i.val := rootChecks.1
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem primitive : IsPrimitiveRoot (2 : ZMod 3853) 3852 := rootChecks.2

end B430Numbers

end

section

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0Phases (_ : ℕ) : ℕ := 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0Weights (_ : ℕ) : ℕ := 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0Quotient (_ : ℕ) : ℕ := 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0Left (_ : ℕ) : ℕ := 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
def packet1x0 : Packet data 1 0 where
  shareDepth := 0
  quotientDepth := 0
  phases := packet1x0Phases
  weights := packet1x0Weights
  rawRows := packet1x0Quotient
  quotientRows := packet1x0Quotient
  leftRows := packet1x0Left

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0SharedAt (index : ℕ) : Prop := packet1x0.sharedWide index=encode data.radix 0 (data.scalarRow 44 index)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom0 : RowRange packet1x0SharedAt 0 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom8 : RowRange packet1x0SharedAt 8 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom16 : RowRange packet1x0SharedAt 16 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom24 : RowRange packet1x0SharedAt 24 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom32 : RowRange packet1x0SharedAt 32 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom40 : RowRange packet1x0SharedAt 40 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom48 : RowRange packet1x0SharedAt 48 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom56 : RowRange packet1x0SharedAt 56 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom64 : RowRange packet1x0SharedAt 64 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom72 : RowRange packet1x0SharedAt 72 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom80 : RowRange packet1x0SharedAt 80 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom88 : RowRange packet1x0SharedAt 88 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom96 : RowRange packet1x0SharedAt 96 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom104 : RowRange packet1x0SharedAt 104 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom112 : RowRange packet1x0SharedAt 112 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom120 : RowRange packet1x0SharedAt 120 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom128 : RowRange packet1x0SharedAt 128 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom136 : RowRange packet1x0SharedAt 136 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom144 : RowRange packet1x0SharedAt 144 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom152 : RowRange packet1x0SharedAt 152 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom160 : RowRange packet1x0SharedAt 160 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom168 : RowRange packet1x0SharedAt 168 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom176 : RowRange packet1x0SharedAt 176 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom184 : RowRange packet1x0SharedAt 184 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom192 : RowRange packet1x0SharedAt 192 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom200 : RowRange packet1x0SharedAt 200 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom208 : RowRange packet1x0SharedAt 208 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom216 : RowRange packet1x0SharedAt 216 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom224 : RowRange packet1x0SharedAt 224 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom232 : RowRange packet1x0SharedAt 232 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom240 : RowRange packet1x0SharedAt 240 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom248 : RowRange packet1x0SharedAt 248 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom256 : RowRange packet1x0SharedAt 256 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom264 : RowRange packet1x0SharedAt 264 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom272 : RowRange packet1x0SharedAt 272 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom280 : RowRange packet1x0SharedAt 280 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom288 : RowRange packet1x0SharedAt 288 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom296 : RowRange packet1x0SharedAt 296 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom304 : RowRange packet1x0SharedAt 304 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom312 : RowRange packet1x0SharedAt 312 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom320 : RowRange packet1x0SharedAt 320 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom328 : RowRange packet1x0SharedAt 328 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom336 : RowRange packet1x0SharedAt 336 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom344 : RowRange packet1x0SharedAt 344 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom352 : RowRange packet1x0SharedAt 352 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom360 : RowRange packet1x0SharedAt 360 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom368 : RowRange packet1x0SharedAt 368 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom376 : RowRange packet1x0SharedAt 376 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom384 : RowRange packet1x0SharedAt 384 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom392 : RowRange packet1x0SharedAt 392 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom400 : RowRange packet1x0SharedAt 400 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom408 : RowRange packet1x0SharedAt 408 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom416 : RowRange packet1x0SharedAt 416 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom424 : RowRange packet1x0SharedAt 424 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom432 : RowRange packet1x0SharedAt 432 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0SharedFrom440 : RowRange packet1x0SharedAt 440 8 := by
  unfold RowRange packet1x0SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet1x0Shared (i : Fin 448) : packet1x0.sharedWide i.val=encode data.radix 0 (data.scalarRow 44 i.val) := by
  simpa only [packet1x0SharedAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom0 packet1x0SharedFrom8) (rowRange_append packet1x0SharedFrom16 packet1x0SharedFrom24)) (rowRange_append (rowRange_append packet1x0SharedFrom32 packet1x0SharedFrom40) (rowRange_append packet1x0SharedFrom48 packet1x0SharedFrom56))) (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom64 packet1x0SharedFrom72) (rowRange_append packet1x0SharedFrom80 packet1x0SharedFrom88)) (rowRange_append (rowRange_append packet1x0SharedFrom96 packet1x0SharedFrom104) (rowRange_append packet1x0SharedFrom112 packet1x0SharedFrom120)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom128 packet1x0SharedFrom136) (rowRange_append packet1x0SharedFrom144 packet1x0SharedFrom152)) (rowRange_append (rowRange_append packet1x0SharedFrom160 packet1x0SharedFrom168) (rowRange_append packet1x0SharedFrom176 packet1x0SharedFrom184))) (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom192 packet1x0SharedFrom200) (rowRange_append packet1x0SharedFrom208 packet1x0SharedFrom216)) (rowRange_append (rowRange_append packet1x0SharedFrom224 packet1x0SharedFrom232) (rowRange_append packet1x0SharedFrom240 packet1x0SharedFrom248))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom256 packet1x0SharedFrom264) (rowRange_append packet1x0SharedFrom272 packet1x0SharedFrom280)) (rowRange_append (rowRange_append packet1x0SharedFrom288 packet1x0SharedFrom296) (rowRange_append packet1x0SharedFrom304 packet1x0SharedFrom312))) (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom320 packet1x0SharedFrom328) (rowRange_append packet1x0SharedFrom336 packet1x0SharedFrom344)) (rowRange_append (rowRange_append packet1x0SharedFrom352 packet1x0SharedFrom360) (rowRange_append packet1x0SharedFrom368 packet1x0SharedFrom376)))) (rowRange_append (rowRange_append (rowRange_append packet1x0SharedFrom384 packet1x0SharedFrom392) (rowRange_append packet1x0SharedFrom400 packet1x0SharedFrom408)) (rowRange_append (rowRange_append packet1x0SharedFrom416 packet1x0SharedFrom424) (rowRange_append packet1x0SharedFrom432 packet1x0SharedFrom440))))) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0WideAt (index : ℕ) : Prop := packet1x0.quotientWide index=encode data.radix 0 (packet1x0.quotientAt index)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0WideFrom0 : RowRange packet1x0WideAt 0 5 := by
  unfold RowRange packet1x0WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0WideFrom5 : RowRange packet1x0WideAt 5 3 := by
  unfold RowRange packet1x0WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet1x0Wide (i : Fin 8) : packet1x0.quotientWide i.val=encode data.radix 0 (packet1x0.quotientAt i.val) := by
  simpa only [packet1x0WideAt,Nat.zero_add] using ((rowRange_append packet1x0WideFrom0 packet1x0WideFrom5) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet1x0ReadAt (index : ℕ) : Prop := rowOK data.radix 3853 448 0 (Packet.scaledAt data index) packet1x0.sharedWide (data.digit (packet1x0.rawRows index))=true

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0ReadFrom0 : RowRange packet1x0ReadAt 0 4 := by
  unfold RowRange packet1x0ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet1x0ReadFrom4 : RowRange packet1x0ReadAt 4 4 := by
  unfold RowRange packet1x0ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet1x0Read (i : Fin 8) : rowOK data.radix 3853 448 0 (Packet.scaledAt data i.val) packet1x0.sharedWide (data.digit (packet1x0.rawRows i.val))=true := by
  simpa only [packet1x0ReadAt,Nat.zero_add] using ((rowRange_append packet1x0ReadFrom0 packet1x0ReadFrom4) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet1x0Inverse : ∀ i : Fin 0, rowOK data.radix 3853 8 0 (data.digit (packet1x0.leftRows i.val)) packet1x0.quotientWide (oneAt i.val)=true := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet1x0Good : packet1x0.Good := ⟨by decide +kernel,packet1x0Shared,packet1x0Wide,packet1x0Read,packet1x0Inverse⟩

end B430Numbers

end

section

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage0 : Array ℕ := #[
  0x65c434ac4727,
  0x2d7aea843915,
  0x93e218b190f3,
  0x3e74348a040c,
  0xda0f7e6b441,
  0x6a7799427b9c,
  0xc1ca6d08b327,
  0x39f371c2b09f]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage1 : Array ℕ := #[
  0x2321ea362413,
  0x6b1930e03dea,
  0x72e0db484463,
  0x920263d1ea04,
  0xe1a3870d4754,
  0x2e11982261dd,
  0x6df686eb573f,
  0x6d4d817723ff]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage2 : Array ℕ := #[
  0x7fa1020b05d6,
  0x2201b1bd536a,
  0x137a85b18dd7,
  0x5ac3a52bfd6d,
  0x27dd98582174,
  0xe6432e8499b3,
  0x1b63a285547f,
  0xcc14be0242c8]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage3 : Array ℕ := #[
  0x9c4dd58759e,
  0x7af850cbe4ae,
  0x243c91858bbc,
  0x8ec4d11dbe66,
  0x103ac1aa3e9f,
  0xe9787ed70eac,
  0x2e37d1ec5724,
  0x1b14163ff49d]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage4 : Array ℕ := #[
  0x9b05dacd582d,
  0xcf4fcb7599f,
  0x68bc34aedaef,
  0x3cb155d75521,
  0x8842be7984d2,
  0xc7c94fc83c30,
  0x372c69ec1427,
  0xe23c386baa09]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage5 : Array ℕ := #[
  0x70081e6053e8,
  0x4ba88cee93e,
  0xd8ccf5ae306,
  0xc10c2885a9be,
  0xc77b14804cff,
  0x6197ae0b6c2,
  0xe56ddc308009,
  0x82dd2cc1e01d]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage6 : Array ℕ := #[
  0x448097c358ba,
  0x9ec40a045661,
  0x78108c95772d,
  0x427bb8c294ba,
  0x4bc1b48761da,
  0x5cf2183f40f3,
  0x8e762a18730f,
  0xcff53b7c69db]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage7 : Array ℕ := #[
  0x88826d3b06ac,
  0xef0b212cbd23,
  0xc51cb7c5e736,
  0x72d18cdac4d7,
  0xcd797f3eaa94,
  0xe1a3870d4754,
  0x17b0555cba3c,
  0x6ac4f7ee5e95]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage8 : Array ℕ := #[
  0x8fb77cc41886,
  0xa36e2c721e16,
  0x7bcd6bebaa45,
  0xa3c5dd7beeb2,
  0xb6add6926233,
  0xf7a8543856a,
  0xf93f5043265,
  0x233dd732e45f]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage9 : Array ℕ := #[
  0xe298748c140d,
  0xaaed6e1ac65d,
  0x613eb78db574,
  0x574c27680e3a,
  0xd4cd257fcab9,
  0xa9a001474473,
  0x8dccfc475caa,
  0x640979003404]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage10 : Array ℕ := #[
  0x2f30e01b7640,
  0xb813b351cbc7,
  0x5ec4a2f7d9,
  0x31105702c38c,
  0xeda0d5011ec6,
  0xde0b61ebcad0,
  0xb100dfde7311,
  0x5f95c4c8e331]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage11 : Array ℕ := #[
  0x48f54bb021ec,
  0x850e84a6912d,
  0xab2c2fd42576,
  0x887baa88b790,
  0xe530880e85f9,
  0x6564ef73178a,
  0x1648f73ceaea,
  0x79eda54e46bd]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage12 : Array ℕ := #[
  0x6e366b3421a5,
  0xc9c65fa27bfd,
  0x8051115a2887,
  0x9da7cd17eac1,
  0xb84c5a2a17e5,
  0x1dcd1d3698b7,
  0x5f517c258153,
  0x21bc75bdae4d]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage13 : Array ℕ := #[
  0xe7e279d7979e,
  0x29b1624dd47a,
  0x2b05fb446464,
  0x84c0cd48271,
  0x5b38bcbf998a,
  0x6c801bb205a7,
  0xb1a469c829da,
  0xc1bef3426a01]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage14 : Array ℕ := #[
  0x429893506076,
  0x5f69932a0d31,
  0x2b875a7db5b7,
  0x56c92d0a41b1,
  0x86476a87521b,
  0x7e9637866a21,
  0x7bb878ee0e3e,
  0x99f52a461c72]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage15 : Array ℕ := #[
  0x56f774daaa00,
  0xa3b09acce3cb,
  0xacdce4c79084,
  0xa09deae0ebb2,
  0xa3de584bf291,
  0xc07ccd22d845,
  0x6f213d7574e8,
  0x6c272f071e23]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage16 : Array ℕ := #[
  0x76c7ba968c1b,
  0x653676bd8dec,
  0xe9adbe750ec2,
  0x4baef6175917,
  0x495260c89c91,
  0xbfe7e4322c10,
  0x16d9fa1e556c,
  0xd23539b56ac8]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage17 : Array ℕ := #[
  0x8268fd46eac,
  0x47973c5d0724,
  0x969beb559b7f,
  0x26b1ac9ef6f1,
  0x35a393dc28fd,
  0xe785a3b798e5,
  0xdfad48832d9c,
  0xbf52ef538a68]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage18 : Array ℕ := #[
  0xaf5d6961f36e,
  0x4779ff2b5961,
  0x8a59f14cf6cf,
  0x29f8c564e1df,
  0x524b9c47de64,
  0x963e6999a63c,
  0xdca7c604aa0e,
  0xc9fbc422a24c]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage19 : Array ℕ := #[
  0x9dc7025a0c6b,
  0xcbea69a62339,
  0xdd219de4655e,
  0x27a478bacc47,
  0xc8de0e73f2c5,
  0xddf0281c6090,
  0xa737a6daf1d0,
  0xf0b2a35a142b]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage20 : Array ℕ := #[
  0xdd34e65f0bc2,
  0x317c830ed975,
  0x37b3a500405f,
  0x49bd98c52e93,
  0x9f32e6d0023,
  0x7353a2d943c9,
  0x2b24be53f72e,
  0x1be4dd51b165]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage21 : Array ℕ := #[
  0x71c850cf6230,
  0x26ac9103805c,
  0x2bd4d16ed985,
  0x87dac1512743,
  0x83106197c6ad,
  0x6bca45d3e9ce,
  0x3be0c0b464d6,
  0x8b99f925de9]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage22 : Array ℕ := #[
  0x9feca88aa9b4,
  0x24ec346a865e,
  0x9e155ac821f,
  0x6982bec60bda,
  0xbc494f4c84be,
  0xb02c69752393,
  0xc70c3879e680,
  0xb2381e0e493d]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage23 : Array ℕ := #[
  0x293a889ec65b,
  0xcd5ccfc0bc1e,
  0xce0c2865d3ed,
  0x492b14d107a2,
  0xa2797a50c633,
  0xd96ddc60e9f1,
  0xad5d2c30689f,
  0xef10975f560a]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage24 : Array ℕ := #[
  0xcee40a8cdb19,
  0xd2808c8880a4,
  0x393bb8e3ea6d,
  0x4461b42151d2,
  0x8b22188acc8e,
  0xa9862a4b8702,
  0x7a253b331c8c,
  0x95726da78dac]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage25 : Array ℕ := #[
  0x66eb216c823f,
  0x10fcb73fda95,
  0xa418c6ac3ff,
  0xa4697f80d7dc,
  0x27f38742389a,
  0x9105534f7a6,
  0xdac4f7c917ec,
  0x94677ccb9071]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage26 : Array ℕ := #[
  0xb0ee2c078ecd,
  0x4bfd6b86428a,
  0x7a65dd8b717e,
  0xbcbdd60f967b,
  0x40a856e0ad9,
  0x9263f52a832e,
  0x67bdd7265beb,
  0x908874e4484d]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage27 : Array ℕ := #[
  0x322d6e58385a,
  0xa3aeb73d7a30,
  0xa30c27a0996a,
  0x40ed253896ec,
  0x474001a9aa99,
  0x6cecfc6265b8,
  0xec89791b1d69,
  0x2d60e01aeec8]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage28 : Array ℕ := #[
  0x8c53b3f04426,
  0x732ec49e8d5e,
  0xdb057ec6648,
  0xde70d5e9a02c,
  0x4eb61e893e6,
  0x2af0dfeda0db,
  0xef45c40f37c6,
  0xec554b3726a7]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage29 : Array ℕ := #[
  0xffe8477debf,
  0x5e1c2fc21409,
  0x4e4baadec4a4,
  0x3d088561ef4,
  0x74f4ef47980c,
  0x3978f7c55e39,
  0x6bada5887e0e,
  0x28466b3a36d3]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage30 : Array ℕ := #[
  0x3a265f061398,
  0xba7ebfe4c1cd,
  0x846aac00de2a,
  0x490dac26a3d5,
  0x380473570d18,
  0x7ac956d0cdc3,
  0x6ccff7c70dd,
  0x608346e4b11c]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage31 : Array ℕ := #[
  0xdc2e3e47f1e7,
  0x7b76530b62c9,
  0x72bad03b2249,
  0xb9de898f475d,
  0x2241da0b9a59,
  0x4f6de0569842,
  0xb474e8e10ee7,
  0x99a861ae8636]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage32 : Array ℕ := #[
  0x25e78a595eff,
  0xa6e04be2117f,
  0xbfaa94a97326,
  0xe0631046f879,
  0x44456cba2c40,
  0x77868768cb0b,
  0xdaf8b7ed8223,
  0xb1da709d7d93]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage33 : Array ℕ := #[
  0xdf223300aa4b,
  0x70da930b39c1,
  0x964a0130327,
  0x1b06a7332524,
  0x9132cb6069e0,
  0x51b50453dc8a,
  0x3deab9dff549,
  0x51e1dcb396ff]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage34 : Array ℕ := #[
  0x5b59be6bb77e,
  0x8028cd1935bf,
  0x803a21ea2523,
  0x8a0ef0913d35,
  0xe9bec6d6d770,
  0x557b42d0e73e,
  0xa904badf0849,
  0x2bad212a66a1]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage35 : Array ℕ := #[
  0x6a6845b494a3,
  0x54d532adc33c,
  0x46e5f9dc6a6c,
  0x3201218be527,
  0x9004d7f02eee,
  0xd47d683bfcfd,
  0x789c10b5ed6c,
  0x90f0787d04c9]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage36 : Array ℕ := #[
  0x76d7e5463c13,
  0x6f07e94c6a7a,
  0x588eb21293a8,
  0xa8376f436bc8,
  0x9ceaef927484,
  0x428aaeed312c,
  0x55998a1f78cb,
  0xbcaae66939f0]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage37 : Array ℕ := #[
  0xeb0e3add4bf4,
  0x32be976b686a,
  0xb23068c0207,
  0x3cfb0961e184,
  0xaf821b72718a,
  0x64ef0431bba6,
  0xb8938c2e9c73,
  0x4ed50de776ab]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage38 : Array ℕ := #[
  0x5c272d49016b,
  0xeebdc065996,
  0xa8129128cad2,
  0x894bfe675b74,
  0x73f790bbbd7e,
  0x8d42f20c5503,
  0x158736c45e7a,
  0x4285046682f]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage39 : Array ℕ := #[
  0xa60c9167d2f5,
  0x3644d164562f,
  0xbe19d40185dd,
  0xdbe87edb8a88,
  0x5437d1ac6229,
  0xd594166378a2,
  0x3865da160b18,
  0xb5a4fc0883f9]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage40 : Array ℕ := #[
  0x634c34c85ccd,
  0xaa41555dd7cd,
  0xefe2bea22d6e,
  0x5da94fccfd2c,
  0x99c69807753,
  0x387c380b5d91,
  0xbf781e8241e8,
  0xc2fa88740e81]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage41 : Array ℕ := #[
  0x160ccfc61ef6,
  0x52ac28056162,
  0xd11b14906979,
  0x82b80b70764d,
  0x30e4a49e6d9d,
  0x9c4076dd2b52,
  0xd13c0708d660,
  0x5bf404558a82]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage42 : Array ℕ := #[
  0xe24cf2e6171a,
  0x79d009c0e7d5,
  0x646b818141d3,
  0x4d0e58a4e291,
  0x306ccdce0845,
  0x81b13d7b64e8,
  0x84b72fe9ce23,
  0x7a17ba5a5c1b]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage43 : Array ℕ := #[
  0x8ba676335dec,
  0x73dbe7bdec2,
  0xa53ef6d98917,
  0xa78260284c91,
  0x30f7e4bebc10,
  0xda09fad2856c,
  0x1ea5393b7ac8,
  0xe8b68f1c7eac]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage44 : Array ℕ := #[
  0xa9473c93d724,
  0x52eaf775549d,
  0x7893395582d,
  0xd64a1160099f,
  0xa452d950eaef,
  0x1e2db8c37521,
  0x9a3c4f66e4d2,
  0x7e35becbfc30]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage45 : Array ℕ := #[
  0x40d2a43e6427,
  0x6689f1a3e6cf,
  0xc6e8c58bf1df,
  0x9e9b9ca90e64,
  0x5aae6957363c,
  0x1437c6ec3a0e,
  0x26ebc4ce324c,
  0x53170296dc6b]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage46 : Array ℕ := #[
  0x24fa694ab339,
  0x13b19d0c755e,
  0xc93478361c47,
  0x280e0e7ce2c5,
  0x12e028d47090,
  0x49a7a615e1d0,
  0x22a396c42b,
  0x13a4e691dbc2]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage47 : Array ℕ := #[
  0xbf6c83e20975,
  0xb923a5f0905f,
  0xa72d982bbe93,
  0xb1bbfe546784,
  0xcb87904170ce,
  0xa242f2b805f0,
  0xbbf73672e76d,
  0x7f1850217230]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage48 : Array ℕ := #[
  0xca3c91ed505c,
  0xc504d1820985,
  0x690ac19fb743,
  0x6dc0615916ad,
  0x851a451cf9ce,
  0xb4f0c03c74d6,
  0xd365dae35ad5,
  0xc294fcbfd175]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage49 : Array ℕ := #[
  0xcbfc3486565e,
  0xe6f15544521f,
  0x8752be2adbda,
  0xb061a4b6f843,
  0x7eb7241b0a7a,
  0x8f505b6203a8,
  0x68879ed50bc8,
  0x1f441e683484]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage50 : Array ℕ := #[
  0x5a045f9b312c,
  0xa2e5839908cb,
  0x2d4427ea49f0,
  0x78b0d302fbf4,
  0xa490761c886a,
  0x456c074cb207,
  0x375404909184,
  0xedcf2cba18a]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage51 : Array ℕ := #[
  0x9e4009b13ba6,
  0x299b81a18c73,
  0x176a00c1c6ab,
  0x17ccd9e3993,
  0xe1b13d6e65c4,
  0x21872f616387,
  0xca77bac9d155,
  0xec46764887a3]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage52 : Array ℕ := #[
  0x62dbe5db2de,
  0xef3ef63f9791,
  0xe282609672a4,
  0xa117e413d52a,
  0x189fa59c4ef,
  0xeb8539d1d5dd,
  0x81368f776a88,
  0x36373cd25229]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage53 : Array ℕ := #[
  0x4f0af72008a2,
  0x799933bb8b18,
  0x3d2a11e1b3f9,
  0xccf2d9729ccd,
  0x932db89447cd,
  0xdd7c4f651d6e,
  0x58b5be634d2c,
  0xc5a2a4eb6753]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage54 : Array ℕ := #[
  0xcb22d5a79d91,
  0x6766ef2561e8,
  0x5f74855b1e81,
  0x35523ea11ef6,
  0xb672e5d20162,
  0xe2d3f992d979,
  0xd22593334218,
  0xef2131c2f513]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPage55 : Array ℕ := #[
  0x30319d29a713,
  0x64447846d10e,
  0x567e0e579366,
  0x5530283245ef,
  0x81c7a680eac2,
  0x8e82a3ebe490,
  0xd9c4e6503657,
  0xe83c830e9a65]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4PhasesPages : Array (Array ℕ) := #[packet5x4PhasesPage0,packet5x4PhasesPage1,packet5x4PhasesPage2,packet5x4PhasesPage3,packet5x4PhasesPage4,packet5x4PhasesPage5,packet5x4PhasesPage6,packet5x4PhasesPage7,packet5x4PhasesPage8,packet5x4PhasesPage9,packet5x4PhasesPage10,packet5x4PhasesPage11,packet5x4PhasesPage12,packet5x4PhasesPage13,packet5x4PhasesPage14,packet5x4PhasesPage15,packet5x4PhasesPage16,packet5x4PhasesPage17,packet5x4PhasesPage18,packet5x4PhasesPage19,packet5x4PhasesPage20,packet5x4PhasesPage21,packet5x4PhasesPage22,packet5x4PhasesPage23,packet5x4PhasesPage24,packet5x4PhasesPage25,packet5x4PhasesPage26,packet5x4PhasesPage27,packet5x4PhasesPage28,packet5x4PhasesPage29,packet5x4PhasesPage30,packet5x4PhasesPage31,packet5x4PhasesPage32,packet5x4PhasesPage33,packet5x4PhasesPage34,packet5x4PhasesPage35,packet5x4PhasesPage36,packet5x4PhasesPage37,packet5x4PhasesPage38,packet5x4PhasesPage39,packet5x4PhasesPage40,packet5x4PhasesPage41,packet5x4PhasesPage42,packet5x4PhasesPage43,packet5x4PhasesPage44,packet5x4PhasesPage45,packet5x4PhasesPage46,packet5x4PhasesPage47,packet5x4PhasesPage48,packet5x4PhasesPage49,packet5x4PhasesPage50,packet5x4PhasesPage51,packet5x4PhasesPage52,packet5x4PhasesPage53,packet5x4PhasesPage54,packet5x4PhasesPage55]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4Phases (i : ℕ) : ℕ := ((packet5x4PhasesPages[i/8]?).getD #[])[i%8]?.getD 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4WeightsPage0 : Array ℕ := #[
  0x1001001001,
  0x1001001001,
  0x1001001001,
  0x1001001001,
  0x1001001001]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4WeightsPages : Array (Array ℕ) := #[packet5x4WeightsPage0]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4Weights (i : ℕ) : ℕ := ((packet5x4WeightsPages[i/8]?).getD #[])[i%8]?.getD 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4QuotientPage0 : Array ℕ := #[
  0x5980a1585969c05ca87f6ed28b68d8a74de7d324f164d7575449b024d190dbc9ed51e72ade07e55be3190bc97b0e31a4a9520135949172aa2f69441d,
  0xdb5d1b6f0a7417f6f9cf172667e9944b4bc8eb6a473ad05461e2db3c759fba69864255eb4a29af5d1bafa706decf03e78ef3db4bfcabbd57b3eebebe,
  0xd54a1f80c84018fe8952aaf98417775cee234897506de160a8d09ba1a522da511b1272aaa9b1800ce20f8fa939db07795de99549625c1cf7ed07c6d7,
  0xa70d15e3bc56a8cda389669f1b0a65dde424cc849540d10fc85a2e0a3bf6edbf05f0a37a5b7a4140f80776acc05e38986713db5987c75bbe27461853,
  0x70fe4a37432a3a933e6af09b744d3f8e51c488986f27c3be5521340ad61f1cb474223bd96c2790a4510cc55eac2dd0119c975ba20b059fd376c55a6e,
  0xdf0aff6e5c30422426e80d53cb73b2b7761cda91dc9ba6b4344b22620e352ea315c911bda856359d4d6722264a22cbc13b553e9dfb67ec25eb4641ff,
  0x906afc9a61d108ad3cc992967d24c7dab4ec0620a11dbe1d93e7fa2a896138b219bac5ca7cac858a94d9775e9b9f287fc04ea2cea49cd5181749a972,
  0xc843c8c045f274b9699065a2e19e5bebba7a2496a830fab8794429632e51ac8395220cf9efb6dbe95d6494caced31b57cfcc25115f0a4bb8632cfa69]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4QuotientPage1 : Array ℕ := #[
  0x86ccf52f53dc9a07a5101ceb4e1254534db51a4dfec931d5b9843faf6ada7746f70ea6de71878735735d102e44a30c937306059c691f1d00d5aee522,
  0x346350e8ddba5bdf0c069418eb218ae993a10b80412e6dc658b720743dc4da2b6cad97e64152e822fce129055d576dbbecacce4066592b749d34be64,
  0x256e06ce0a7503a00b643ef91d377b65b9a813e59851f8932dead9e8fdf0b2360e95ece32631adf02328c662d5b2c5fb62b8855b7119b00700bc1009,
  0x5c4b1ed2b0c36ca10ba0e8149c6820dfc3c21bd440d90596cbbab2a92179e892cea0eaa46d366ee7e19ceef6c1152c3a4e9b75710c85edbe73dc4b61,
  0x92157a98727908038f7935dc463e0e07c3eceb7030c3e237e898510a8d5f2769f492121788c7608289485b5b74e9f1fc79f0ae1cda0c16f9e3ac8e71,
  0xb1bafb65d5b4ba99c0bdb2e827ddbfce45541937a873c823c91e67e6501377a22f5163ecacb0fe29572e0aa12860514b89d3f8141516702d28a7c220,
  0x9fd07e5fdb41df483f5d97a86b554004ad325744cf9f73ab3721d409544f98a6eed21c4b6c26b309b3c6664d517c1c6cdc8a8ae546de9c138129858a,
  0x70b37d970907ba29e2828b0bd7ddaca4bcae3ec3c3d382e727b2d9ca930dd6e6388452d39aa9c4e5204fc8496d3dfaf78b67a4d0883d894950ed34e5]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4QuotientPage2 : Array ℕ := #[
  0x6fc8480da9dec94e73cdddfdb196d34eb3fcabb03d7438cf4e9b9d9d730f22e1c8c73d2fcbde79531a8518156c3fd935b7745fa1c536abc419236563,
  0x64ea90cc87a53f94afa34029352d546098c769da561d7e231c374f8e82f84196c1d2237c7e5cbb72faa25e0267d532ef29a21413e107e0f74a5d2311,
  0x25bd7bb4a5ef0208020fe7af4592e9c70ac46a2495ef1d1ab9d468351110d7ee42ad79bcd7c23606fb57615ea1a2d03e06c83baf6c5793981234d442,
  0x79f5760c9d52b75e797ac3072073b24f0eb93e47cbb563815aae676c2201445e35ee75225bb755dc564ec41e4f709a13ba32068393bc1ccda12b967c,
  0x5629afaac7e2c5fa0bdea88ee4f5f957fadeef6187961b22dadd51c73df1d04bfc50ab0893937c492548cfd3c8f0ad1e7e5bbda9bc090efce2083941,
  0x63a546dceaffd82ed7de0e559b8a630090a7105ca27dbc5b20638b8b3043247c3edf1282ee8cae2a6a88bf95a3193af4467292d3a96db88a5b9d3522,
  0x703bc5a2a9c8028a31a3496a8ac861e7ad53bc242c90f26f1ccbe0dbe227a0a86a474e76ed6dc99f85fcea90ddd4456946ce1ec73d3aa4c3cf9c1bbf,
  0x72715e0b14a4be090b74edb83ce54ee9e3ab23fcd74771adbed0570fc9988c8e85dd5d00a5c4d4755ad4dac10c15630fb04baa9bb04ed2ec63d405df]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4QuotientPage3 : Array ℕ := #[
  0xb3a256cd66900c0104b15bf05ad01b563348aab6cd2c977933d22c90bebe52c02038d2f69eb2f0deba5be6bb294690590d884955760a8e920e5bc87d,
  0xe9e37ea047b57320294336b37decf24bcc9c2bbaa27838a2a05bc9a9166fd2499b1139b784aa642992c7725576c9de816faba7a000788f20310ebaa1,
  0x3cfc2dc3598ab5cb6ac43dbcd253756edcc126e7ad988428b6b13d654a79caf804605ed66201ab9d102ea8c12576a5393c61c5b448825a7dc91fcbe7,
  0x1cc57543d90b5d30d4545b9553991b16c05e42183b1337d2ba3b48824d008bf10072368c47bd36df7aa72383e4c868f7e12c881911e14a0298436164,
  0x6d13522e03db9a77b02c8238dc35141facf68eb77283d8314f11cb39b41284da5491eef8bc3defd6342e7e9b8418b290dc667457d559da98f19b766b,
  0x4268c3a7e9ba694d8e861eb693081887f03a878cff42be7772b90408a08aa9cea0785a756c90f6c9e3140614c22822e75573bcb92d090f85df9a1e10,
  0xa8152d79084eb6c33c3895a29730b35bf39d512c60149969e54a12466c3a9841e3aea6615754b39f3512e4f87cbc6ea9deb36fd3cd699f46dd94a758,
  0x8c2abb34836bbb641726464e9a3ccc91f9d2d0f44948da4d8d77328630878d4759632b5f1fa4ab5b6b05cc07377746424701871f0c8cca89742543fc]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4QuotientPage4 : Array ℕ := #[
  0x33f7f9ae562bb4ded18acb56b23ebbd505a6879c9dc170479ad7b905ab1d011af04da663d0c6a497651eca15f1d317dfd63323c2a671e2a63773da54,
  0xac17e7d764407a2263dddade77b2b7b4b6ce77e4db0bf056912785da91b237aa9a49e712330cf961b1eb38d40a3f52d71df85e7b484e7f0c2de19c38,
  0x6c339fd3b75b44eb0c1a5c6f6be7c0166e34a473fbdf1af75e09c1d52062015aaa0168769651830a34ac0fa00dc06c71eff5c15fb86cad898e6f7cba,
  0x6f01eec2125c590a1802431427fea83c2c415c67e631a1a37eb38261b945386849a1857bf01e72bfb8809402152e6251dc54e6df0b3ecb2ccb63e77c,
  0x8c7724517811a802bd5128ae19abf2c9aef6d256bf84e396969370acd1927cb5921124eedc9a7646920271a4f441be9c29e36d3efb3b2bd9677233d9,
  0xc32b9448a68be38d1fa1c0f0a1de63f04397a188ed1b4dc648a6ba1ae32f92f01e0c2a8d772a91015c422c060c48b5897ef202e45d6fce794e09124d,
  0x367626c33c3fa42515d981874544c1a4b57cac3ce5d2b4c17dd6e5b91c81b336cb6f1e4aeb54918f085d7f6c26b88ba70ed6cd6694c666980ad16505,
  0x9cdc628235b5d3c37da2acdd422cb08ffadb6bca3ab066e24b45fecb57ba054da816762b9e783a9a4bdd70457d932778495c60722009b23bc3c9f191]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4QuotientPages : Array (Array ℕ) := #[packet5x4QuotientPage0,packet5x4QuotientPage1,packet5x4QuotientPage2,packet5x4QuotientPage3,packet5x4QuotientPage4]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4Quotient (i : ℕ) : ℕ := ((packet5x4QuotientPages[i/8]?).getD #[])[i%8]?.getD 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4LeftPage0 : Array ℕ := #[
  0xf50ee1fd5d57c51df57d4ef197e0dbbb24cac5d214118f565735042a01a62c42931974971c3b0c40c1561e36398939642c397ad158871e629ea014d,
  0xcea86f0c82d29c96f3d413737b615e2c2bbd10940c34390fed84f5286d5edfa91115f19329213b928d337a4510da5d142b473ac27eae7ff0002bc7a6,
  0xd746d5957ec73cd99635825319b5ba9d0a80db40ee12309c56d424a034ac88d1a51862639e34d247ea8c1ea4fad634a25aaab69c30617b1e6850b32f,
  0x5886995299e500f5f971de80ea53d5460475d3c557e83cce634a4f96b92dc2cce6cc4daf55340541a84fdace1bd0a51153a5ac943cdb742903b602e4,
  0xcbc288cc7dc9264bc06065dc6408ab14275bec3b6735fe2b86820128f5029e33d5854ccad5b053cad47e13376f02668d477962bfb7df121801a6a84e,
  0x787dc7c5bd06030d35a3149946361c14a959734174f09c6c23a9e0b1d1954bb343d1da554947171f2c2c1b195b17a9de96828808a4aa56ea500d55c,
  0xe80ab23a597725d71f5951cf6006d03520bd25c1431403c99e998942e4351d7ba0df7ef1cc6ee3c3fa65777d8ec671e412f5a736c631d1fa904b5195,
  0x14ba419fd95fdc82c6142ba7d4b29364c3f457dc6ed1dd5c28514471ddc7426a2a2922f10d749068ab518091e297c9661f8eaba74cfd9b35bc9eb973]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4LeftPage1 : Array ℕ := #[
  0x4335ab2f1351e584563dd5edea090584bd6b02b89e5163d0223cb1b17b05cf0382148c227f4e259e0be79c30f52259670b25358bdbb587dde2c133ef,
  0xd3557bce2033a9affcd0e9fe5f4729a21dc65cd7f55a2e2587400b20a016228a7a4f5e330d42b95a240ba83a01746bd593548b73cfece32674132d1,
  0xdd1d324b9fa62b3e262958f0e33f5dc1333a62967e41dff04e9efd92c683a253eb4355e0e11651355859b4b30b832d2ae8adcce39941976369ab000,
  0x795e861018332b523da08bf89bece9dee1f5e08a77f67dd158e44d3819bc99218d009cb5bee47c060911353912e18aa38dbdbee4e2d57ced8158847,
  0x5f85f03843a52e5e0b6bd49ee2b113a3f4a94f3eb0397dab427cd67534e5a4fb9bd036d0139847787b2043a2151b3c30abbb7229c6cb6aeb7ddd4440,
  0x15abbbc93052a31ef85ffc6eafc65d4b5d56a011e7dfb0e08234ea94423881c1ba64d8c48274763a09fcbe43058b5e2c9ae55de61dccccc4ba459848,
  0x82557739f5176ad1070fe5879b84709204cb83480c077925c6837b611b08554b19e6fe44870b1523fe438afab5ab7be92c201d1dba6c0531b72c3c0c,
  0x8790fce5b201065ce2c7127e740f08740aaba45d6f27e9037a126a12b8e8ef228470f82c9aecd7987e5ce6aa614d714d3f72e535c229e3835bc8d423]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4LeftPage2 : Array ℕ := #[
  0xd0bdc91ceb2c7a1c38995eaa501e454380df9f4c4313c5f504cb7ce7cbb0613c2aa6184138c72e4236ea8d34f65c9da8189748112c614a9858046033,
  0x839c775bdbd28368e5e4330c8a9390d36885263def8d51e0f09c250eb6ac805e16d8520ad9f9269093a445f0ef9c1a4c9c6d92683656a412db6813d1,
  0x3293cf53e2d7c69503565c48963262a548152dc5d19257d35df7b978403f47eb589b52ad1e22c125e9b2748c2c995d93463d2a060027747c4a700e8e,
  0x16fdea5bc9fa26cbae15351fad6c51dc8c14d3e7633fbbd592fb2697eed77dc5ffeb6cd7b444a72f1287cc3cd20a3a3e3a55a15bb8c0a2002fe2a6bc,
  0x7e2d5e5e3c55a88110b877780dcbd334d9459296fcc40852e8a2f792ae416ac081de7d452cf228337dafdf1b9421f56c23a554833da77678f5c3c451,
  0xe7feb19729fa226c5bb78db7a0e369c159772c305bafd25729c4735169001a51728bcb9c0dceaac06a115b142c5ae554572780e9619ea3f43399a99d,
  0x63f6ed3fadebeeaeb39e0bf996b9db2f8769705446c0355a860536d19d6794f7da5c3451b947ec23085680837312327d8396d08cf14bcd637b99d295,
  0x9e9be98a5327278e2021228fda64be2b612b555b09ca09eba74e5b66894e74428c197b76c99ec9839b051c6d694211797a993fa7fc78adf0d185f646]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4LeftPage3 : Array ℕ := #[
  0xe6b166149c5708c4bb07c4db72546326aebb4a18ead5c8d409e5a5d75436026d027766f160b9090f689a4e15d603b3c104786e1e7d17b89d8f46fbb1,
  0x8129666bbe8a29b04385755a2b623b8b6e4c3248bc4b7df336b27e8ce39d8592f003e69a5bcb1531603c7c37d32f743d4c52ba9298b820db68366024,
  0x47d2cb033ede06f0fdcd39e70d423cc25bf09945c08777865cfdb36dc48a30e8013c6cd4d2c49bbc055847c4bf9c5dcd64672d3ece7da604811e15d1,
  0x1bc912b7864d765bf5b2632896391042b41762c5ce5bc943b04d0e706597d3593dc5a9b9aaf9261231d3ec6cdd62e8cd5c664c49e1c7bce158defafc,
  0x32cc1eeb3743e55918dac410ece17b8a499246387b5adb0c17c71ba61482c94b7969dc76755d7f6dd3f0ac7ac9b4fac672006d7c67dc01d0e144f299,
  0x3227b74339527f6d31da068b6e0117384e9f739e3d81b7283f3a7f516d177b9b5ce626dce5bdd7df6675c9acfae4a7325ea8970d48e628895d32e9ea,
  0x3613875de75ccc7ec133847a8b9ecfaf79dc18cc6085897c40911491c758a8e1794b830a2195923e5259b364df56db3faa3c3c83f4ea59e030b8c433,
  0xf0578c967c6da49ca1dfc48163da3b6e38d91637a0b1b7add8bae854778e344a4cb92e5c1f5b940aba946b03f22472d4894bb954520a9a9e173c80d8]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4LeftPage4 : Array ℕ := #[
  0x1ffef69728ef160f0128000572c4ef9cf25253c09b05d4cb374a66518681e9a04fbf5e4f0977e813b261952403c64096673d8025e2daa6986c250139,
  0xe08b86c814c3197eed38e14cc384f5d5d2e639ecc10050a8d4d1cfd4a0a46435c3124c382a96387816a5a9552113e98da683740335363cc8a981040f,
  0xe043aa0199e3449d1d9cde1234d1855808e1eb796a9cb1a9641b069657e0c5e4ff73a3bfb25104e8f7c07146e86a8033b219b0e0ae1982e473514b9d,
  0xcd3442f24690e57cf15d59c4c08d9d45d709cf63a26a39e8ab6212d7ef67790d7abedee68988e917297bab9c0026d059cf30793025837d5ce1c5349,
  0x3970e600e9acd91e4a63f05f4287ea1fe703936923713d59b82b20b1a8c88a545518dc664b3cff666afb1acc582a01ca196a6671b943cef4dc1248c3,
  0x3f81f9edbd0a2bd2d00c92aada1e2ba198739b008ba4b4cda86ff5fe547cc60fbe591076efafd4c94e652c42f57dab6e8a8c4ed839ad62153d5762b,
  0xa85cc0622a76badad750d923d6be03d54c5d11f3968793109756144bb2dfb66a65a0e7a65b124dae0c40d5782de89a305c1de198a8220294d25ba0d2,
  0xcd971189f07b2b1454dcd1d516b6ebc02d98e757df9664d8e7ce878eb5ee83a1349a9a3d99949d5756586007363687fa67fc822f38ae32cc8c196b04]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4LeftPages : Array (Array ℕ) := #[packet5x4LeftPage0,packet5x4LeftPage1,packet5x4LeftPage2,packet5x4LeftPage3,packet5x4LeftPage4]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4Left (i : ℕ) : ℕ := ((packet5x4LeftPages[i/8]?).getD #[])[i%8]?.getD 0

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
def packet5x4 : Packet data 5 4 where
  shareDepth := 2
  quotientDepth := 6
  phases := packet5x4Phases
  weights := packet5x4Weights
  rawRows := packet5x4Quotient
  quotientRows := packet5x4Quotient
  leftRows := packet5x4Left

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4SharedAt (index : ℕ) : Prop := packet5x4.sharedWide index=encode data.radix 40 (data.scalarRow 220 index)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom0 : RowRange packet5x4SharedAt 0 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom8 : RowRange packet5x4SharedAt 8 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom16 : RowRange packet5x4SharedAt 16 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom24 : RowRange packet5x4SharedAt 24 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom32 : RowRange packet5x4SharedAt 32 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom40 : RowRange packet5x4SharedAt 40 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom48 : RowRange packet5x4SharedAt 48 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom56 : RowRange packet5x4SharedAt 56 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom64 : RowRange packet5x4SharedAt 64 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom72 : RowRange packet5x4SharedAt 72 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom80 : RowRange packet5x4SharedAt 80 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom88 : RowRange packet5x4SharedAt 88 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom96 : RowRange packet5x4SharedAt 96 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom104 : RowRange packet5x4SharedAt 104 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom112 : RowRange packet5x4SharedAt 112 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom120 : RowRange packet5x4SharedAt 120 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom128 : RowRange packet5x4SharedAt 128 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom136 : RowRange packet5x4SharedAt 136 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom144 : RowRange packet5x4SharedAt 144 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom152 : RowRange packet5x4SharedAt 152 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom160 : RowRange packet5x4SharedAt 160 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom168 : RowRange packet5x4SharedAt 168 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom176 : RowRange packet5x4SharedAt 176 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom184 : RowRange packet5x4SharedAt 184 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom192 : RowRange packet5x4SharedAt 192 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom200 : RowRange packet5x4SharedAt 200 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom208 : RowRange packet5x4SharedAt 208 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom216 : RowRange packet5x4SharedAt 216 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom224 : RowRange packet5x4SharedAt 224 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom232 : RowRange packet5x4SharedAt 232 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom240 : RowRange packet5x4SharedAt 240 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom248 : RowRange packet5x4SharedAt 248 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom256 : RowRange packet5x4SharedAt 256 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom264 : RowRange packet5x4SharedAt 264 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom272 : RowRange packet5x4SharedAt 272 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom280 : RowRange packet5x4SharedAt 280 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom288 : RowRange packet5x4SharedAt 288 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom296 : RowRange packet5x4SharedAt 296 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom304 : RowRange packet5x4SharedAt 304 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom312 : RowRange packet5x4SharedAt 312 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom320 : RowRange packet5x4SharedAt 320 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom328 : RowRange packet5x4SharedAt 328 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom336 : RowRange packet5x4SharedAt 336 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom344 : RowRange packet5x4SharedAt 344 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom352 : RowRange packet5x4SharedAt 352 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom360 : RowRange packet5x4SharedAt 360 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom368 : RowRange packet5x4SharedAt 368 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom376 : RowRange packet5x4SharedAt 376 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom384 : RowRange packet5x4SharedAt 384 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom392 : RowRange packet5x4SharedAt 392 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom400 : RowRange packet5x4SharedAt 400 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom408 : RowRange packet5x4SharedAt 408 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom416 : RowRange packet5x4SharedAt 416 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom424 : RowRange packet5x4SharedAt 424 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom432 : RowRange packet5x4SharedAt 432 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4SharedFrom440 : RowRange packet5x4SharedAt 440 8 := by
  unfold RowRange packet5x4SharedAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet5x4Shared (i : Fin 448) : packet5x4.sharedWide i.val=encode data.radix 40 (data.scalarRow 220 i.val) := by
  simpa only [packet5x4SharedAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom0 packet5x4SharedFrom8) (rowRange_append packet5x4SharedFrom16 packet5x4SharedFrom24)) (rowRange_append (rowRange_append packet5x4SharedFrom32 packet5x4SharedFrom40) (rowRange_append packet5x4SharedFrom48 packet5x4SharedFrom56))) (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom64 packet5x4SharedFrom72) (rowRange_append packet5x4SharedFrom80 packet5x4SharedFrom88)) (rowRange_append (rowRange_append packet5x4SharedFrom96 packet5x4SharedFrom104) (rowRange_append packet5x4SharedFrom112 packet5x4SharedFrom120)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom128 packet5x4SharedFrom136) (rowRange_append packet5x4SharedFrom144 packet5x4SharedFrom152)) (rowRange_append (rowRange_append packet5x4SharedFrom160 packet5x4SharedFrom168) (rowRange_append packet5x4SharedFrom176 packet5x4SharedFrom184))) (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom192 packet5x4SharedFrom200) (rowRange_append packet5x4SharedFrom208 packet5x4SharedFrom216)) (rowRange_append (rowRange_append packet5x4SharedFrom224 packet5x4SharedFrom232) (rowRange_append packet5x4SharedFrom240 packet5x4SharedFrom248))))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom256 packet5x4SharedFrom264) (rowRange_append packet5x4SharedFrom272 packet5x4SharedFrom280)) (rowRange_append (rowRange_append packet5x4SharedFrom288 packet5x4SharedFrom296) (rowRange_append packet5x4SharedFrom304 packet5x4SharedFrom312))) (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom320 packet5x4SharedFrom328) (rowRange_append packet5x4SharedFrom336 packet5x4SharedFrom344)) (rowRange_append (rowRange_append packet5x4SharedFrom352 packet5x4SharedFrom360) (rowRange_append packet5x4SharedFrom368 packet5x4SharedFrom376)))) (rowRange_append (rowRange_append (rowRange_append packet5x4SharedFrom384 packet5x4SharedFrom392) (rowRange_append packet5x4SharedFrom400 packet5x4SharedFrom408)) (rowRange_append (rowRange_append packet5x4SharedFrom416 packet5x4SharedFrom424) (rowRange_append packet5x4SharedFrom432 packet5x4SharedFrom440))))) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4WideAt (index : ℕ) : Prop := packet5x4.quotientWide index=encode data.radix 40 (packet5x4.quotientAt index)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom0 : RowRange packet5x4WideAt 0 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom5 : RowRange packet5x4WideAt 5 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom10 : RowRange packet5x4WideAt 10 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom15 : RowRange packet5x4WideAt 15 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom20 : RowRange packet5x4WideAt 20 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom25 : RowRange packet5x4WideAt 25 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom30 : RowRange packet5x4WideAt 30 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4WideFrom35 : RowRange packet5x4WideAt 35 5 := by
  unfold RowRange packet5x4WideAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet5x4Wide (i : Fin 40) : packet5x4.quotientWide i.val=encode data.radix 40 (packet5x4.quotientAt i.val) := by
  simpa only [packet5x4WideAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet5x4WideFrom0 packet5x4WideFrom5) (rowRange_append packet5x4WideFrom10 packet5x4WideFrom15)) (rowRange_append (rowRange_append packet5x4WideFrom20 packet5x4WideFrom25) (rowRange_append packet5x4WideFrom30 packet5x4WideFrom35))) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4ReadAt (index : ℕ) : Prop := rowOK data.radix 3853 448 40 (Packet.scaledAt data index) packet5x4.sharedWide (data.digit (packet5x4.rawRows index))=true

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom0 : RowRange packet5x4ReadAt 0 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom4 : RowRange packet5x4ReadAt 4 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom8 : RowRange packet5x4ReadAt 8 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom12 : RowRange packet5x4ReadAt 12 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom16 : RowRange packet5x4ReadAt 16 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom20 : RowRange packet5x4ReadAt 20 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom24 : RowRange packet5x4ReadAt 24 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom28 : RowRange packet5x4ReadAt 28 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom32 : RowRange packet5x4ReadAt 32 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4ReadFrom36 : RowRange packet5x4ReadAt 36 4 := by
  unfold RowRange packet5x4ReadAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet5x4Read (i : Fin 40) : rowOK data.radix 3853 448 40 (Packet.scaledAt data i.val) packet5x4.sharedWide (data.digit (packet5x4.rawRows i.val))=true := by
  simpa only [packet5x4ReadAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4ReadFrom0 packet5x4ReadFrom4) (rowRange_append packet5x4ReadFrom8 packet5x4ReadFrom12)) (rowRange_append (rowRange_append packet5x4ReadFrom16 packet5x4ReadFrom20) (rowRange_append packet5x4ReadFrom24 packet5x4ReadFrom28))) (rowRange_append packet5x4ReadFrom32 packet5x4ReadFrom36)) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private def packet5x4InverseAt (index : ℕ) : Prop := rowOK data.radix 3853 40 40 (data.digit (packet5x4.leftRows index)) packet5x4.quotientWide (oneAt index)=true

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom0 : RowRange packet5x4InverseAt 0 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom4 : RowRange packet5x4InverseAt 4 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom8 : RowRange packet5x4InverseAt 8 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom12 : RowRange packet5x4InverseAt 12 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom16 : RowRange packet5x4InverseAt 16 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom20 : RowRange packet5x4InverseAt 20 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom24 : RowRange packet5x4InverseAt 24 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom28 : RowRange packet5x4InverseAt 28 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom32 : RowRange packet5x4InverseAt 32 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
private theorem packet5x4InverseFrom36 : RowRange packet5x4InverseAt 36 4 := by
  unfold RowRange packet5x4InverseAt
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet5x4Inverse (i : Fin 40) : rowOK data.radix 3853 40 40 (data.digit (packet5x4.leftRows i.val)) packet5x4.quotientWide (oneAt i.val)=true := by
  simpa only [packet5x4InverseAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet5x4InverseFrom0 packet5x4InverseFrom4) (rowRange_append packet5x4InverseFrom8 packet5x4InverseFrom12)) (rowRange_append (rowRange_append packet5x4InverseFrom16 packet5x4InverseFrom20) (rowRange_append packet5x4InverseFrom24 packet5x4InverseFrom28))) (rowRange_append packet5x4InverseFrom32 packet5x4InverseFrom36)) i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem packet5x4Good : packet5x4.Good := ⟨by decide +kernel,packet5x4Shared,packet5x4Wide,packet5x4Read,packet5x4Inverse⟩

end B430Numbers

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

namespace B430Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
local instance : Fact (Nat.Prime 3853) := ⟨by norm_num⟩

private def topCoeffWordsPage0 : Array ℕ := #[
  0x96a0eb3e53b12ffb21a445e0ddc5d5d7102a1f215352c19cb92b8e4fa513b836e022c43453d5673f7c59a57a100d8e47657885a868315ad60f4e845f2a0cdb0a69c54e4b207823b33f081bd573cc9093c8bd5b828dc84e796eca7692f0eca7d82728a5ed13e52eee14e22a102be4dd3236954c61d42a01792acc556cc17e1ff62dc161a811ed241a1676490a910fd185d30eeaa5592d5b7d240ed1719fde9c3a5e4a9625f84988cd25cc5b0f020acfc1fe53f571527557aed239e3ac456ed7b7aba64b10ab947eee945f5c4c78159687a70f0bf090cce8d8ae7830af92c6c65ef109b47adc1da2373ef943edf56d482d3790b49c1b73b8ba15dc324f7953264f89cbdfbeee4f05ff48eb3b1421f61de0f99f41868493061fcc07201e8b09c9e17ea47d3492025f1b0e1ddc730b745194b638adb99238667285531e3a7d9a39150a86c7ad4a34db2129219f61bae3e2e95752719a20b7d417f92e6df616d1e42558f7679895391236b7b7eb2d1560b3dc5fd2aca461966f1fa33f34e7a22687126c8313787d7207e77a5d5b363a4df2ea38cc7ed24b5a64512dc94293597bc212c1845c6239bd3d4d932ab07c0bba877a75e5999008cd5bda921e9c297be22f0c911f9d65fbd170ee3e76ad8686346b1000ac39ec51f25abeb037e038c2d15bee78e2e1cc297b62c6772012ccda60aad79826a1890fc2f1426c81c88bab327ab93dc3156014ee2d25bebfecc298199254b90bd1dc56521b6e17046b6a5a005551e99174819ba6cb83e6fe96b615976f445d366d8658f8b8a342576ca85b388280d80a9097f03667733e030d9ec1cea2d7ae58e88488c7e4d3324eca48d552893bba1220379589653bc89c91141be043fc35ddd39e846fceadcfb6195fb8c409101c924055be67a8bbc004bfa757efba1a25ae34e8,
  0x5b026c8db5e6898b4bdfebcb161d39ed2924e2b2cc9a30d3cac761a6580ad86b88534b9162cd0f103d04b0ab823114529b742320b94a8cf8c9ece22ee45173e49244e28aa9ddc451a10bc5593b71b0dc858780e4136e0a16d0a152f637b3c8db623936a61aeb2fcd59a422736c9dd94a561fc16c71648899d610c00a4c3215067f6efbc269e8cd92b4abe9647e8510c30a2150cb28b81c67750ee2a9c1ac394069705c69903f4938b126147fba54106c7be2510c8c017b1014051979572f71e1a6a0961d5251d702d28e4e72545d68729c0f6c8ea4e793ac1bd85f6dfc8dd27628a03b5a0843b82a45ade1a33d79c89984a6dbe148ee34d10bc3728be6e1c509a4016810c4a86c01bb1d1171c77b468310d7933752b38e78079300727a4ec666058bdcd2f2ee1c04120210ccbd2d235673fc4325c1cd91572eb17209958f8009e4113968b0d7368ff870e58a030aacf1648be86b70f7a9c6d70cc86c9ab207886460c28d557c78ce22fe3009806eb3f79fa7581b631a8557371cc52cf61975b6d2234dcbbaf21c555a13f245cf304f1c2eaa6483f2c4187a3c005eb795579a1824c36a3edd62be432ac3624862efbe8db2762a7234808ffb2b5d7267bc2c684a689a2e0e05b7bdffc8c0de1eee5c62686f7c8af1beeee8e17a187596dcc3d6d6475c72898af876a1b9564ec0ec83bb0446b6ef09ca6f3b719809483621a6ba2261cc371d2ce62b60f99bd7550f9112b574502f5e7d5b2c64970409f05df5f2b8e48a832a2d0b205f5b5b20759ade591c8fe49dc6282dd20017e784299b2d4a9ac46b8f4d121495061a761e87a7d5653c7ae7113b208434f56562a66c710d94da9db33e228aa325cebb6a1bf3a22a95f77220a568c44442d07929676ba3bc76479b7db7268814b19e670c55d0d2e7a4214531c0ef,
  0x9321d2c830ed9405bce840ff6c0eb8699e8d63c6545233329ce48a0de3cbdc1d1759f2bc1f3604e617c496c25078f55167a8847f5a7f9246ea219d12756622d12e67755798a1c37a379ca28e556b121b83bbe1f1de8ee611d9853e2bc2e6f7d8a88c5b9facd41b1bb7c50bf69741410a063ce513177b5acee864d96155ab0f9cb52ee2b71b11838e497cb7c0fb5c50cc601e0226391d9ad7ca24765e5ab41fbd985b64b23e5f72aae12112237a5be51bcb66335d62943a35b82d5ea5001e814d50e2c1a0d1dea4b4a85e12ac00de04d426aecd52a91edeb107d5bac7a8d7c12daca8f1a6b5b980b48724c26ed508342488e880ee8b337082d64631ee7d7d6ab6755699e4f49d5306d57a462d59b08050f756aba6f0bc597c523144d94e9d9da41007d7ac966f32b135ae26cd768810e7527f9c18084d3c38456e3a2b319b4c89b4b816976040ca830e7ecde81206970b6e82fad277e4145db77f47af8d8eed8555b343565d9b0c133d001f51fe35de26ea3f09fd51cd451911efd42bc140a06e355c8330a5cdc42b212af7fd4400beae8169e433f945428738dcdfac7b7d9f2bcc931648e1b6a78219867f96b830501b92898fdd81943f5784e5db55ed182bbb22bd2d53dbd5ee479e5c6faa5ea13892b87a54d004b9741d07f4820254e50a379f4da9586cdbb57339e6d49c68b68cdba87f9237ee7a5e7e91331232bc1298457d6cd4b82dd3d37dbb3baccdb677b18309f4a21efcb64214003203ad74d06477fe980ab4382c039d31b741201b5ad71c89a0bee184e175ab09d88ffad3ebe8bcb7e4ba5b2c761b6208c2341f52c0c8989a5f2c39c3a774b7702c85b2700c8517e104cb959bb56ecefc6d7e9aa8eb7da8efb1835b6d5678750e174b3de6f75c6d3ad006cbf74b21cedb2d6b0b9cea182b763fd9b3,
  0x149bea7561c3ed60e48bdf0c4eec76976737cedcba37ca075f0981ce9549daae7bbed5f9e3fcc9d6893166828e8ad9861474682f4ece894983e9a6aa135343a332cdb95413b7b9ce6e6e1517a6b0e9b413655340085510d4a2a41c6365a6971c4b107cb86d8e8b52723eec03803cc30481d1657e99a4d0c6b82e8804a77d0dd12223293beaebe113378bc2dbdf4270d0e834a6cd169472d87c0cee68d250110b40dde359d2153a94258707e5bd4a6cc55a78ce11130ca0e506550dcc54adc337c2e74f927e0e6a60c411e9c1447469b62bc84b156548ec9b08ea0cc96245450e666a31269cca1845ee36d93acfa438061a456340dde8c2fed9e7ed0f69a2bebbba139da2ffbbb93dd2cc2a7977e721a221d9a9c989e6fe8384920b40b54eba7d31fe71b7c3d63ac3821d3b457ae2cb65ba7794b7999e3a8395b5141b7b7c91bc6cc1f5ce31f17cc49b905bcd6ac004060a0e70431911a595240fc078829c3bb42726a8e433090e3a2f8c113df059285c18b5e9bb83c35b42e03f547401a2280bbeba5f7ae9836678d053932e4be5f935d6a5a7e00f5db7ed6066f2467425822416cefce7972aee34b1846eae0d8ae900c272aa388d3b350681a2cb2ab3d10611ea768cf1a167d011ba94de95f580f022824dcce291a04db9172ce732616b9c30360d834d6946edd7b4db7a064d22b10cfb4b6798871135e45473415ee35e9e00d19ba8a239f4224a35e47a0d499998b752ac8a56e811e076e919f7026c357e4d61579dceec1b3cc46356a9cab4f07716035e46f36e7238a9bb1e4782c376811e73900754e597c541713e53f2190db067a9e738e222971d34ef3e710acafc88dc7d6f61e0d4d4c787667bb507bc78e4a1b734d1ab80b4dd4216c64a3884b78e531e910ed1170d5df7b498831049b0644eb5a06eaa,
  0x61823266b0302d712a1eb0a712f79f4b1376da6dc64775be0df5206972c8a758aa9c3d9a77f3f416a4904357424381b67f46c2a5047e94c90eb2652fa260c5b5504f10660678ad57ac4ecdbe56f1eb71440bab80d14dc096619f96d48f4ce7329e5822e66a67bfa605c0d34e0420336a4d4698fdc64080d27cac2a26d9011014a2b3f9a37cdc256327802a455941ba98b14733ad809a6592fadaa43856405c68fdf2c4aabee9ed05f0c7cd10206312cd9d3167e27c32333b903673d9b0277b241b8e82a3110b5f5047b1c001f0a0ba365c7c65774f28a2fd7e7d2f3dc142cec80c6ceed1816b051c4d3ed7272193095dacbc5782c86e74931c1b3ec920e68eb9d94a4356a15e00e63d5dc4c23717c2c041e2f2ae33a4d223488bcaa29da5c6ba831a53e039bdc5703d3cb67414b2b180d1659890329dbcf9d0b52f86e89040daa799e5c18285b98025d659760a920df11c5b0a0aa7519f47aad3a31bf0939d11716c0d205c22c8f3d8379109028d33a6e90228a91ee1dbcc2d65ce70056d10bb47f398c2f165f0212fca26aa5b171268f8d3188310112b4c31260030747b72f06d6d32c4e5b0723460c886cd9d4e07ae11adb3650826943d8aeb69755e190283fadb1fa17f56322e018c3ac90e083c541e7055f3861a513fd1b16f512215bc272d4b6b328989e2eada478f0818d6d161f5b76905c777fb380fd2dfcd70ae8ccd9782abca9d3443948d674308896464f55109dadaed254ec845b53be324f7e87e517640e601a06199e457de369d601f73f56cd9dacde13ea393319bce4a52fe8a5dd27219b7c6436b5f98931484230e648501564b8f4610586596b81f9d706a9127ecf2ba9477664db1098df5b44107dfe380d6a9cc759a962e3833bf389262cac13e126eecc5ddc836cddb7973934f52b32a4da2,
  0x3d506ed6be54a0147c277aa41f6b186e72cb4a61842847d837496fa8181661b56ecb7e36a6b8dfa23792a0b42ba9c7da5b72fc8e1cfd15bd8f9808d9dda40a961308dd2346afbe753503011d51e9a29aed3cc22109f706ef148c8436d75668f901755ec9e38ca9337c9088ddb820a1a8082c0f9a8c21407a4736590281d0deae2c4cbde6d926d582b0e7e0687eb35a573d477e0774921b761c257ae0043e9f07a33eb295cbae218a14c61e25da218ea6b2c97e4a6746680b46e82eabcaa59acb094d57ede3f7b8b486c01ec0cdd83c7f8b8bb692f3718e56a7ea6514d1e30310d22f847c492db83d144f9f1b4b3cccbfc547f9b52b3b367697aa03651635166d3e537f92af15ed965f5a57853d45dc78e3402a03e1b5c32c7e1b1424eee6f79f84fa313567938199b16e74e5c2b893e84ab4533dee2e6a5347c10378fd723e01ea26d6819405f199d53e4621eb06e3d4eca4a2dbf39853002ac62c4bb03cbd95882515ec571d9cb05c5ba8ef3e0d923796338dde1ab5f98fdbdd58e47f884b4ce780d4270c9a21572f7b0bf37ad88d3d22ca96a4bcd1814acdd78616b34560774bc7db27b95adcee73f762e489dc74e8a12a6cbe47d81104ebe7d715966a2589825c5c76ff41128f55003196454e0a8ebdd5e4de3e8df43eb12b4abe120474d9631597dc9be77709cd7e36020a195b54eb4e0d9cda370ec0cb013b64836a869c0ac64269dec2862b56f044fe24d0fb9833b7d539fd418c26bbd598714464fb5298f343a4108a5d57ab454a32f1e39e0c52af3c02bf58954c18bbacef020d40b34e7335301712972acfed5061e7e613eb33f031ec4103db132bd71ca262a388599d9e8bb89a41e7ece5af244733354391153ba7694946940c0f1981d82da00386d4cca95e8089df0aa726faa5d0126d48ce2dfd49,
  0x88599e5ea043d18411dae271adbd5a90feca892b9ce78262117025d2e223e6a1569ba49c1d2e8298084ae0e49200778951935769ce57cc5afd8062849b132f40eb77cd80b01a165f4be277bd52fd46411a706de106adbd52b5389f552d0ab5ef3be09135cddb99cbd897824e4d97b3eb8970994ae1a936f136d32615125c1de955956b336394700412b342d997e423528af1a71f7d2c9f7ee0331a4abe8dc6bbfdcbd6ef069220114197351e1e789bdd509d3cad719df192582c355ac782fd4bc0340a712a2c3d5757e16139b27000a0dddb6634f77a40017cfa82e71c6162491040610020a5ad4072e130d7e61c2a7a5fa1cf04914b50a2b6081c3acb66b0d64ba53c9a36b5dd039ad8266b81d861e9690870dbeecb4b590a094e750aaba1c751cab5e07efb14087d1fbe2c5531632a5338142da5288d9e0b28b62f0cbcea7d5967443deb4bc91204a00e8739912e1a56fb18b28cfd568e9fe18b0c9f9dc7e3949ce0d09f40f3748140ad0729d3065a15e87d82b3c0595e4ed2085933c8118e5498c282f26d6cf329b75607c3a37eb612440bd7fddfeb1c87e6044a84dd0a7d3d65fcc4a852409403283d54cc17d45fed9746bdfb4bdbf883d26d9ae289ea03de8060870c895b2c31e79bde3165c6308f3f9209c7ccfa0812c2b4b3ead0f20b6bfa20bef9a6324446daa13e68010bab6956e4da9670f196d308bd68587db8aebe53d49701d2bbcb2339005be68ffac660608cae0b24517a9a4612cc91b0a0a8f507cc5c088932b7a7831d26fd7045a83f23a41d2c716a5156c67ab782236f0a4ece7c819bb56258b8661cd14401dbae94b84f3d8366f0839f3d9c8963aecfd15245ebb4a808683a515c99a15e1f62c9a2e931de0d0bced40466de173bc49e6253b4aa416578a11778bc6ad9bd131c286c3e6aac,
  0x4440d751fd9ce5f9c1655840d00e7f32caf49a3b023dd29150f695230ac298e8147d96187d2a05a15c32b6fe4ba224fdb945bc283d791b5bce052d49ded2567f84da6342f60922287de8c67272b99f229cefb70077354b812b77be65a9b646d7718ceed9138798fbc51dfbc4024160c380103492a2ea4ceccf596d26199a8ec8758609d1aaf0b8b7812116b8cf04e3480c07813ade8b9d1c623e286ea5f45dece07ee733e203eda65baa9acb900aa079e7e1ecb965738b1af454c2219bbe3af534322d9cf88d1bb3508a5e321c5c707426c7bd28fe92fad962e3d1344c1631742a83944e2d63d6ef2be20e771f3241f74126efc01bc49d3147651badeef993d5b8dc8170dee713b1baca55bd17279a9d9b2f1df7e728f7b5937a6c3663eecb2937ad1c4723d360d04390e36b05512d956b5c7f2d75b51bf97f3e47a40ab6dd50ecd21d6608566c01398a2c84bc4c307121798f0bec94a403a6cd5ebd114442b522670c881e242ee1234edc8a7b984d42ab660ead9fc312254029afe88f8cfcd8e9a8ded36595dbf05acb2848d4e667b4d51f2cb219856d57d0170160c0c6c77b119cc58743cc749631187a828b5d12097c3992c3c774d4c5d310b6b6e2381ab515c367279b09e21aee6a045dad15c0f83b869d1414d5389ea22f24e874ab7ec81605016e0d1f6c25ab2e9bfebb016619e3c6eb6965daae141d97560eabd02997fecdf510236a639088d90d2514122c10a0433795876aad61a0ee1e3b9cee8be48e448e7d2b01daea075d8e3f90a12c93f9788527b2f0f5299c435200395bc05834fe93a1aca7b346664802d296d68e4bdbbb6c664555415e0b14fe3314e126a40580eecb8639bb4b7ef511b4fe7ec0842adbd265be91ac564bef62230c26fcce5a6473c6adcb707d24027e4d77af348bcd37a43f]
private def topCoeffWordsPage1 : Array ℕ := #[
  0xb4b11fd9d4668853d327607432fdc1e01781ecce5e2d1eed16c91da334392b396a48f944cb3519b268bbd4f1b5bed3a817543d3826712862e1bfd0c892caca08286658fb7696fbbfa2e4373ff05dddcc01c2a1a6afb010d15ae51b4ab56034ebe345fd36fe60ab2d82cad0b25a005476d5a76dbc74ea72041b8bbbb270ae7f0a402bf03027090fdf1dd68c22a932e17e75d244e7c5aee24cd938315110ab495610cd18a757bfd4e3e19c95a6d39c1860f8151e483b3dbd1b7326437088cbe3728c3697dec5874b45137f6df991539691adbd9a52f1ae9d3384336141eaec32130a95fbd24db6f831721520fad6c0bdda7af451801778809b44a9fe8266006fb31e01d6231b6326feb9ab9e8f2abb1761b7ef347d782ba1bf0856310216d492b233bbb7c061d42eaa6c677e255e7084578aadddceb076a79fe9ae486281cd3e82c82e15a50710a409c644150260301b728ea5c71fa5eaafa7d259b090de53841b0681d33a2758647d2b21a041dcbcc3a536552170aa08c4b155500174081f20a26b1a196a8435f0b172e56176b4886b22a28dea727b69abf4e70b357472f4189a5ab51a65ccf161b536fdb683d7860261c4cec895a846dc303f01a33fe2647985a20ac7f67c401703424412ca4d7f8dec8db642db8976da720c8789fd9e291c098c673fe557c4cbb0b00e42f60c0b5bee2e767e7e4f0cf7834cd7aa0bd3cddf19f663ee50d5b710737ca85458c8001de95340190bb47a0274f002c4bcb09a866946bcb0907aae9e075fcde7b26476ede58ca74aa9a9464de32d3272286d5f871866d952aeba43a233f2724ae64aa3d5341798a10c259c6791ddf5da77a1efaac1862312324c410bbcb2cf7f4a2cd907619feeba714be6adc24527b709f0472e817e304043bda68b5888a6cecc27d501a034c7a36b,
  0x4a347770c3497c38e2584087d2619fc5bbc22d541497833c7fddc393a811b38c16d3788ac9d22e14baa8e165071b65a9d52c663c993bab58dc33224bafd0804bdcf243a7807f652d1ee773d72a7f21bd45ef2086291848be65c275928e0d67606e8792dbd34615fb7167c4fa2b79e5dbc93c1fbd9b16b4149225d92c286508ada541a28023e6fc99a741d710f6caa57fd4b192cce015380d2cab09b451a8a6ae3ba792d84dafeb561a747980bc3a90fc9cadd0bf0dbdf0b3b20beca65c273547bbf4eee28c644631ea50c2f65caca724b8291c55fd95468ae6da6078f79e67f05515171a747ad679dd8d3ac3b967826413104e401c248c640c7489bc3613c8e073f53b0032b1ca2468a3e998c6efecf50290594da02dd9bfa634dc7656bed77d779a181c3bc7d5199e3d38a059287ad7999858792e8bfe7fceb076477b6513904a490942ae4e3dabbed0ce81fb7411a2510026ac840f96554684d9282c54dea932ae09b516af70de9ece570217a7ac49c80a1dbb6df78037febc69fc903c147e73741db0a26598a2edc3f6e2d4769986732b77dbffa2019598660f62aa0d22765e8b7815cf7eef9adbc59533a2834aa9e75a5c4658c26b2f0ad01a79cb380dcc3a10c62e786c3284690db97eeabeb1bc70308615861c694b1c79abbb06a3e1e25c041ac9ba76aac8ed9aa6f203e772638baaa89df2d12019a2065dc24a32216215c76e62e7d2af37c08b40af0cd3a3c87a8303d169bf6889515de3469b06cb0cc594d205f5122164e71adcae203309dea792186d8e9124a62908362710cd46d8ac6c6412abc1b2bb4946cb358c6ca8543a4b9ce20a0ec5f7a0d3796fe831a31074944132d30c89525d8c331e2a57f8e01e1d3f198c8f3e0540773bab27e91b3c5d2a05f42907c400e501aee6b2eaea7e350dd182]
private def topCoeffWordsPages : Array (Array ℕ) := #[topCoeffWordsPage0,topCoeffWordsPage1]
private def topCoeffWords (i : ℕ) : ℕ := ((topCoeffWordsPages[i/8]?).getD #[])[i%8]?.getD 0

private def topAt (i : ℕ) : Prop :=
  rowOK data.radix 3853 448 440 (data.digit (topCoeffWords i)) data.ordinaryWide (oneAt (430+i))=true

private theorem topCheck0 : topAt 0 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck1 : topAt 1 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck2 : topAt 2 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck3 : topAt 3 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck4 : topAt 4 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck5 : topAt 5 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck6 : topAt 6 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck7 : topAt 7 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck8 : topAt 8 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topCheck9 : topAt 9 := by
  unfold topAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel

private theorem topRows (i : Fin 10) : topAt i.val := by
  fin_cases i
  · exact topCheck0
  · exact topCheck1
  · exact topCheck2
  · exact topCheck3
  · exact topCheck4
  · exact topCheck5
  · exact topCheck6
  · exact topCheck7
  · exact topCheck8
  · exact topCheck9

private def coefficientRows : Matrix (Fin 10) (Fin 448) (ZMod 3853) :=
  fun i d => data.digit (topCoeffWords i.val) d.val

theorem basisLight : data.Light := ⟨by decide +kernel,basisPrep,basisKill⟩

theorem ordinaryInjective :
    Function.Injective (ordinary (2 : ZMod 3853) data.color data.normal 44).mulVec := by
  let x := fun d : Fin 448 => ((2 : ZMod 3853)^data.color d)⁻¹
  have phases (i j : ℕ) : (((2 : ZMod 3853) ^ (i*j))⁻¹) = (((2 : ZMod 3853)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (2 : ZMod 3853) data.color data.normal 44 =
      Friedland430Leading.samples x data.normal 44 := by
    ext d tl
    change ((2 : ZMod 3853)^(tl.1.val*data.color d))⁻¹ * _ = ((2 ^ data.color d : ZMod 3853)⁻¹)^tl.1.val * _
    rw [phases]
  rw [shape]
  apply Friedland430Leading.from_last x data.normal 44 coefficientRows
  intro i t j
  let u : Fin 44 × Fin 10 := (t,j)
  have eq := row_sound basisLight.room (data.digit (topCoeffWords i.val)) _ _ (data.scalarRow 0)
    (fun d => data.digit_le _ d.val) (fun d v => data.row_le _ d.val v.val)
    basisPrep (topRows i) ⟨flat u,flat_lt u⟩
  have slot : 430+i.val=flat u ↔ t.val+1=44 ∧ i=j := by
    change 430+i.val=t.val*10+j.val ↔ _
    constructor
    · intro ht
      exact ⟨by omega, Fin.ext (by omega)⟩
    · rintro ⟨ht,rfl⟩
      omega
  change (∑ d, coefficientRows i d * Friedland430Leading.samples x data.normal 44 d u) = _
  simpa only [coefficientRows,Friedland430Leading.samples,Matrix.of_apply,x,
    data.row_cast 2 primitive lookup,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq

end B430Numbers

end

section

namespace B430Numbers

open CriticalOrbitVerifier CriticalOrbitRadix
open CriticalCyclicPacked.OrbitWords (oneAt)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
local instance : Fact (Nat.Prime 3853) := ⟨by norm_num⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem rank_from_chart (chart : Chart 3853 10 430 3852 10 448)
    (colors : ∀ d,data.color d=(colour (r:=3852) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,430,3766] 3852 := by
  have big := chart.marked_light data packet5x4 colors normals (2 : ZMod 3853) primitive lookup basisLight ordinaryInjective packet5x4Good (by decide)
  have last := chart.marked_light data packet1x0 colors normals (2 : ZMod 3853) primitive lookup basisLight ordinaryInjective packet1x0Good (by decide)
  let mark (i : Fin 18) := if i.val<17 then 224 else 44
  let width (i : Fin 18) := if i.val<17 then 219 else 43
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  by_cases h : i.val<17
  · simpa only [mark,width,if_pos h] using big
  · simpa only [mark,width,if_neg h] using last

end B430Numbers

end

section

namespace B430Physical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 3853) := ⟨by norm_num⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xa82008007006005004003002001000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xf03efaef1ee8edfed6ecdec4ebceb3eaaea1e98e8fe86e7de74e6be62e59e50e47e3ee35e2ce23e1ae11e08dffdf6dedde4ddbdd2dc9dc0db8dafda6d9dd94d8bd82d79d70d67d5ed55d4cd43d3ad32d29d21d18d0fd06cfdcf5cecce3cdacd1cc8cbfcb6cadca4c9bc93c8ac81c78c6fc66c5dc54c4bc42c39c30c27c1ec15c0cc03bfabf2be9be0bd7bcebc5bbcbb3baaba1b98b8fb86b7db74b6bb62b59b50b47b3eb35b2db24b1bb12b09b00af8aefae7adead5accac3abaab1aa8a9fa96a8da84a7ba72a69a60a57a4fa46a3da34a2ba22a19a10a079fe9f59ec9e39da9d19c89bf9b69ad9a499b99298998097796e96595c95394a94193892f92691d91490b9028f98f08e78de8d58cc8c38bb8b28a989f89688d88487b87286986085784e84583c83382a82181880f8067fd7f47eb7e27da7d17c87c07b77ae7a579c79378a78177876f76675d75474b74273973072771e71570c7036fa6f16e86df6d66cd6c46bb6b26a96a069768e68567c67366a66165864f64663d63462b6226196106075fe5f55ec5e35da5d15c85bf5b65ad5a459b59258958157856f56655d55454b54253953152851f51650d5044fb4f24e94e04d74ce4c54bc4b34aa4a149848f48647d47446b46245945044743e43542c42441b4124094003f73ee3e53dc3d33ca3c13b83af3a639d39438b38237937036735e35534c34333a33132831f31630d3042fb2f22e92e02d72ce2c52bc2b32aa2a129828f28627d27426b26225925024723e23522c22321a2112081ff1f61ed1e41db1d21c91c01b71ae1a519c19318a18117816f16615d15414b14213913012711e11510c1030fa0f10e80df0d60cd0c40bb0b20a90a009708e08507c07306a06105805004703e03502d02401b012009000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x78eb5bd782a134329adca1235b0d6bc71adcbc05092190d6c5081ad06b1e36d6d5dfa8450c66b52838d64356f1a6b62ef942086235a14186b01aa78cb5ad77aa0f4309acca0a3570d4bc61ad4bbc5072180d645041ab06a1e2ed695dda8350be6b12818d5434ef166b42ee941885e35814086a81a66b3aee541685d35794046a61a578a3599770a0a42e1ab8a003520d23c4dacabb7504a16cd5a4ff1a8868de24d645db28210b46ac27f0d40344f116b1aed540e85935593f469e1a17883589768a0642c1aa89f834e0d03c3dac2bb3502a15cd524fb1a6867de1cd605d928110ac6a827d0d3033cf0d6afaec540685535393e469619d7863579760a0242a1a989f034a0ce3c2dababaf500a14cd4a4f71a4866de14d5c5d728010a46a427b0d20334f096adaeb53fe85135193d468e19978435697589fe4281a889e83460cc3c1dab2bab4fea13cd424f31a2865de0cd585d527f109c6a02790d1032cf056abaea53f684d34f93c468619578235597509fa4261a789e03420ca3c0daaaba74fca12cd3a4ef1a0864de04d545d327e109469c2770d00324f016a9ae953ee84934d93b467e19178035497489f64241a689d833e0c83bfdaa2ba34faa11cd324eb19e863ddfcd505d127d108c6982750cf031cefd6a7ae853e684534b93a467618d77e35397409f24221a589d033a0c63beda9ab9f4f8a10cd2a4e719c862ddf4d4c5cf27c10846942730ce0314ef96a5ae753de841349939466e1896a52e713dc840349139066c18877bb5257369ed41f9a449c63350c3bbd9a90b9a4f620f8d204e219a0619dead475cca7ad07a68f2708ccc30aef46a32e613d483c3471380664184779b51572e9e941d9a349be3310c1bbc9a88b964f420e8d184de1980609de2d435caa79d07268b26e8cbc302ef06a12e513cc838345137065c180777b5057269e541b9a249b632d0bfbbb9a80b924f220d8d104da19605f9ddad3f5c8a78d06a68726c8cac2faeec69f2e413c4834343136065417c775b4f571e9e14199a149ae3290bdbba9a78b8e4f020c8d084d619405e9a76b8d4efa0c4d064d519385e5dd0d3a5c6277906068226a0c982f0d395c5a77505e6812698c942eeee669c2e293b882e3401348648176772b4dd7129db41699fc9a23230babb91a6cb884ed20b0cfc4d019105d1dc6d355c3a76505667d2678c842e6d345c3276105467c2670c802e4ee1699ae153ae82933d933463e17177034c97089d641419e899831e0b83b7da62b834eaa09ccf24cb18e85bddbcd305c1275104c6782650c702dcedd697ae053a682533b932463616d76e34b97009d241219d899031a0b63b6da5ab7f4e8a08ccea4c718c85addb4d2c5bf27410446742630c602d4ed9695adf539e821339931462e16976c34a96f89ce41019c89883160b434a56f69cd40f99c49863150b3bb59a50b7a4e62078ce04c218a0599daad275bca72d03a66f2608c4c2caed46932de139481c3371300624164769b4956ee9c940d99b497e3110b1bb49a48b764e42068cd84be1880589da2d235baa71d03266b25e8c3c2c2ed06912dd138c81833512f061c160767b4856e69c540b99a497630d0afbb39a40b724e22058cd04ba1860579d9ad1f5b8a70d02a66725c8c2c2baecc68f2dc138481433312e061415c765b4756de9c1409999496e3090adbb29a38b6e4e02048cc84b61840569d92d1b5b6a6fd02266325a8c1c2b2ec868d2db137c81033112d060c158763b4656d69bd40799849663050abbb19a30b6a4de2038cc04b21820559a2eb694dda034cbe4b11818555d88d165b426e901865e2580c082a8ec368aad9d37280b32e92bc60215376134516cc9b8405197095c3000a93b05a26b654dba024cb64ad17f8545d80d125b226d901065a2560bf82a0ebf688ad8d36a80732c92ac5fa14f75f34416c49b440319609542fc0a73af5a1eb614d9a014cae4a917d8535d78d0e5b026c90086562540be8298ebb686ad7d36280332a929c5f214b75d34316bc9b0401195094c2f80a53ae5a16b5d4d7a004ca64a517b8525d70d0a5ae26b90006522520bd8290eb7684ad6d35a7ff328928c5ea14775b34216b49ac3ff19409442f40a33ad5a0eb594d59ff4c9e4a11798515d68d065ac26a8ff864e2500bc8288eb3682ad5d3527fb326927c5e214375934116ac9a83fd193093c2f00a13ac5a06b554d39fe4c9649d1778505d60d025aa2698ff064a24e0bb8280d015a9a694fee64924d8bb427eeae6802d493487f632412685d813e756b3fd6a29a33fa991c9322eb09ebab19fcb504d11fd0c8c49817504f1d56cfd5a7a684fe664524b8ba4276eaa67e2d393407f232212585d013a67dad3533e7f132192545ce13975433e969899e3f819089282e609c33e569699d3f799049262e509bba999f0b4a4ce1fb8c8049217204d9d4acf75a4a66cfda63f2488b8c26aea467b2d213347ec31f12405c4134751b3d568e9993f598f491e2e1099ba899e8b464cc1fa8c7848e17004c9d42cf35a2a65cfd263b2468b7c262ea06792d1132c7e831d12305bc13074fb3c56869953f398e49162dd097ba799e0b424ca1f98c7048a16e04b9d3acef5a0a64cfca6372448b6c25ae9c6772d013247e431b12205b412c74db3b567e9913f198d490e2d9095ba699d8b3e4c81f88c6848616c04a9d32ceb59ea63cfc26332428b5c252e986752cf131c7e031912105ac12874bb3a567698d3ef98c49062d5093b3a167498c3ef18c09042d40933a559ceb394c59f74c5e4811698495d28ce659c2628fb862e2400b48248e93672acdd3127db31691fc5a2123749339166c9883ed18b08fc2d00913a459c6b354c39f64c5647d1678485d20ce259a2618fb062a23e0b38240e8f670accd30a7d731491ec59a11f74733816649843eb18a08f42cc08f3a359beb314c19f54c4e4791658475d18cde5982608fa862623c0b28238e8b66eacbd3027d331291dc59211b745337165c9803e918908ec2c808d3a259b6b2d4bf9f44c464751638465d10cda59625f8fa062223a0b18230e8766cacad2fa7cf31091cc58a117743336165497c3e718808e42c408b3a159aeb294bd9f34c3e4711618455d08cd659425e8f9861e2380b08228e8366aac9d2f27cb30e91bc582113741335164c9783e518708dc2c00893a059a6b254bb9f24c3646d15f8445d00cd259225d8f9061a2360af8220e7f668ac8d2ea7c730c91ac57a10f73f33416449743e318608d42bc08739f599eb214b99f14c2e46915d8435cf8cce59025c8f886162340ae8218e7b666ac7d2e27c330a919c57210b73d333163c9703e118508cc2b808539e5996b1d4b79f04c2646515b8425cf0cca58e25b8f806122320ad8210e77664ac6d2da7bf308918c56a10773b332163496c3df18408c42b408339d598eb194b59ef4c1e4611598415ce8cc658c25a8f7860e2300ac8208e73662ac5d2d27bb306917c562103739331162c9683dd18308bc2b008139c5986b154b39ee4c1645d1578405ce0cc258a2598f7060a22e0ab8200e6f660ac4d2ca7b7304916c55a0ff73733016249643db18208b42ac07f39b597eb114b19ed4c0e45915583f5cd8cbe5882588f6860622c0aa81f8e6b65eac3d2c27b3302915c5520fb73532f161c9603d918108ac2a807d32ed61a95f3d8980c8aa2a707cb9a1974b0c4af1ec0c0445415303e1ccecb9585a574f5e6012298a941ef09773332e161495c3d718008a42a407b399596eb094ad9eb4bfe45115183d5cc8cb65842568f585fe2280a881e8e6365aac1d2b27ab2fe913c5420f373132d160c9583d517f089c2a00793985966b054ab9ea4bf644d14f83c5cc0cb25822558f505fa2260a781e0e5f658ac0d2aa7a72fc912c53a0ef72f32c16049543d317e089429c077397595eb014a99e94bee44914d83b5cb8cae5802548f485f62240a681d8e5b656abfd2a27a32fa911c5320eb72d32b15fc9503d117d088c2980753965956afd4a79e84be644514b83a5cb0caa57e2538f405f22220a581d0e57654abed29a79f2f8910c52a0e772b32a15f494c3cf17c0884294073395594eaf94a59e74bde4411498395ca8ca657c2528f385ee2200a481c8e53652abdd29279b2f690fc5220e372932915ec9483cd17b087c2900713945946af54a39e64bd643d1478385944af44a31e60bd443c1470381c9eca1579a514f2e5e921d8a341bee4e6502bc92887962f410e85180de64fabc52867952f390e45160dd72632795e09423ca179887028a06e392d93aaef4a09e4cbca437144836dc94c9c5772500f245e421b0a201b4e4964dabb527e7912f190d450e0d972432695d893e3c8178886828606c391d932aeb49e9e3cbc2433142835dc8cc9857524f0f1c5e02190a101ace4564baba527678d2ef90c45060d572232595d093a3c6177886028206a390d92aae749c9e2cbba42f140834dc84c9457324e0f145dc2170a001a4e41649ab9526e7892ed90b44fe0d172032495c89363c4176885827e06838fd922ae349a9e1cbb242b13e833dc7cc9057124d0f0c5d821509f019ce3d647ab852667852eb90a44f60cd71e32395c09323c2175885027a06638ed91aadf4989e0cbaa42713c832dc74c8c56f24c0f045d421309e0194e39645ab7525e7812e990944ee0c971c32295b892e3c0174884827606438dd912adb4969dfcba242313a831dc6cc8856d24b0efc5d021109d018ce35643ab6525677d2e790844e60c571a32195b092a3be173884027206238cd90aad74949decb9a41f138830dc64c8456b24a0ef45cc20f09c0184e31641ab5524e7792e590744de0c171832095a89263bc172883826e06038bd902ad34929ddcb9241b13682fdc5cc805692490eec5c820d09b017ce2d63fab452467752e390644d60bd71631f95a09223ba171883026a05e38ad8faacf4909dccb8a41713482edc54c7c5672480ee45c420b09a0174e2963dab3523e7712e190544ce0b971431e959891e3b8170882826605c389d8f2acb48e9dbcb8241313282ddc4cc785652470edc5c0209099016ce2563bab2523676d2df90444c60b571231d959091a3b616f882026205a388d8eaac748c9dacb7a40f13082cdc44c745632460ed45bc2070980164e21639ab1522e7692dd90344be0b171031c95889163b416e881825e058387d8e2ac348a9d9cb7240b12e82bdc3cc705612450ecc5b8205097015ce1d637ab052267652db90244b60ad70e31b95809123b216d881025a056386d8daabf4889d8cb6a40712c82adc34c6c55f2440ec45b42030960154e19635aaf521e7612d990144ae0a970c31a957890e3b016c8808256054385d8d2abb4869d7cb6240312a829dc2cc6855d2430ebc5b0201095014ce15633aae521675d2d790044a60a570a319957090a3ae16b8800252052384d8caab74849d6cb5a3ff128828dc24c6455b2420eb45ac1ff0940144e11631aad520e7592d58ff449e0a170831895689063ac16a87f824e050383d8c2ab34829d5cb523fb126827dc1cc605592410eac5a81fd093013cc5f558a40ceaa5a71fc892c13ae0c62f2ac12047542d30fe049409c705b17555e9013a996947ee24904db8298b8aae4801d48b483f61240269c12c5b556a3fcea25a31fa891c132e0862d2ab11fc7502d10fd048c098703b1655568fd3a796847e624504bb8198b0aaa47e1d38b403f21220259c0ac57554a3ece9a59f1f8890c12ac5655423e8e9859e1f80908128e0362aaa9d1f274b2ce8fbc482093701315154c8f83a516707dc24004938058a6aa547b9d24b363ed11f8245c00c5255223d8e9059a1f608f8120dff628aa8d1ea7472cc8fac47a08f6ff31415448f43a316607d423c04737f589eaa14799d14b2e3e911d8235bf8c4e55023c8e885961f408e8118dfb626aa7d1e27432ca8f9c47208b6fd313153c8f03a116507cc23804537e5896a9d4779d04b263e511b8225bf0c4a54e23b8e805921f208d8110df7624aa6d1da73f2c88f8c46a0876fb31215348ec39f16407c423404337d588ea994759cf4b1e3e11198215be8c4654c23a8e7858e1f008c8108df3622aa5d1d273b2c68f7c4620836f9311152c8e839d16307bc23004137c5886a954739ce4b163dd1178205be0c4254a2398e7058a1ee08b8100def620aa4d1ca7372c48f6c45a07f6f731015248e439b16207b422c03f37b587ea914719cd4b0e3d911581f5bd8c3e5482388e685861ec08a80f8deb61eaa3d1c27332c28f5c45207b6f530f151c8e039916107ac22803d37a5876a8d46f9cc4b063d511381e5bd0c3a5462378e605821ea08980f0de761caa2d1ba72f2c08f4c44a07761c2a291b872e2c00f484480766f2b0dd5128db39695fc7a222303ab79186ca8846d1cb0afc3d011101d1bc6c35543a364e5657d1e788840e6de261a2a191b072a2be0f384400726f0b0cd50a8d739495ec79a21f038b781864a8446b1ca0af43cc10f01c1bbec31541a354e4e5791e588740dedde6182a091a87262bc0f2843806e6eeb0bd5028d339295dc79221b036b77185ca804691c90aec3c810d01b1bb6c2d53fa344e465751e388640d6dda61629f91a07222ba0f1843006a6ecb0ad4fa8cf39095cc78a217034b761854a7c4671c80ae43c410b01a1baec2953da334e3e5711e188540cedd661429e919871e2b80f084280666eab09d4f28cb38e95bc782213032b75184ca784651c70adc3c01090191ba6c2553ba324e3656d1df88440c6dd261229d919071a2b60ef84200626e8b08d4ea8c738c95ac77a20f030b741844a744631c60ad43bc1070181b9ec21539a314e2e5691dd88340bedce61029c91887162b40ee841805e6e6b07d4e28c338a959c77220b02eb73183ca704611c50acc3b81050171b96c1d537a304e265651db88240b6dca60e29b91807122b20ed841005a6e4b06d4da8bf388958c76a20702cb721834a6c45f1c40ac43b41030161b8ec19535a2f4e1e5611d988140aedc660c29a917870e2b00ec84080566e2b05d4d28bb386957c76220302ab71182ca6845d1c30abc3b01010151b86c15533a2e4e1655d1d788040a6dc260a299917070a2ae0eb84000526e0b04d4ca8b7384956c75a1ff028b701824a6445b1c20ab43ac0ff0141b7ec11531a2d4e0e5591d587f409edbe60829891687062ac0ea83f804e6deb03d4c28b3382955c7521fb026b6f181ca604591c10aac3a80fd0131b76c0d52fa2c4e065551d387e4096dba60629791607022aa0e983f004a6dcb02d4ba8af380954c74a1f7024b6e1814a5c4571c00aa43a40fb0121b6ec0952da2b4dfe5511d187d408edb660429691586fe2a80e883e80466dab01d4b28ab37e953c7421f3022b6d180ca584551bf0a9c3a00f90111b66c0552ba2a4df654d1cf87c4086db260229591506fa2a60e783e00426d8b00d4aa8a737c952c73a1ef020b6c1804a544531be0a9439c0f70101b5ec01529a294dee5491cd87b407edae60029491486f62a40e683d803e6d6affd4a28a337a951c7321eb01eb6b17fca504511bd0a8c3980f500f1b56bfd527a284de65451cb87a4076daa5fe29391406f22a20e583d003a6d4afed49a89f378950c72a1e701cb6a17f4a4c44f1bc0a843940f300e1b4ebf9525a274dde5411c9879406eda65fc29291386ee2a00e483c80366d2afdd49289b37694fc7221e301ab6917eca4844d1bb0a7c3900f100d1b46bf5523a264dd653d1c78784066da25fa29191306ea29e0e383c00326d0afcd48a89737494ec71a1df018b6817e4a4444b1ba0a7438c0ef00c1b3ebf1521a254dce5391c5877405ed9e5f829091286e629c0e283b802e6ceafbd48289337294dc7121db016b6717dca404491b90a6c3880ed00b1b36bed51fa244dc65351c38764056d9a5f628f91206e229a0e183b002a6ccafad47a88f37094cc70a1d7014b6617d4a3c4471b80a643840eb00a1b2ebe951da234dbe5311c1875404ed965f428e91186de2980e083a80266caaf9d47288b36e94bc7021d3012b6517cca384451b70a5c3800e90091b26be551ba224db652d1bf8744046d925f228d91106da2960df83a00226c8af8d46a88736c94ac6fa1cf010b6417c4a344431b60a5437c0e70081b1ebe1519a214dae5291bd873403ed8e5f028c91086d62940de839801e6c6af7d46288336a949c6f21cb00eb6317bca304411b50a4c3780e50071b16bdd517a204da65251bb8724036d8a5ee28b91006d22920dd839001a6c4af6d45a87f368948c6ea1c700cb6217b4a2c43f1b40a443740e30061b0ebd9515a1f4d9e5211b9871402ed865ec28a90f86ce2900dc83880166c2af5d45287b366947c6e21c300ab6117aca2843d1b30a3c3700e10051b06bd5513a1e4d9651d1b78704026d825ea28990f06ca28e0db83800126c0af4d44a877364946c6da1bf008b6017a4a2443b1b20a3436c0df0041afebd1511a1d4d8e5191b586f401ed7e5e828890e86c628c0da837800e6beaf3d442873362945c6d21bb006b5f179ca204391b10a2c3680dd0031af6bcd50fa1c4d865151b386e4016d7a5e628790e06c228a0d9837000a5e5a8750de6c12898d9436e0096bc2f2943886e36014486c81b600435dd792a1b4369afca223630da801daecbc850d21b0d7c5101b106d000cbc750ca1acd7a50f1b086cc00ad745e328610d46bc2870d803640046b9af1542e86935d94346be1b1001b5c9788a164341ae8a1835e0d80009ae2bc350aa19cd7250b1ae86bc002d705e128510cc6b82850d7035c000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c2ca1630b0857c2ba15b0ac855c2aa1530a8853c29a14b0a4851c28a1430a084fc27a13b09c84dc26a13309884b4256129093849424612108f847423611908b84542261110878434216109083841420610107f83f41f60f907b83d41e60f107783b41d60e907383941c60e106f83741b60d906b83541a60d106783341960c906383141860c105f82f41760b905b82d41660b105782b41560a905382941460a104f827413609904b82541260910478234116089043821410608103f81f40f607903b81d40e607103781b40d606903381940c606102f81740b605902b81540a60510278134096049023811408604101f80f407603901b80d406603101780b4056029013809404602100f807403601900b805402601100780340160090038014006000fff7ff3ff5ff8ffb7fd3fe5ff0ff77fb3fd5fe8ff37f93fc5fe0fef7f73fb5fd8feb7f53fa5fd0fe77f33f95fc8fe37f13f85fc0fdf7ef3f75fb8fdb7ed3f65fb0fd77eb3f55fa8fd37e93f45fa0fcf7e73f35f98fcb7e53f25f90fc77e33f15f88fc37e13f05f80fbf7df3ef5f78fbb7dd3ee5f70fb77db3ed5f68fb37d93ec5f60faf7d73eb5f58fab7d53ea5f50fa77d33e95f48fa37d13e85f40f9f7cf3e75f38f9b7cd3e65f30f977cb3e55f28f937c93e45f20f8f7c73e35f18f8b7c53e25f10f877c33e15f08f837c13e05f00f7f7bf3df5ef8f7b7bd3de5ef0f777bb3dd5ee8f737b93dc5ee0f6f7b73db5ed8f6b7b53da5ed0f677b33d95ec8f637b13d85ec0f5f7af3d75eb8f5b7ad3d65eb0f577ab3d55ea8f537a93d45ea0f4f7a73d35e98f4b7a53d25e90f477a33d15e88f437a13d05e80f3f79f3cf5e78f3b79d3ce5e70f3779b3cd5e68f337993cc5e60f2f7973cb5e58f2b7953ca5e50f277933c95e48f237913c85e40f1f78f3c55df0ee9773bb89daeec5757baa5d4ee96734b941c9ae0d7023799af2d75

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c2ca1630b0857c2ba15b0ac855c2aa1530a8853c29a14b0a4851c28a1430a084fc27a13b09c84dc26a133098454425e12d09584a424e125091848423e11d08d846422e115089844421e10d085842420e10508184041fe0fd07d83e41ee0f507983c41de0ed07583a41ce0e507183841be0dd06d83641ae0d5069834419e0cd065832418e0c5061830417e0bd05d82e416e0b505982c415e0ad05582a414e0a5051828413e09d04d826412e095049824411e08d045822410e08504182040fe07d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d81640ae055029814409e04d025812408e045021810407e03d01d80e406e03501980c405e02d01580a404e025011808403e01d00d806402e015009804401e00d005802400e0050018003ffdffcffd7fe3fedff4ff97fc3fddfecff57fa3fcdfe4ff17f83fbdfdcfed7f63fadfd4fe97f43f9dfccfe57f23f8dfc4fe17f03f7dfbcfdd7ee3f6dfb4fd97ec3f5dfacfd57ea3f4dfa4fd17e83f3df9cfcd7e63f2df94fc97e43f1df8cfc57e23f0df84fc17e03efdf7cfbd7de3eedf74fb97dc3eddf6cfb57da3ecdf64fb17d83ebdf5cfad7d63eadf54fa97d43e9df4cfa57d23e8df44fa17d03e7df3cf9d7ce3e6df34f997cc3e5df2cf957ca3e4df24f917c83e3df1cf8d7c63e2df14f897c43e1df0cf857c23e0df04f817c03dfdefcf7d7be3dedef4f797bc3dddeecf757ba3dcdee4f717b83dbdedcf6d7b63daded4f697b43d9deccf657b23d8dec4f617b03d7debcf5d7ae3d6deb4f597ac3d5deacf557aa3d4dea4f517a83d3de9cf4d7a63d2de94f497a43d1de8cf457a23d0de84f417a03cfde7cf3d79e3cede74f3979c3cdde6cf3579a3ccde64f317983cbde5cf2d7963cade54f297943c9de4cf257923c8de44f217903c7de16f0277cbbc1dceede76abb31e3cebb7593aa5d40e977473a15cf8e737353985cb0e4f72338f5c68e2b7113865c20e076ff37d5bd8de36ed3745b90f1d6dbb6b9b4ad9c6c9b629b02d786b7b599abad546a5b509e38d3178db481a2ed0e682bc699e8ceb67133659a0cc765f32d5958ca378cb249912c8063bb1b98cac5c629b129882c38617b09983ac14605b009e30bf15f42f7d7acbcd5e22eed764ba95d02e5d71cb855be2dcd6d4b615ac2d3d68cb3d78bacb1646b1a588ac21e2caf778aab995baad4565ab09572ab0553aa7952aa8c541a9e94e2a6852fbc5149ca4551e28cd454a2150c283d40c9fd4fa27ad3c49d94e8271d37c9b54d6268d3349914c425fd2ec96d4b2256d2a49494a024dd25c92548e244d21490147c23bd1cc8dd46a232de268ba458a29d13c895446220d0f4871434217d0ac84d42220ed064829410205d01c8053fe1fccfd4f123ec9f41e227bf3db1eb4f4879b3c91e24f007773b71d94eb87533a51d04e7072f3931c74e2870b3811be4de06e736f1b54d986c335d1ac4d5069f34b1a34d0867b33919a4cc06573271914c786333151884c3060f30317f4be85eb2f11764ba05c72df16d4b585a32cd1645e205802bb95b8aca55c2a99528a82f0f298149ca3c515286140c9f44f1274137c9ac4cd26212ec9644a9250125c91c48523e11cc8d446122c113c88c43d21a3c3884641a20890207fe3f61f68f907b63d21e48f0076e3ae1d28e7072638a1c08de06de3661ae8d5069634219c8cc064e31e18a8c306062fa1788ba05be2d61668b105762b21548a8052e28e14289f04e626a130896049e24611e88d045622210c884040e1fe0fa87b03c61da0e8872037e1b60d686903361920c486002ee16e0b285702a614a0a084e025e12608e845021610207c83c01ce0de06a83301860ba05882a013e09604682100f60720348181e1a04f02300f5e1802c01180680220087853c05df0eef7733b75da8ecb761bae9d62ea874fba59d1ae8473db9c9cd2e6072bb939c8ae3c719b8a9c42e18707b819bfadf46f5b789bb2dd06e3b6fdb6cdad6d2366db24d896c035ddadcd656ae354da94d4169cb4c1a50d1f68b3435a08cfc679b3a99c2cd8667b31997acb4655b289934c9164431fd8ecc6d632316d8a4c4962030dd85cc2560e304d814c015fcafc17cebde5eaaf31786bba5d8aea173eb965c6ae116f6b725b4ad816aeb4e5a2acf1668b2b5912c65620b0757fabd95dcae556e2b4d594ac155c2abd54ca9d54a2a2d504a79538299d4bca56526a911476a32514a88142ea0e502a7f13e69ea4f0a76139e9c64dea6d13569a24cca64130e97e4baa5b12c695a4a8a52127e936496a491236912484a4011ee8ee472a3711a68ca46122e51608a644ea25111688243ca1c10ce85e42aa13108683a418a0a103e816406a010ff67f23f49f84fb07cf3e39ef8f6a7ac3d19e68f227883bf9dd8eda7643ad9d48e9274039b9cb8e4a71c3899c28e026f83779b98dba6d43659b08d726b03539a78d2a68c34199e8ce266832f9958c9a64431d98c8c5262030b9838c0a5fc2f997a8bc25d82e79718b7a5b42d59688b325902c415fcaec56d2b2156caa45492a014e0a5e52628e9450a1650227c93c09ce4de26a93309864ba25892a093e49624692108f647223491808ae44e22290f086642b21110648204071ff0fd47d83e31ed0f447903bf1db0eb474839b1c90e247003771b70d946b83531a50d0467032f1930c7462830b1810be45e02e716f0b545982c315d0ac455029f14b0a3450827b13909a44c02571270914478233115088443020f10307f43e81eb0f107643a01c70df06d43581a30cd064431017f0bb05b42c815b0a90524280137097049423811308504041f00ef07303741a80cb06102e41600a704f025411808303d01c40d005f02b813808a03c01a00ac044019008001de12f0077bbbb9dcaedc769bb29d84eb97583a9dd3ce957463a0dcf4e71734397dcace4d72238edc64e29710385dc1ce056fe37cdbd4de16ec373db8cdbe6dab6b1b46d9a6c8b621afed766b6b591ab6d526a4b501a70d2f693b479a2ad0c681b3ed9e4ce9670335d99ccc565e32cd954ca164cb24190ec7e63ab1b18c6c5a628b12187ec36616b091836c12604b0017f0bef5f32f757a8bcb5e12ee5760ba75cf2e55718b835bd2dc56d0b5f5ab2d35688b3b599aca9642b18587ac195fcaf5576ab915b6ad2564ab0156eaae552aa71526a8a540a9e14dea6652ea955498a4351d28c5450a1f50b28354089fb4f927a53c09d74e727153789b34d5268533098f4c325f52e896b4b125652a094749f24d525892348d24452108ff47b23b51c88db46923251828b8457a29513889344522050f086f43321750a884b42120e506082740f20550188033fd1fc4fd07e03eb9f38f8c7bd3da1eacf447993c81e1cefc7753b61d8ceb47513a41cfce6c72d3921c6ce247093801bdcddc6e536e1b4cd946c135c1abcd4c69d34a1a2cd04679338199ccbc655326190cc74631314187cc2c60d30217ecbe45e92f0175cb9c5c52de16ccb545a12cc163cb0e57e2ba95b0ac655a2a89520a7e5372971494a3851328514049f04ef27313749a84cb26112e49604a724f125491848323d11c48d045f22b113488843b21910a884241820790187fa3f41f58f887b23d01e38ef876a3ac1d18e687223881bf8dd86da3641ad8d4869234019b8cb864a31c1898c286022f81778b985ba2d41658b085722b01538a7852a28c14189e84e226812f895849a24411d88c845222010b883840a1fc0f987a83c21d80e7871837a1b40d586883321900c385f82ea16c0b185682a214809f84d825a12408d844821210007b83b81ca0dc06983281820b8057829813a09404582080f207003381780ac04d02200ec06602a010806001e0067843bfddeceed7723b6dda4ec9760bae1d5eea674eba51d16e8273cb9c1ccee5e72ab931c86e3a718b8a1c3ee16706b811bf6df26f4b781baedce6e2b6f5b68dab6d13665b20d876bf35d5ad8d636ad3545a90d3f69bb4b9a4cd1d68a342da04cfa678b3a19becd6666b311976cb2654b281930c8f64331f58e8c6b63131658a0c4761f30d5858c2360d3045810bff5fbafb97cabdc5e9af29782bb85d7ae9973ab945c5ae096f2b705b3ad796aab4c5a1ace9664b295902c5d61cb0557eabd15d8ae356d2b45590abf55b2ab5548a9b5492a25500a7753729954b8a54525a909472a30513a87942aa0c501a7e93e29e84efa75939a9c44dda6c93529a04cba63930a97c4b9a5a92c29584a7a51927a934495a489232910483a3f91ea8ec471a3691a28c846022dd15c8a444da24911288043ba1b90ca85c429a129082838417a09903a814405a008ff27f03f39f7cfac7cd3e29ef0f667aa3d09e60f1e7863be9dd0ed67623ac9d40e8e73e39a9cb0e4671a3889c20dfe6f63769b90db66d23649b00d6e6ae3529a70d2668a34099e0cde66632e9950c9664231c98c0c4e61e30a9830c065fa2f897a0bbe5d62e69710b765b22d49680b2e58e2c315f4ae856b2b11564aa054729f14d8a5a52428d9448a1250027b93b89ca4dc26993289824b8257929893a49424592088f247023391788aa44c22190e8862429210105c81c4051fe0fcc7d43e11ec0f3c78c3bd1da0eac7443991c80e1c6fc3751b60d8c6b43511a40cfc66c32d1920c6c6243091800bdc5dc2e516e0b4c5942c115c0abc54c29d14a0a2c504279138099c4bc255126090c474231114087c42c20d10207ec3e41e90f0075c39c1c50de06cc3541a10cc063c30c17d0ba05ac2c41590a8051c27c135096048c23411108403fc1ec0ed072036c1a40c906002dc15c0a504e024c11408103c01bc0cc05d02a813008603a01900a40400170070015e0eefe77abbb1dc6eda768bb21d80eb77573a95d38e937453a05cf0e6f7333975ca8e4b72138e5c60e2770f3855c18e036fd37c5bd0ddf6eb3735b88dbc6d9b6a9b42d986c7b619afad746b5b589ab2d506a3b4f9a6cd2d692b471a26d0a680b3e59e0ce766f3355998cc365d32c5950c9f64bb23990ac7c639b1a98c2c58627b11987ac34615b089832c10603aff97ecbed5f22f6d7a4bc95e02edd75cba55ce2e4d714b815bc2dbd6ccb5d5aa2d2d684b39598aca163eb16586ac115f8af3575ab895b2ad0563aaf956aaac551aa69522a8853fa9d94daa6452da94d494a4151c28bd44ca1d50a282d4049f94f8279d3bc9d54e6270d3749b14d4267d32c98d4c225ed2e49694b0255d29c94549e24cd25492148c243d20c8fd47a23ad1c48d9468231d17e8b6456a28d13489144421fd0ec86d432216d0a484942020dd05c82540e204d0148013fc1fbcfcc7de3ea9f30f887bb3d91ea4f407973c71e14ef87733b51d84eb074f3a31cf4e6872b3911c64e2070737f1bd4dd86e336d1b44d906bf35b1ab4d4869b3491a24d006773371994cb86533251904c7062f3131874c2860b30117e4be05e72ef1754b985c32dd16c4b5059f2cb1634b0a57c2b995a8ac25582a79518a7a535296148ca3451128413fc9ec4ed272136c9a44c926012dc95c4a524e124c91448123c11bc8cc45d22a112c88443921810a083e41620690107f63f21f48f807ae3ce1e28ef07663aa1d08e6071e3861be8dd06d63621ac8d4068e33e19a8cb064631a1888c205fe2f61768b905b62d21648b0056e2ae1528a7052628a14089e04de26612e895049624211c88c044e21e10a88304061fa0f887a03be1d60e687103761b20d4868032e18e0c285f02e616a0b0856029e14609e84d025612208c844020e0fe07a83b01c60da068832017e0b6056829013609204482000ee06e03281700a804b02100e406202800f805801a0047833bf5de8eeb7713b65da0ec775fbad9d5aea474dba49d12e8073bb9b9ccae5c729b929c82e38717b899c3ae14705b809bf2df06f3b779baadcc6e1b6edb64da96d0365db1cd856be35cdad4d616ac353da8cd3d69ab4b1a48d1b6893425a00cf8677b3999bacd4665b309972cb0653b27992cc8d64231ed8e4c69630315d89cc4561e30cd854c2160c303d80cbfd5faafb17c6bda5e8af2177ebb65d6ae91736b925c4ae016eeb6e5b2ad716a6b4a5a0ace1660b2758f2c55618b0357dabc95d4ae156c2b3d58cabd55a2aad544a995482a1d4fca75536298d4b4a52524a90146ea2e512a871426a0a500a7e13de9e64eea7513969c24dca6c134e99e4caa63130697a4b8a5a12be9564a6a511276932494a48122e90e482a3f11e68ea470a36119e8c645f22d51588a244ca24110e87e43aa1b10c685a428a12107e836416a091036812404a000fee7ee3f29f74fa87cb3e19ee8f627a83cf9e58f1a7843bd9dc8ed27603ab9d38e8a73c3999ca8e427183879c18dfa6f43759b88db26d03639af8d6a6ac3519a68d2268833f99d8cda66432d9948c9264031b98b8c4a61c3099828c025f82f79798bba5d42e59708b725b02d39678b2a58c2c215ecae45692b0155ca9c54529e14d0a5652228c9440a0e4fe27a93b09c64da268932097e4b6256929093649224492008ee46e23291708a644a22090e085e42720f10548184031fd0fc47d03df1eb0f347883bb1d90ea47403971c70e146f83731b50d846b034f1a30cf466832b1910c6462030717f0bd45d82e316d0b445902bf15b0ab454829b1490a2450027713709944b8253125090447022f113087442820b10107e43e01e70ef07543981c30dd06c435019f0cb063430817b0b905a42c01570a70514278133095048423010f08303f41e80eb07103641a00c705f02d41580a304d024411007f03b01b40c805b0298128082038018009c03c015006000de0aefc779bba9dc2ed8767bb19d7ceb57563a8dd34e9174439fdcece6d732396dca4e4972038ddc5ce2570e384dc14e016fc37bdbccddd6ea372db84dba6d8b6a1b3ed966c6b611af6d726b4b581aaed4e6a2b4f1a68d2b691b469a22d0867fb3dd9dcce566e334d994cc165c32bd94cc9d64ab231906c7a638b1a18bec56626b111876c32614b08182ec0e602aff17e8beb5f12f657a0bc75df2ed5758ba35cd2e45710b7f5bb2db56c8b5b5a92d25680b37597ac9963ab14585ac095f4af1574ab815aeace562aaf1566aaa550aa6151ea8653ea9d14d6a6252ca945490a3f51b28b5448a1b50928254009f74f727953b89d34e527053709af4d3267532898b4c125e52e09674af255529894349d24c525091f48b24352088fb47923a51c08d7467231517a8b4455a28513088f44321f50e886b43121650a084741f20d505882340d20450107ff3fb1fb4fc87dc3e99f28f847b93d81e9cf3c7953c61e0cef47713b41d7ceac74d3a21cece647293901c5ce1c70537e1bccdd46e136c1b3cd8c6bd35a1aacd446993481a1ccfc675336198ccb465132418fcc6c62d312186cc2460930017dcbdc5e52ee174cb945c12dc16bcb4c59d2ca162cb0657a2b895a0abe5562a69510a765332951484a3050f28313f49e84eb27113649a04c725f12d49584a324d124491047f23b11b48c845b2291124880437217109883a41420590087f23f01f38f787aa3cc1e18ee87623a81cf8e5871a3841bd8dc86d23601ab8d3868a33c1998ca86423181878c185fa2f41758b885b22d01638af856a2ac1518a6852228813f89d84da26412d894849224011b88b844a21c10988284021f80f787983ba1d40e587083721b00d3867832a18c0c185e82e21680af855829a14409d84c825212008b843820a0fc07983a81c20d8067831817a0b4055828813209004381f80ea06c03181680a404902000dc05e02600e80500160027823bedde4ee97703b5dd9cec575ebad1d56ea274cba41d0ee7e73ab9b1cc6e5a728b921c7ee36716b891c36e12704b801beedee6f2b771ba6dca6e0b6e5b60da76cf3655b18d836bd35c5ad0d5f6ab3535a88d3b699b4a9a44d19688341d9fccf6676b3919b6cd2664b30196ecae652b271928c8b64131e58e0c6762f3155898c4361d30c5850c1f60b3035808bfb5f9afa97c2bd85e7af1977abb45d5ae89732b905c3adf96eab6c5b1ad696a2b4859facd965cb2558e2c4d614b0157cabc15d0adf56b2b35588abb5592aa5540a975472a154f8a7353529854b0a50523a8f946aa2c511a869422a084ffa7d93da9e44eda7493929c04dba6b934a99c4c9a6293029784b7a5992ba9544a5a509272930493a47922a90c481a3e91e28e846fa35919a8c445e22cd1548a044ba23910a87c439a1a90c2858427a11907a834415a0890328104039ff8fea7ec3f19f6cfa47c93e09ee0f5e7a63ce9e50f167823bc9dc0ece75e3aa9d30e8673a3989ca0e3e7163869c10df66f23749b80dae6ce3629af0d666aa3509a60d1e68633e99d0cd666232c9940c8e63e31a98b0c4661a3089820bfe5f62f69790bb65d22e49700b6e5ae2d29670b2658a2c115e4ae05672af1554a9854329d14c8a5252028b9438a0a4fc27993a89c24d8267931897a4b4255928893249024391f88ea46c23191688a244821f90d885a42520e104c8144011fc0fbc7cc3dd1ea0f2c7843b91d80e9c73c3951c60e0c6f43711b40d7c6ac34d1a20cec6643291900c5c61c30517e0bcc5d42e116c0b3c58c2bd15a0aac5442991480a1c4fc275136098c4b425112408fc46c22d112086c42420910007dc3dc1e50ee074c3941c10dc06bc34c19d0ca062c3041790b8059c2bc1550a6050c274131094047c22c10d08203ec1e40e9070035c19c0c505e02cc1540a104c023c10c07d03a01ac0c4059028812007e03601700940380130050005e06efa778bba1dbeed6766bb11d78eb37553a85d30e8f74339f5ce8e6b7313965ca0e4771f38d5c58e2370d3845c10dff6fb37b5bc8ddb6e93725b80db86d7b699b3ad946c5b609af2d706b3b579aaad4c6a1b4e9a64d29690b461a1ed0667eb3d59d8ce366d3345990cbf65b32b5948c9b649b229902c78637b1998bac54625b109872c30613b07982ac0c601afe97e4be95f02f5d79cbc55de2ecd754ba15cc2e3d70cb7d5ba2dad6c4b595a82d1d67cb35596ac91636b12584ac015f0aef573ab795aaacc561aae9562aa854faa5951aa8453da9c94d2a6052ba93d48ca3d51a28ad444a19508281d3fc9f54f6278d3b49d14e426fd36c9ad4d2266d3249894c025dd2dc9654ae254d29494149c24bd24c91d48a242d2048f9478239d1bc8d5466230d1768b2454a27d12c88d44221ed0e4869430215d09c84541e20cd05482140c203d00c7fd3fa1facfc47da3e89f20f807b73d71e94f387933c51e04ef076f3b31d74ea874b3a11ce4e6072738f1c54e1870337d1bc4dd06df36b1b34d886bb3591aa4d406973471a14cf86733351984cb064f32318f4c6862b3111864c206072ff17d4bd85e32ed1744b905bf2db16b4b4859b2c91624b025782b79598aba5542a59508a72531294147ca2c50d28213ec9e44e9270135c99c4c525e12cc9544a124c123c90c47d23a11ac8c4459228111c87c435216109083641220490007ee3ee1f28f707a63ca1e08ee075e3a61ce8e507163821bc8dc06ce35e1aa8d3068633a1988ca063e3161868c105f62f21748b805ae2ce1628af05662aa1508a6051e28613e89d04d626212c894048e23e11a88b044621a10888203fe1f60f687903b61d20e4870036e1ae0d2867032618a0c085e02de1660ae855029614209c84c024e11e08a84302060fa07883a01be0d606683101760b2054828012e08e04281f00e606a03081600a004701f00d405a02400d8048012000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def normalCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0x1000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000001000f0bf0bf0bf0bf0cf0c000000f0c000002003003002002001000000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001001001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000001001000f0c001000f0bf0bf0bf0bf0cf0c000f0cf0c000001001001000000000000000000000001002002002001000000001001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001001001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000001001f0cf0cf0cf0c000000f0cf0c000000001001001001000000000001f0c000001000000000001001000000000000f0c000000000f0cf0c000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000001001000f0c001000f0bf0bf0bf0bf0cf0c000f0cf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000001000f0cf0c000000000000001000f0c000001000000000000000f0c000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000001001f0cf0cf0cf0c000000f0cf0c000000001001001001000000000001f0c000001000000000001001000000000000f0c000000000f0cf0c000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000001000f0bf0bf0bf0bf0cf0c000000f0c000002003003002002001000000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001001001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000001001000f0c000000000000000000f0cf0c000000000000f0cf0cf0cf0b000000000f0c000000001002002002001000000001001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001001001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0b000000001001001001000000000001f0c000001002002001001000000000000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000001001000f0c001000f0bf0bf0bf0bf0cf0c000f0cf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000001000f0cf0c000000000000001000f0c000001000000000000000f0c000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000001001f0cf0cf0cf0c000000f0cf0c000000001001001001000000000001f0c000001000000000001001000000000000f0c000000000f0cf0c000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000001001000f0c000000000000000000f0cf0c000000001000f0bf0bf0bf0bf0cf0c000000f0c000002003003002002001000000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001001001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0b000000001001001001000000000001f0c000001002002001001000000000000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000001001000f0c001000f0bf0bf0bf0bf0cf0c000f0cf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000001000f0cf0c000000000000001000f0c000001000000000000000f0c000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000001001f0cf0cf0cf0c000000f0cf0c000000001001001001000000000001f0c000001000000000001001000000000000f0c000000000f0cf0c000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000f0c000001001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000001000000000000000000000000000000001001001001000000000000000000000000f0cf0c000000000f0cf0cf0cf0cf0c000000001000000001001002002001001000f0c000001000f0cf0bf0bf0cf0c000000000000000000000000000000000001000f0c000000000000000000000f0c000001000000000000000000000000000000001000000000000000000000000f0cf0c000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000001000000000000000000000000000000000000000001001000f0bf0bf0bf0b000000000f0bf0c000001001001000000000000000000000001002002002001000000001000000f0cf0bf0bf0cf0c000000000000000000000000000001000000f0cf0c000000000000f0c000000000f0c001000000000000000000000000000000f0c000000000000000000001000000000000f0cf0cf0c000000000000f0c000000000000000000000f0c000f0c000002002002002001001000001001000f0cf0cf0c000000000001000001000f0bf0af0af0bf0c000000f0cf0c000001000000000001001f0c000001000f0c000000000000000000000f0c000002002002002000000000001000001001001001001000000f0c001000000000002002001000f0c000000f0cf0c001001001001001001001000000000000000f0cf0cf0c000000000001000f0cf0cf0c000f0cf0c000001001001f0cf0c000000000000000000000000000000000f0cf0cf0c000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0x41d6da658cb1817

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1b6d8ec35faed6eb357aad469f4da5d268f45a1d067f3d9acce632f96cae532792c8e431f8ec6e33178ac4e230f86c2e130782c0e02ff7ebedf2f77abcde2ef76badd2e571b85bedd6db65aed569b459ecd65b258ec561b057ebd5dae56eb559ac55ead55aa54aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x6ff7dbdde6ef75b9dc6df6bb4d9ecb539dce66ee753

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0xdfefb7bbcddeeb73b8dbeb36db5da6cf57aad4ea34fa6d2e9365a3d1687419fcf677399bcd66763b0d7e632f96cae532792c8e431f8ec6e33178ac4e230f86c2e130782c0e02ff7ebedf2f77abcde2ef76badd2e772d75c6e16fb75b6d96bb55a6d167b3596c963b1586c15faf576b95bad566b157ab556a953d6d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x232e291ccd5489a7582be6731ddc23a7cd409dec25cab276711b0949980c8431cad493275187b1f92034190a459bf209829d0d4bb1d729f6d2f81c119ecebfde4c5582be7c6e198a09f83c9c25d0cf672691e78200ec3b8cbc44db91d96a910748b354ea5702e01017a1d53f1eac859cda826b180aca586cb419d6be5ea5d247521884417cbdc41b31a952850145b4d5ae6590083b49ad7cbe196b69cd10d0371c157139981bb982ba55ce8e4461212eff8f86b91ab274f22cf96cacdd8ac138bb8243315421e9962ae994c86007e97390078b116eae9e9bc68272760b250a73b4a489b471e47a3c0e05c2d146ec7a5ca542526cb5aa8dbcba050568352fd7a31d6535a01b0622a28e172b07753459898489d884390fe2af5116d46e56a240d1ad155b9168040dd1eb1f4f7652d67143348b85a54c466208ed602ed2a9439914464abf63a1ce36b4a13e8a3edaeb1752b84a30e1914c95288a6d86bc663118421a6cdc05e0c35c2b678701a8989b81c8c2dccd392a711a7a1f11c36180ac55bd1f97a990b4ab256ea16e2f018139fd43f9e6c658cd27e6d190a4a184ca421d2d066a652077208e83d8bbcc49b71c9628d0547b3d52e25b0183345ab7dbd992b49bd08d42f1614f0f9782bb17ebc4b24ce84411126fb8d87b61af29501fcfd6aabdd0b000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x250a61253d9a4bd01d1ed2953896a0ce265e2eef539e7e389a0c50d823fb5ba4cf938823819601a2da3a9b0cd118440b63a8d19488a3c1b389bad4675fd1419080296aac535469142f908430125ead15d5daa53bfbf0f5a6d29e5f77e293520e8501cb9582aab555a651bee9cf6fdc0151ad58162ba61225007a92c722dc5de6dccc5a46a10fd299046d51fa01832bb66b62f58ccc108a8663cc6e5d59fe03842c36ab830594d35a8181e18b4dcaf0c9693605a361f92333a2d43e605082e998de78e4f4bb129994e11a964f265208a9acb24dd5e671cec693016a0afc7b6973997230e466b10102c2965b75d18ace6a0a04a2e1b90323997c3cb459c76bd92a8c434c65122e8f23867232970ad027e144b463366f78c914420a5b248f73b93c0dd9a8bea4faffc1159b15a172c2640744c2f1c627259874bc9f04d2a94094f57639b2b8cc38d85223507c7f604aad7ac8b55f31030150f09c6181c5641c2ea781149c57306c775c088c6a40753f21d21e1f4f9d19dcecf8bd93da353142aa580141c163c9c0d5158641b6bacd395892401d8a2f45124109dae46f63c597dc2e0b10d9711f9065cd6edb790d8b470e2793a1ba3310856e761ab2d134883e75395b8d6c2df2ee27105c6f374b7878220b42757bca95026a8b3c9b79bd139a15213aa65600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x234e3924d1568aa7db6db4f325e025a8d746a34cc9a4ea8b4f1b8e4ad8ad746a35249a2ae8b4f20124ad78d7469c7249a2ad154fb6db6db77bc0481fa8d746a34cc9a4ea8b4f1b8e4ad8ad746a35249a2ae8b4f23924ad8dd7469c7249a2ad154fb6db6db77bc0481fa5d746a34cc5bcea8b4f1b8e4ad8ad746a34cc9a2ae8b4f23924ad8dd7469c7249a2ad154fb6d6aef780903f4bae8d46998b79d5169e381c95b15ae8d46999349d5169e471c95b15ae8d46a493455d169f6dad5def1ae8d38e493455a2a9f6db6db6ef78096a35d1a8d332693aa2d3c6e392b62b5d1a8d49268aba2d3c8e492b5e35d1a71c9268ab4553edb6db6ddef01207e975d1a8d3316f3aa2d3c6e392b62b5d1a8d34a68aba2d3c8e492b6375d1a71c9268ab4553edb5abbde0240fd2eba351a662de7545a78e07256c56ba351a664d27545a791c7256c56ba351a924d15745a7db6b577bc6ba34e3924d1568aa7db6db4fbbde025a8d746a34cc9a4ea8b4f1b8e4ad8ad746a35249a2ae8b4f20124ad78d7469c7249a2ad154fb6db6db77bc0481fa5d746a34cc5bcea8b4f1b8e4ad8ad746a34d29a2ae8b4f23924ad8dd7469c7249a2ad154fb6d6aef780903f4bae8d46998b79d5169e371c95b15ae8d469993455d169e471c95b15ae8d46a493455d169f6dad5def1ae

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x102803f9f8fa7c3de94f2783b9d8ea748e1ca351937c5e2c6c35c4e25118819a1c643198a14602f97b105c82168b2582b958aa547e149f4f92793af5777a929e6f2b93c1de4421bb1d6ea748f9cf671d8e9c638708d9be346e8c86230178b85a2c6ad55a6d21409d9ece6688d96ca64b218e1d0e31186c26085d7f3f0a04d76115cce56f375a82c14090401c0c0556ab15601002a14ea69329146a250a83489e4ea71369acf2612f9b4aa53309248a411e8ec9233218fc7223188642a131082c36170983c1607007abf3e4ef7bbd5e0e776389c2e66e36dc2de6a349a0cf6a32da2cf6630d91c1622eb74b75eaed72b75aacd60a75628942a75226930974e249208e4622d228e42209007f421e8f27f3e1ccf06f3a1ace067369acd2673298cc0562a14cb25626128924e22108803e1e90a74361a0c86236160ac6128128a8401e0e068321e0a86c32160684810060282802070280c01fefe7ee99f6fa3b3e1eef6cfbd33b9c78e6b32ee76e5b2b94c9ba322e672b931ae270b8312dec3b71b6da6cb61aed6bfb52fb7c68b42f378bbb32eb74b9dcae2c662dbadb6cb5b02d3685eaf2cabab1ae2c2b6afad166b258ac15eaeabd5aa8aa54d46a14f52d36994ba55253e9ea351689434cd0680964acf5273b9d4e6713746825168a448150f2f974b50600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x102803f9f8fa7c3de94f2783bc18ea748e1ca351937c5e2c6c35c4e25118819a1c643198a14602f97b105c82168b2582b958aa547e14b4f082793af5777a929e6f2b93c1de4421bb1d6ea748f9cf671d8e9c638c58d9be34d10c86230178b85a2c6ad55a6d21409d9ece6688d96ca64b218e1d0e31186c26085d7f3f0a04d76115cce56f375a82c15ad0401c0d2256ab15601002a14ea69329146a250a83499790271369acf2612f9bd4c8f309248a411e8ec9233218fc7223188642a123c82c36170983c1607007abf3e7477b954a4e776389c2486e36dc2de6a349a0cf6a32afb576630d91c1622eb74b75eaed72b75aacd60a70728942a75226930974e249208e4622d228e42209007f421e8f24b3e1ccf06f1f1ac7467369acd2673298cc0562a14cb25626128924e22108803e1e90a74361a0c86236160ac6128128a8401e0e068321fac86c3217a884810060282e86070280c01fefe7ee99f6fa3b3e1eef6cfbd33b9c78e6b32ee76e5b2b94c9ba322e672b931ae270c5312dec3b71b6da6cb61aed6bfb52fb7c68b42f378d0332eb74b9eaae2c662dbadb6cb5b02d3685eaf2cabab1ae2c2b6afad166b258ac15eaeabd5aa8aa54d46a14f52d36994ba55253e9ea351689434cd0680964acf5273b9d62a716046825168a448150f2f974b50600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0xc0000000000000000000000000000000000000000000000000000008d900000000000000000000000000000000000008000040000000000000000000000000000000000000000000000000000000000000003800001700000000000000000000000808000000000054c0000000000000000000000005000000000000000000401c600000018000000000000000244000000000000000000000000600000000000000000000000000000000038000000d00d00000000000000000000000000000000000000000000000000000000000000a00000a00000000a00000000000000000000000000000000000000000000000000000800000000000000000000000000010000001b000000000000000000000000000000000000000000000000000000000000000000000000000000000007004000000000000000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x121cfc6f3b9c8c66b3315cb657299387e461b0c85e361305c3c0e0501803fdfcfdbfbeefb7c7c3dded777a5d6e8f1b95c5dcedb75b6d96b745a5cce572595c56370586bedc6db69b2d86bb5aaed4aad51a2d0a8d429ecca6d32974aa4b198b46a2d1286c0a0af5793d5d4ed71395b4dd68b3592c560af574be5d2d552a65529942964d259248e449f9047e3d1d8e26635194b45e2c938a44e2511882361c8b4522614878441e0c8382205007f3f1f4f87b7e1e4f0f93b1d4e8f5393cde46f783bcd86b763add4e93339cc8633138cc05f2f37cb8dd2d164b0572b154a8d52934da44f2733d9ccd2532d94c96431c88436230d84c11f2fd7c3b1d2ec70b91b2dc68b5190c4602f170b458ad562ac50275429d4c235228d44a150074389d4e26d34174c25c28134a04524914823d1c0b460241007440150c854200505add66af55a9d469cf5a5d268f45a1d01cf3c713866cdc6dcc65cd4693419f2465c863f1c61c662f145dc416f0d85c260f0581c014efc51285eef44d2612eec492411c8c45b85bc8441200fed43d1e59ecc39b20dec435b00cebd5dae56eb559ac0ac5429a9d484c251253844211007c3d48a386c34190c5082c159fcf8253c0803c1c0d064da6b3499cca63300200c052c95e9b1379bc5ced156a04ea71277d385bc9e4a9dc1406

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1289349245208f47049188b452251087d5a1753a84169b4a7f3f68f45a1d01e73c773b1d73473391c4226fcb9b4d86b351a4d067c79971b8c31184200fc41770d850760f04572b5fefd7dbe146f40d27136ec4bba126e447b8914884321104803fb4832cf661d8eac762b08dabf5eaed72b63017d62af56aa8aaa60b1389aa024a702a9809a50783a1c0d8683218a1506801409cf6793b044e671379b4d75933994c6612fd54b659a7954a74927934964923cfc873b9ccdc77331b8d4673117cb6572993c9647210fc701e198bc562611878341709038160700ff7f3f5f97b7d5e6f1777b5d40d7379015e170b7dbadb6cb5da9d16873396cb6471385c1606f375b8db6d56ab2d76b355a95469346a5516753d994d6552d9149a451e8d45a250d80bf5f4fe7cbb5d2e674b75b2d568b39a01160af572b65cab554ac06a79429548a351286449f9047e3c9b8e26530978c2562d158a44e2511882361d0d0142e15094341d0883822050101801f4f87b3d3ecf0f97c3dce8f57a3cce0f1373bddced763add4e93339cc8637238cc05f2f37cb85b2d164b0d96c154a8532934ca04f6833c98cd2532c90c92331d8cc56230d84c11f0f478bd5e0e470375c0d46833190c564b1170b4582b560a450a9540954c2311084401f500053c9d4e00134170b0552c00

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0xb6f4480b16cf45602cef9e954073befb6fa2e80916cf44501677cf65501cef9ecbe8ba0205b3d114059df3d954073be7b2f80e10000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x40000000004000000000400000000040000000004000000000400000000040000000004000000000400001500a00000000010000000001000000000100000000010001400008001000000000814000000000400000054a0000002a154000000000400001500a0000000000010000000508000000010000000001000140000800100000000081400000015a00000000100000000010000000a815400001500a00000000000040000000004000000000415000502a08000010001000000000100000000010000000001000000000100000000010000000001000000000000040000050020000028005000000000105400140a80000004000000000400050000200040000000020500000000010000001528000000a855000000000100000540280000000000040000001420000000040000000004000500002000400000000205000000056800000000400000000040000002a0550000054028000000000004000000002500000054280000000001050000000840000000004000000000400000000040000000004000000000400000000040000000000001000001400800000a0014000000000415000502a080000100010000000001000000000100000000400000000205000000000100000000010000000001000000000100000540280000000000040000001420000000040000000004000500002000400000000205000000000000000055200000020040000002a05500000540280000000000040000000025000000542800000000010500000008400000000040000000004000000000400000000040000000004000000000400000000000010000000001000000000105400140a8200000400040000000004000000000400000001000000000814000000000400000000040000000004000000000400001500a00000000010000000001000000000100000000010001400008001000000000814000000000400000054a0000002a154000000000400001500a0000000000010000000508000000010000000001000140000800100000000081400000015a00000000100000000010000000a815400001500a00000000000040000000004000000000415000502a0800001000100000000010000000001000000000100000000010000000001000000000100000000000004000005002005402800002a000001505400140a80000004000000000400050000200040000000020500000000010000001528000000a855000000000100000540280000000000040000001420000000040000000004000500002000400000000205000000056800000000400000000040000002a0550000054028000000000001000000000100000054280540002000200000400040000000004000000000400000000040000000004000000000400000000040000000000001000001400800000a0014000000000415000502a080000100010000000001000000000100000000400000000205000000000100000000010000000001000000000100000540280000000000040000001420000000040000000004000500002000400000000205000000000000000055200000020040000002a05500000540280000000000040000000025000000542800000000010500000008400000000040000000004000000000400000000040000000004000000000400000000000010000000001000000000105400140a8200000400040000000004000000000400000001000000000814000000000400000000040000000004000000000400001500a00000000000100000005080000000100000000010001400008001000000000814000000000400000054a0000000010000000a815400001500a0000000000010000000508000000010000000001000140000800100000000081400000015a00000000100000000010000000a815400001500a00000000000040000000004000000000415000502a08000010001000000000100000000010000000001000000000100000000010000000001000000000000040000050020054028000000000400000000040000000004000000000400050000200040000000020500000000010000001528000000a855000000000100000540280000000000040000001420000000040000000004000500002000400000000205000000056800000000400000000040000002a0550000054028000000000001000000000100000054280540002000200000400040000000004000000000400000000040000000004000000000400000000040000000000001000001400800000a0014000000000415000502a080000100010000000001000000000100000000400000000205000000000100000000010000000001000000000100000540280000000000040000001420000000040000000004000500002000400000000205000000000000000055200000020040000002a05500000540280000000000040000000025000000542800000000010500000008400000000040000000004000000000400000000040000000004000000000400000000000010000000001000000000105400140a8200000400040000000004000000000400000001000000000814000000000400000000040000000004000000000400001500a00000000000100000005080000000100000000010001400008001000000000814000000000400000054a0000000010000000a815400001500a00000000000100000005080000000100000000010001400008001000000000100000000010000000001000000000100000000010000000001000000000000040000000004000000000415000502a0800001000000040020000002a0541000000000200000400152a000000568000000800050028000200000040000a014000000080110800000005400000a000000009005400020020000080400542a0000015000402a05280000001502a00000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0x2b007f07f0cf00f05f09f0af0af0104c001f03f0aef5f01f07f07f07f0304c001f03f09ef6f01f08f06f07f03021f07f09f0af03f0af0af0af0a002021f07f0af09f03f0af0af09f0b002021f07f0af09f03f0af09f0af0c001021f08f08f0af03f0af09f0af0c001000000001f0b000001000001f0c000000000000f0c001000000001f0c000021f08f07f0bf05f06f0cf09f0c001021f08f07f0cf03f07f0cf09f0c001021f08f08f0bf02f08f0cf09f0c001000000000f0c001000000000001f0c000000000001f0c000f0c001000000000000000000f0b004f0b000000000000000000000f0c002f0c000000000000001f0c000f0c001000000000000000000000000001f0c000f0c001000000000000000000000001f0cf0c001

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0x18ecbeec0000210420630840a50c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ed48d9cd000541a810b45f5b35169d006e1370000b9b82a4b9147ce397188143721c000cf2ad78bc6a148626b000000000000000000000000000000114853bb000035d6baa17d751c55230000000000000000000000000000000bc440220000cedacd8ac68c46c24cb9933b19d000d70bd3a368996fc55f180aedcfd000210420630840a51c6119cbe1d7700019632c4c26587ee985

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xceccebceace9b3ab39b38b37ce4ce3ce2ce1ce0cdfcdecddcdccdbcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0ccfcceccdcccccbccacc9cc8e75e74e73e72e71e70e6fe6ee6de6ce6be6acbbcbacb90f62a32a22a12a029f44c44b44a4494484474464454444434425ef5ee5ed5ec5eb43c43b43a28b28a28928828728628528428328242f42e42d42c42b42a42942842742642542442342242142041f41e41d41c41b41a5c75c65c55c45c35c276f76e91b91a91991891791691591491391291191090f90e90d90c90bab8ab7ab6ab5ab4ab3ab29039029019008ff8fe8fd8fc8fb74c74b74a74974874774674574474374274174073f73e73d73c73b73a7397387377367357347337327317308dd72e72d57e57d57c57b57a57957857757657557457357257157056f56e56d56c56b56a5697167157148c18c08bf8be8bd8bc8bb8ba8b98b88b78b68b58b48b38b28b18b08af8ae8ad8ac8ab8aa8a98a88a78a68a58a48a38a28a18a089f89e89d89c89b89a89989889789689589489389289189088f88e88d88c88b88a889888887886885884883882a2fa2ea2da2ca2ba2aa29a28a27bd4bd3bd2bd1bd0bcfbcebcdbcca1da1ca1ba1a86b86a869868867866a13a12a11a10a0fa0ea0da0c85d85c85ba08a07a06a05a04a03a02a01a009ff9fe9fd9fc9fb9fa9f99f89f79f69f59f49f39f29f19f09ef84083f83e83d83c83b83a8398388378368358348338326836824d34d24d14d04cf32031f31e31d31c31b31a31931831731616716616516416316216116015f15e15d15c15b15a159158157156ec4ec3ec2ec1ec0ebfebeebdebcebbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0d01d00cffcfecfdcfcb4db4c99d99c99bb48b47b46b45cf2cf1cf0cefceeced1a618917a17817316815614013a1381270fa0e10de09e09507700a006

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def alpha (i : Fin 10) : ℕ := alphaCode i.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def beta (j : Fin 430) : ℕ := betaCode j.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def colour (e : Fin 10 × Fin 430) : Fin 3852 := Fin.ofNat 3852 (alpha e.1+beta e.2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pivotCell (g : Fin 3852) : Fin 10 × Fin 430 := finProdFinEquiv.symm (Fin.ofNat 4300 (pivotCode g.val))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def freeCell (d : Fin 448) : Fin 10 × Fin 430 := finProdFinEquiv.symm (Fin.ofNat 4300 (freeCode d.val))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def opposite (d : Fin 448) : Fin 10 × Fin 430 := finProdFinEquiv.symm (Fin.ofNat 4300 (negativeCode d.val))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def forward : Fin 3852 ⊕ Fin 448 → Fin 10 × Fin 430 := Sum.elim pivotCell freeCell
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def backward (e : Fin 10 × Fin 430) : Fin 3852 ⊕ Fin 448 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<3852 then .inl (Fin.ofNat 3852 i) else .inr (Fin.ofNat 448 (i-3852))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev pivotInversePred (i : Fin 3852) : Prop :=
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
private def pivotInverseUntil3852 : CriticalFifthIdentity.Read pivotInversePred 3852 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3850) 2 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 3852) : pivotInversePred i := pivotInverseUntil3852.holds i i.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev freeInversePred (i : Fin 448) : Prop :=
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
private theorem freeInverse (i : Fin 448) : freeInversePred i := freeInverseUntil448.holds i i.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 3852 ⊕ Fin 448) ≃ (Fin 10 × Fin 430) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev pivotColourPred (i : Fin 3852) : Prop :=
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
private def pivotColourUntil3852 : CriticalFifthIdentity.Read pivotColourPred 3852 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3825) 27 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 3852) : pivotColourPred i := pivotColourUntil3852.holds i i.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 3852) : colour (pos (.inl g))=g := pivotColour g

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def norm (d : Fin 448) (l : Fin 10) : ZMod 3853 := (normalCode (d.val*10+l.val) : ZMod 3853)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def probe (l : Fin 10) : Fin 448 := Fin.ofNat 448 (probeCode l.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def ch (c : Fin 19) : Fin 448 := Fin.ofNat 448 (chordCode c.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def cycles (d : Fin 448) (c : Fin 19) : ZMod 3853 :=
  let v := cycleCode (d.val*19+c.val)
  if v=2 then -1 else (v : ZMod 3853)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def arm (i : Fin 10) (c : Fin 19) : ZMod 3853 := (armCode (c.val*10+i.val) : ZMod 3853)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def recov (c : Fin 19) (i : Fin 10) : ZMod 3853 := (recCode (c.val*10+i.val) : ZMod 3853)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def tree (t : Fin 429) : Fin 448 := Fin.ofNat 448 (treeCode t.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def forestForward : Fin 429 ⊕ Fin 19 → Fin 448 := Sum.elim tree ch
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def forestBack (e : Fin 448) : Fin 429 ⊕ Fin 19 :=
  let j := forestInverse e.val
  if j<429 then .inl (Fin.ofNat 429 j) else .inr (Fin.ofNat 19 (j-429))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev treeInversePred (i : Fin 429) : Prop :=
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
private def treeInverseUntil429 : CriticalFifthIdentity.Read treeInversePred 429 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil375) 54 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 429) : treeInversePred i := treeInverseUntil429.holds i i.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev chordInversePred (i : Fin 19) : Prop :=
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
private def forest : (Fin 429 ⊕ Fin 19) ≃ Fin 448 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def height (v : Fin 430) : ℕ := label v.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def stop (v : Fin 430) : ℕ := finish v.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def parent (v : Fin 430) : Fin 430 := Fin.ofNat 430 (parentCode v.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def prev (v : Fin 430) : Fin 430 := Fin.ofNat 430 (prevCode v.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def jumps (v : Fin 430) : ℕ := jumpCode v.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def child (t : Fin 429) : Fin 430 := Fin.ofNat 430 (childCode t.val)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def down (t : Fin 429) : Bool := downCode t.val==1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def head (d : Fin 448) : Fin 430 := (freeCell d).2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def tail (d : Fin 448) : Fin 430 := (opposite d).2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev heightInvPred (v : Fin 430) : Prop :=
  Fin.ofNat 430 (dfsCode (height v))=v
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
private def heightInvUntil430 : CriticalFifthIdentity.Read heightInvPred 430 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil375) 55 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 430) : heightInvPred v := heightInvUntil430.holds v v.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev childInvOkPred (t : Fin 429) : Prop :=
  Fin.ofNat 429 (childInv (child t).val)=t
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
private def childInvOkUntil429 : CriticalFifthIdentity.Read childInvOkPred 429 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil375) 54 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 429) : childInvOkPred t := childInvOkUntil429.holds t t.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev verticesPred (v : Fin 430) : Prop :=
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
private def verticesUntil430 : CriticalFifthIdentity.Read verticesPred 430 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil416) 14 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 430) : verticesPred v := verticesUntil430.holds v v.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev edgesPred (t : Fin 429) : Prop :=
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
private def edgesUntil429 : CriticalFifthIdentity.Read edgesPred 429 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil400) 29 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 429) : edgesPred t := edgesUntil429.holds t t.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev treeRowsPred (t : Fin 429) : Prop :=
  ∀ c : Fin 19, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 3853) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 3853) height stop child down t (tail (ch c)))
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
private def treeRowsUntil429 : CriticalFifthIdentity.Read treeRowsPred 429 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil424) 5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 429) : treeRowsPred t := treeRowsUntil429.holds t t.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev chordRowsPred (c : Fin 19) : Prop :=
  ∀ j : Fin 19, cycles (ch c) j=if c=j then 1 else 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordRowsUntil12 : CriticalFifthIdentity.Read chordRowsPred 12 :=
  CriticalFifthIdentity.extend chordRowsPred (CriticalFifthIdentity.start chordRowsPred) 12 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def chordRowsUntil19 : CriticalFifthIdentity.Read chordRowsPred 19 :=
  CriticalFifthIdentity.extend chordRowsPred (chordRowsUntil12) 7 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordRows (c : Fin 19) : chordRowsPred c := chordRowsUntil19.holds c c.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev oppositeOkPred (d : Fin 448) : Prop :=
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
private def oppositeOkUntil448 : CriticalFifthIdentity.Read oppositeOkPred 448 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil420) 28 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 448) : oppositeOkPred d := oppositeOkUntil448.holds d d.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 448 → ZMod 3853)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 3853)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 448) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 430 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 430 => Fin.ofNat 429 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 19, arm i c=CriticalFifthIdentity.fold 448 (fun k =>
    let d := Fin.ofNat 448 k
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
theorem readArms (i : Fin 10) (c : Fin 19) : arm i c=
    ∑ d,((if (pos (.inr d)).1=i then 1 else 0)-(if (pos (.inl (colour (pos (.inr d))))).1=i then 1 else 0))*cycles d c := by
  rw [CriticalFifthIdentity.sum_as_fold]
  simpa only [oppositeOk,show ∀ e, freeCell e=pos (.inr e) from fun _ => rfl] using armNumerals i c

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev chordNumeralsPred (c : Fin 19) : Prop :=
  ∀ j : Fin 19, (if c=j then (1:ZMod 3853) else 0)=
    CriticalFifthIdentity.fold 10 (fun k => recov c (Fin.ofNat 10 k)*arm (Fin.ofNat 10 k) j)+
    CriticalFifthIdentity.fold 10 (fun k => norm (ch c) (Fin.ofNat 10 k)*cycles (probe (Fin.ofNat 10 k)) j)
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
private def chordNumeralsUntil19 : CriticalFifthIdentity.Read chordNumeralsPred 19 :=
  CriticalFifthIdentity.extend chordNumeralsPred (chordNumeralsUntil18) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chordNumerals (c : Fin 19) : chordNumeralsPred c := chordNumeralsUntil19.holds c c.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem chordEq (c j : Fin 19) : (if c=j then (1:ZMod 3853) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private abbrev normNumeralsPred (d : Fin 448) : Prop :=
  ∀ l : Fin 10, norm d l=CriticalFifthIdentity.fold 19
    (fun k => cycles d (Fin.ofNat 19 k)*norm (ch (Fin.ofNat 19 k)) l)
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
private def normNumeralsUntil448 : CriticalFifthIdentity.Read normNumeralsPred 448 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil444) 4 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 448) : normNumeralsPred d := normNumeralsUntil448.holds d d.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 448) (l : Fin 10) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 430 → ZMod 3853)
    (zero : ∀ g : Fin 3852,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 430) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 3853) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e

end B430Physical

namespace B430Physical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 430 → ZMod 3853)
    (zero : ∀ g : Fin 3852,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 10 → ZMod 3853,∀ d : Fin 448,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 3853) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col

end B430Physical

end

section

namespace B430Physical

open CriticalOrbitVerifier

def chart : Chart 3853 10 430 3852 10 448 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity

end B430Physical

namespace Friedland430

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
local instance : Fact (Nat.Prime 3853) := ⟨by norm_num⟩

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private abbrev chartColorsPred (d : Fin 448) : Prop :=
  B430Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=3852) B430Physical.chart.α B430Physical.chart.β (B430Physical.chart.pos (.inr d))).val
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough24 : CriticalFifthIdentity.Read chartColorsPred 24 :=
  CriticalFifthIdentity.extend chartColorsPred (CriticalFifthIdentity.start chartColorsPred) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough48 : CriticalFifthIdentity.Read chartColorsPred 48 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough24) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough72 : CriticalFifthIdentity.Read chartColorsPred 72 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough48) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough96 : CriticalFifthIdentity.Read chartColorsPred 96 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough72) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough120 : CriticalFifthIdentity.Read chartColorsPred 120 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough96) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough144 : CriticalFifthIdentity.Read chartColorsPred 144 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough120) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough168 : CriticalFifthIdentity.Read chartColorsPred 168 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough144) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough192 : CriticalFifthIdentity.Read chartColorsPred 192 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough168) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough216 : CriticalFifthIdentity.Read chartColorsPred 216 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough192) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough240 : CriticalFifthIdentity.Read chartColorsPred 240 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough216) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough264 : CriticalFifthIdentity.Read chartColorsPred 264 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough240) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough288 : CriticalFifthIdentity.Read chartColorsPred 288 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough264) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough312 : CriticalFifthIdentity.Read chartColorsPred 312 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough288) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough336 : CriticalFifthIdentity.Read chartColorsPred 336 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough312) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough360 : CriticalFifthIdentity.Read chartColorsPred 360 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough336) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough384 : CriticalFifthIdentity.Read chartColorsPred 384 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough360) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough408 : CriticalFifthIdentity.Read chartColorsPred 408 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough384) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough432 : CriticalFifthIdentity.Read chartColorsPred 432 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough408) 24 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartColorsThrough448 : CriticalFifthIdentity.Read chartColorsPred 448 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough432) 16 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private theorem chartColors (d : Fin 448) : chartColorsPred d := chartColorsThrough448.holds d d.isLt

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private abbrev chartNormalsPred (d : Fin 448) : Prop :=
  ∀ l : Fin 10, B430Numbers.data.normal d l = B430Physical.chart.norm d l
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough12 : CriticalFifthIdentity.Read chartNormalsPred 12 :=
  CriticalFifthIdentity.extend chartNormalsPred (CriticalFifthIdentity.start chartNormalsPred) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough24 : CriticalFifthIdentity.Read chartNormalsPred 24 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough12) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough36 : CriticalFifthIdentity.Read chartNormalsPred 36 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough24) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough48 : CriticalFifthIdentity.Read chartNormalsPred 48 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough36) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough60 : CriticalFifthIdentity.Read chartNormalsPred 60 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough48) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough72 : CriticalFifthIdentity.Read chartNormalsPred 72 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough60) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough84 : CriticalFifthIdentity.Read chartNormalsPred 84 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough72) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough96 : CriticalFifthIdentity.Read chartNormalsPred 96 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough84) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough108 : CriticalFifthIdentity.Read chartNormalsPred 108 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough96) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough120 : CriticalFifthIdentity.Read chartNormalsPred 120 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough108) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough132 : CriticalFifthIdentity.Read chartNormalsPred 132 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough120) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough144 : CriticalFifthIdentity.Read chartNormalsPred 144 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough132) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough156 : CriticalFifthIdentity.Read chartNormalsPred 156 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough144) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough168 : CriticalFifthIdentity.Read chartNormalsPred 168 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough156) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough180 : CriticalFifthIdentity.Read chartNormalsPred 180 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough168) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough192 : CriticalFifthIdentity.Read chartNormalsPred 192 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough180) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough204 : CriticalFifthIdentity.Read chartNormalsPred 204 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough192) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough216 : CriticalFifthIdentity.Read chartNormalsPred 216 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough204) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough228 : CriticalFifthIdentity.Read chartNormalsPred 228 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough216) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough240 : CriticalFifthIdentity.Read chartNormalsPred 240 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough228) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough252 : CriticalFifthIdentity.Read chartNormalsPred 252 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough240) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough264 : CriticalFifthIdentity.Read chartNormalsPred 264 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough252) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough276 : CriticalFifthIdentity.Read chartNormalsPred 276 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough264) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough288 : CriticalFifthIdentity.Read chartNormalsPred 288 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough276) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough300 : CriticalFifthIdentity.Read chartNormalsPred 300 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough288) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough312 : CriticalFifthIdentity.Read chartNormalsPred 312 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough300) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough324 : CriticalFifthIdentity.Read chartNormalsPred 324 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough312) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough336 : CriticalFifthIdentity.Read chartNormalsPred 336 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough324) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough348 : CriticalFifthIdentity.Read chartNormalsPred 348 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough336) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough360 : CriticalFifthIdentity.Read chartNormalsPred 360 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough348) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough372 : CriticalFifthIdentity.Read chartNormalsPred 372 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough360) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough384 : CriticalFifthIdentity.Read chartNormalsPred 384 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough372) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough396 : CriticalFifthIdentity.Read chartNormalsPred 396 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough384) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough408 : CriticalFifthIdentity.Read chartNormalsPred 408 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough396) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough420 : CriticalFifthIdentity.Read chartNormalsPred 420 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough408) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough432 : CriticalFifthIdentity.Read chartNormalsPred 432 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough420) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough444 : CriticalFifthIdentity.Read chartNormalsPred 444 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough432) 12 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private def chartNormalsThrough448 : CriticalFifthIdentity.Read chartNormalsPred 448 :=
  CriticalFifthIdentity.extend chartNormalsPred (chartNormalsThrough444) 4 (by decide +kernel)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private theorem chartNormals (d : Fin 448) : chartNormalsPred d := chartNormalsThrough448.holds d d.isLt

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,430,3766] 3852 :=
  B430Numbers.rank_from_chart B430Physical.chart chartColors chartNormals

end Friedland430

end
