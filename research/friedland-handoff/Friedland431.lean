import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # Generic complex rank of 10 by 431 by 3775 tensors

Over the prime field of order 7723 a character of order 3861 gives the first
two factors. A spanning forest on 431 columns reduces the equations in the
449 free cells to ten normal coordinates. The ordinary columns form a
vector-polynomial evaluation matrix. Ten certified top-coefficient
extractors and shifts by the evaluation nodes establish its injectivity.

The residual matrices certify packets with ten ordinary groups and nine
shared points, and packets with six groups and five shared points.
Eight width-439 packets and one width-263 packet span the tangent using
3861 points. The dimension count supplies the lower bound. -/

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

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
private def normalWordsPage0 : Array ℕ := #[
  0x1000800000000000078a8003e2a,
  0x1e2af1500000000000000004000001,
  0x1e29f14f8abc55e2a0000008000001,
  0x1000800400000000078a8001e2a,
  0x1001000400200100078a8001e2a,
  0x40020010008000000000,
  0x2002001000400000000078a8003e2a,
  0x20000000003c54000]
private def normalWordsPage1 : Array ℕ := #[
  0x1e2af1500000020010008007c54001,
  0x100000000000000000000000000,
  0x1e29f1500000000000000004000001,
  0x3c55e2af1578abc55e2a0000000000000,
  0x100078abc55e2af1578a8001e2a,
  0x1e2af1500000000000000004000001,
  0x3c55e2af14f8a7c540000000003c54000,
  0x10008000000000f1578a8001e2a]
private def normalWordsPage2 : Array ℕ := #[
  0x200000080040000000000004002001,
  0x1000800000000000078a8000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000]
private def normalWordsPage3 : Array ℕ := #[
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x80040000000000000002000]
private def normalWordsPage4 : Array ℕ := #[
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000]
private def normalWordsPage5 : Array ℕ := #[
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c54000000000000000000078a8001e2a,
  0x1e2af1578a80000000000007c54001,
  0x2000,
  0x1000800400000000078a8000000]
private def normalWordsPage6 : Array ℕ := #[
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a]
private def normalWordsPage7 : Array ℕ := #[
  0x200000000000000000000000000000,
  0x3c54000000000000000000078a8001e2a,
  0x1e2af1578a80000000000007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000]
private def normalWordsPage8 : Array ℕ := #[
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x1000800400000000078a8001e2a,
  0x1e29f14f8abc55e2a0000008000002,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001]
private def normalWordsPage9 : Array ℕ := #[
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x1000800400000000078a8001e2a]
private def normalWordsPage10 : Array ℕ := #[
  0x1,
  0x4000000,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000]
private def normalWordsPage11 : Array ℕ := #[
  0x1e29f1500000000000000004000001,
  0x2002000800000000000078a8001e2a,
  0x3c55e2af1578abc540000000000000000,
  0x20000000003c54000,
  0x1000800400000000078a8003e2a,
  0x1,
  0x4000000,
  0x1e29f14f8a80000000000007c54001]
private def normalWordsPage12 : Array ℕ := #[
  0x20010003c55e2af1578a4003e29,
  0x1e2af1500000000010008004000001,
  0x20000000000000000,
  0x40000000000000000000,
  0x100080000000000000000000000,
  0x1e29f1500000000000000004000001,
  0x2002000800000000000078a8001e2a,
  0x80040000000000000002000]
private def normalWordsPage13 : Array ℕ := #[
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000]
private def normalWordsPage14 : Array ℕ := #[
  0x40000000000000000000,
  0x80000000000000000000000,
  0x100000000000000000000000000,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000]
private def normalWordsPage15 : Array ℕ := #[
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a]
private def normalWordsPage16 : Array ℕ := #[
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000]
private def normalWordsPage17 : Array ℕ := #[
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000]
private def normalWordsPage18 : Array ℕ := #[
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000]
private def normalWordsPage19 : Array ℕ := #[
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c54000000000000000000078a8001e2a,
  0x1e2af1578a80000000000007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000]
private def normalWordsPage20 : Array ℕ := #[
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000]
private def normalWordsPage21 : Array ℕ := #[
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000]
private def normalWordsPage22 : Array ℕ := #[
  0x20000000000000000,
  0x1000800400000000078a8001e2a,
  0x1e29f14f8abc55e2a0000008000002,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001,
  0x2000]
private def normalWordsPage23 : Array ℕ := #[
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x1000800400000000078a8001e2a,
  0x1]
private def normalWordsPage24 : Array ℕ := #[
  0x4000000,
  0x1e29f14f8a80000000000007c54001,
  0x20010003c55e2af1578a4003e29,
  0x1e2af1500000000010008004000001,
  0x20000000000000000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e29f1500000000000000004000001]
private def normalWordsPage25 : Array ℕ := #[
  0x2002000800000000000078a8001e2a,
  0x3c55e2af1578abc540000000000000000,
  0x20000000003c54000,
  0x1000800400000000078a8003e2a,
  0x1,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x1000800000000000078a8001e2a]
private def normalWordsPage26 : Array ℕ := #[
  0x1e2af1500000000010008004000001,
  0x20000000000000000,
  0x40000000000000000000,
  0x80000000000000000000000,
  0x100000000000000000000000000,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000]
private def normalWordsPage27 : Array ℕ := #[
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000]
private def normalWordsPage28 : Array ℕ := #[
  0x80000000000000000000000,
  0x100000000000000000000000000,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000]
private def normalWordsPage29 : Array ℕ := #[
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000]
private def normalWordsPage30 : Array ℕ := #[
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000]
private def normalWordsPage31 : Array ℕ := #[
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000]
private def normalWordsPage32 : Array ℕ := #[
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001]
private def normalWordsPage33 : Array ℕ := #[
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c54000000000000000000078a8001e2a,
  0x1e2af1578a80000000000007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000]
private def normalWordsPage34 : Array ℕ := #[
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a]
private def normalWordsPage35 : Array ℕ := #[
  0x1e2af1500000020010008007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000]
private def normalWordsPage36 : Array ℕ := #[
  0x1000800400000000078a8001e2a,
  0x1e29f14f8abc55e2a0000008000002,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001,
  0x2000,
  0x1000800400000000078a8000000]
private def normalWordsPage37 : Array ℕ := #[
  0x4000000,
  0x1e29f1500000000000000004000001,
  0x2002000800000000000078a8001e2a,
  0x3c55e2af1578abc540000000000000000,
  0x20000000003c54000,
  0x1000800400000000078a8003e2a,
  0x1,
  0x4000000]
private def normalWordsPage38 : Array ℕ := #[
  0x1e29f14f8a80000000000007c54001,
  0x20010003c55e2af1578a4003e29,
  0x1e2af1500000000010008004000001,
  0x20000000000000000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e29f1500000000000000004000001,
  0x2002000800000000000078a8001e2a]
private def normalWordsPage39 : Array ℕ := #[
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x1000800400000000078a8003e2a,
  0x1,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000]
private def normalWordsPage40 : Array ℕ := #[
  0x20000000000000000,
  0x40000000000000000000,
  0x80000000000000000000000,
  0x100000000000000000000000000,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000]
private def normalWordsPage41 : Array ℕ := #[
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x80000000000000000000000]
private def normalWordsPage42 : Array ℕ := #[
  0x100000000000000000000000000,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000]
private def normalWordsPage43 : Array ℕ := #[
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x80040000000000000002000]
private def normalWordsPage44 : Array ℕ := #[
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000]
private def normalWordsPage45 : Array ℕ := #[
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c54000000000000000000078a8001e2a,
  0x1e2af1578a80000000000007c54001,
  0x2000,
  0x1000800400000000078a8000000]
private def normalWordsPage46 : Array ℕ := #[
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a]
private def normalWordsPage47 : Array ℕ := #[
  0x200000000000000000000000000000,
  0x3c54000000000000000000078a8001e2a,
  0x1e2af1578a80000000000007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000]
private def normalWordsPage48 : Array ℕ := #[
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x1e2af1578abc55e2a0000004000001,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001]
private def normalWordsPage49 : Array ℕ := #[
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x200100080040020010008000000000,
  0x3c55e2af1578abc540000000000000000,
  0x20000000000000000,
  0x1000800400000000078a8001e2a]
private def normalWordsPage50 : Array ℕ := #[
  0x1e29f14f8abc55e2a0000008000002,
  0x2001000400200100078a8001e2a,
  0x200000000000000000000000000000,
  0x3c5400000078abc55e2af1578a8001e2a,
  0x1e2af1500000020010008007c54001,
  0x2000,
  0x1000800400000000078a8000000,
  0x4000000]
private def normalWordsPage51 : Array ℕ := #[
  0x1e29f1500000000000000004000001,
  0x2002000800000000000078a8001e2a,
  0x3c55e2af1578abc540000000000000000,
  0x20000000003c54000,
  0x1000800400000000078a8003e2a,
  0x1,
  0x4000000,
  0x1e29f14f8a80000000000007c54001]
private def normalWordsPage52 : Array ℕ := #[
  0x20010003c55e2af1578a4003e29,
  0x1e2af1500000000010008004000001,
  0x20000000000000000,
  0x40000000000000000000,
  0x100080000000000000000000000,
  0x1e29f1500000000000000004000001,
  0x2002000800000000000078a8001e2a,
  0x80040000000000000002000]
private def normalWordsPage53 : Array ℕ := #[
  0x3c55e2af14f8a40000000000003c52000,
  0x1000800400000000078a8003e2a,
  0x1,
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000]
private def normalWordsPage54 : Array ℕ := #[
  0x40000000000000000000,
  0x80000000000000000000000,
  0x100000000000000000000000000,
  0x200000000000000000000000000000,
  0x80040000000000000002000,
  0x3c55e2af14f8a40000000000003c52000,
  0x2000,
  0x1000800400000000078a8000000]
private def normalWordsPage55 : Array ℕ := #[
  0x4000000,
  0x1e2af1578abc55e2af150000000000,
  0x8000000000,
  0x10000000000000,
  0x20000000000000000,
  0x40000000000000000000,
  0x80000000000000000000000,
  0x100000000000000000000000000]
private def normalWordsPage56 : Array ℕ := #[
  0x200000000000000000000000000000]
private def normalWordsPages : Array (Array ℕ) := #[normalWordsPage0,normalWordsPage1,normalWordsPage2,normalWordsPage3,normalWordsPage4,normalWordsPage5,normalWordsPage6,normalWordsPage7,normalWordsPage8,normalWordsPage9,normalWordsPage10,normalWordsPage11,normalWordsPage12,normalWordsPage13,normalWordsPage14,normalWordsPage15,normalWordsPage16,normalWordsPage17,normalWordsPage18,normalWordsPage19,normalWordsPage20,normalWordsPage21,normalWordsPage22,normalWordsPage23,normalWordsPage24,normalWordsPage25,normalWordsPage26,normalWordsPage27,normalWordsPage28,normalWordsPage29,normalWordsPage30,normalWordsPage31,normalWordsPage32,normalWordsPage33,normalWordsPage34,normalWordsPage35,normalWordsPage36,normalWordsPage37,normalWordsPage38,normalWordsPage39,normalWordsPage40,normalWordsPage41,normalWordsPage42,normalWordsPage43,normalWordsPage44,normalWordsPage45,normalWordsPage46,normalWordsPage47,normalWordsPage48,normalWordsPage49,normalWordsPage50,normalWordsPage51,normalWordsPage52,normalWordsPage53,normalWordsPage54,normalWordsPage55,normalWordsPage56]
private def normalWords (i : ℕ) : ℕ := ((normalWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def annWordsPage0 : Array ℕ := #[
  0x169709a842d62ac21e1c5f1ef4b062186e94ad8de49f023811cbf5c80e102044c4e8f540e782fb774c859655a256636b5eeea2800f060ab2d45406e7c6f9a801886157026c8daec777415d75eb8e91acec37b855550b21af5697454d24b5896986ab8e4ded30daa9c65d06dd95e7d7991b80a8ce34e4704751dc99b4df626c9342f14471abef23ec8536df62de8420e093c29c121663c2264ffc1680bd05480cc65ac63e478831b9280bb61dc76cdd55a9134aa3a604062e01c1d66a6577b3f168c0201c75a8eb9e0001dd29e8f21c7d727cdb1e51723372672a8e5672d01cedbb8701692a34802544aa4658bbcb33b39af08ebd9b753fba1262b8edce55d38dd4129b7fb5999c9c1c78a2e60ea78fd77a38d33c7339b854b5c2fd5aa499f4203c500b9978713cfcaae771079b982df74e109983bf46b0c0b903bd55ca399ded4a19d644a08df18eedcc57e0e58d424103cc3447def5f5393a7ddf396e24452694df4aff6b47a3012562f3ae152ee6a5524f1ab14b17ba9892b5b4e3ecd8c353b173a396795a26a7e74b2e422df0ca04d2eb0cb7dbded4cecfa476a053fb9c105a428c790c43bf791465c2140b1deb74970c78ca0e8648f8d90fd3b0f3495ce1ab759d83949e08a4c5e41057c8068546ba0f699d9bc5b04694c245b6701c69182f04cc8bc9391648c79ea2492fd19244ae1d2379834a76f99553ba3c6863778e9bd2ed7aee987a31b47090ed437030e744d384d076a89b2412a96faeaff72d971228f2eb67761a9c113248265170953c0a5f3384a5587bc414c86b01c40b5b4799d2559dbdbb0996e6377e2b7431ed19251d70779dbb299a53b8c7797f7894e9b8c591aa19de80fb2556d8e507f9d8f73aa7f259a80e428c68739c387c6055924b14173048986b1ccc42c0eadbe98ceb8a0c46638fed656ee4662a7814abcd105f5f43d15835b69f35570a29bd05b4e586f2c2e3400debc81b96dc369920f61b2b1d97650e9870166ff0447,
  0x20005ba7299261872673d07785384cb5c944e0addb33d79034b5c417553ac4a361aae4149bfe692b269395394f91c2b88d07aea6d68d1febae69376ab443e50d64e4fc05432946782e42b68d36db22f980f4a0d622179b4c1b3049773a52a3a31fb00a7a2cd32d2981fae04c678d6ed15e1f385c548b6f727cce6eeb33d18e67cef4a4702d6950a4e45f35d5e3bb598047efcab9b215a1fe09a18ac97276d08bb2fbc88a0a4980f2a01af450aa66a60d24be1580fa241607a358faf50d30913f7430c2e59317fbca78e348d8f41485d3e6b516af7594248013f02c483aeaa8774198e7f1200035d7736b081c97321f0388a1b936425316ec479cff25e32954162c60a9d0a785d2cce8e8e566ac75dd813331ac5401dc15bf46436d6dea5cc04956f12d297194b9e77275a1497a89f776130dd23503af76f9b3c02cc37c0e5ede9ebbd474ebc09e16ac6c2c9685a6e9dd40780dac3924fc6f58b2f3d346e696266e405703d30a97c8574e5df18c87755a02e4e67b409bc5de3353d2e1f2da4134c61a26c1389dc5d906f922039e8c13a81f61b01a1de7214d4894e9e2e94e4001152606296f2e8b8c2a84348c74639ed41dca032401a916b1e1b480b191a9b25c4dacdc48399653549d86637739ebdcdba739c8e5648e8ee326e322a7a9dbd9bf36ccdf9fcd970300bcbc89dac8d977e70efd109ae3dbb9edb52f5054250f129f2b5fda86d3eccaa68329205eeaf3094be3eee17e50519df02d1159b2f9e1d9f4bd2f69c56c234105f8efba5dd1673fd44b4987289fcb4227e6336928d6f927c3bd2e0e4191879be104482f33b2e7a2970436532d69d935e7ec664c2b8f5d4a921d6a29795989e6ae362e8f76768ef561c48383beb8f95247962836ef11ad1838680f22bc98d9aa845848b4ee34326fe9d6da4b0ce5bef453458db77cf83c06e01c1776446a6d0e2611f697e07d712dcf420c28b1125cd650df608d57da040f633289623905d48eea85f0a0745d,
  0x4000000d62bbbd24dbbe8413bc482d5c39bc78749565a929b3bd23c226eac4e05ad3eb55cc23d8a1b5760880c8cb4d6bab08f0c1dfbcdbf7006646b3841100b18eec264ecbcb87b58dcdc8377287d80adb6531219ec3fc3472f3868ce7d8ed609e7158fa1b5c2d73812f28c3859419fa10c823c751958952c41744442109f22a13d2e93e52955f5bea96ccee9e0dbdc1eb3fbbeb318b6b8aedd40e0c7a8431d39b694736713fd5209b33eb62b4550254d8da717ace216bc83dca70e67dcb0df0928142d4158ca08dc39b93c03c213f48307efc5c90b45dfc705e230219547e638cf98d91ae45cb2fd849f58137f8cdc7fe758751817da6902d984dba4e9e02973aaeee589e1d0a69257735028a9fa5e60c2a0f6d4c1f0bd09ed04dcf6d011c5920d0e9a90857fd30bdca2fc9278958528dc972a78a27ac8ab47ef0b3709b8f80162cba8eb3c162000658a4f5d3a7c9660d70cbd67b5eff86ca742b73bae696eee4637e19da424ab072195d7bc58b80955b65c033298ee83b9f1374bd7571827aace6c552d8000eac8785cc8ba38dca6d76d53e6ee6b35ce57897abf0ecee64e04af4215aa312d772c3d39bccd726e568db88064a8d68852f96c7669ee37debe03f0b369c8f03f1f96cd109e24bfe55cae3c5a86e0a5e3afc520fc2ec7102a3fd449158326d7856798e814e16c6d52e5c786b3a05fc2b7dc92ca3e1f8dbcdf5da9efd473492213aa6d03eb5348533e8ac4ae81a7f217b599fc36bd59951af9081127b597bda83c6434f9de62d27f6b2ef70828ef733320972d76876ae362ed1a1339040241b0d8cec237365a1a61826e849f169590d88a7c3248e829c9313e2ab64e76c6c6cef8c13a9c57ad38f4b59fbd7ba30844a72068523e6b79caddf9cf216b8ead38fd4e29827189db8e473f4566d0ded06e815ff1bf3996f0ff359af60aebea99c4e49a642ba272f3a59bfdc5dc4efa2332ec7743001458f14dcdd8e2b9c3237cac464b3528db3976269216,
  0x800000000090dc5d8fa6649a518d6d08134d39ec964bb4fd0c28bdb68ce29622be8176dbce6ab73b8f2c8a63b1cd2b8e7457a41e49b0d5d8a6acfea4ae8267d0104386bdcf959ebdf0560132ea4bdbd1b2a5d615548aafdf056bdea86d123349c05542f1d7927c4df5488b08bc7c997997ed467cabac2c8be8a0bb387798c98c4a5a81fb1b8efdc2c575221f55a18df7c8324e452d3c77d4178897d41d4911f2d3157b2dba7c5d9867e5895002dcc5798ccfefa017928b293256eebcd41b844897456f3b3e024c737f98ca713495f0e24d6cee746726739bd96f4cac08298e9ecec6a72eb9e46f86613e10eaf685194141381bf899e5dd8545dc84b21c53a86f05dec9cf299fb8bb7a3da16add449c0eb66385532173a9dcd7ced5a28b525ba8896d6597c6c97af2cf85d8ad6e2505fdea477c1cce9b0cca46fc550b5280df28d9dc50aef9bf86f73bc95d74d7f3f74c21e70032ee16cd1dd71dc09e0dc6301b5f40a9002d713763dc54a802d4fe4e6eb270f22ab7ccc56cd6d65359270cb3a4c0aeb56b37f6655b23d577d6aeb4d7145798d05e859c2d08e4c8ee6ce50152ec1ac9dac43dbe75552e80ed462045c45f32fa7cf450afb4ed25545d06cbc0fa710773ccabd373dc6010c4f35bef72709d442e7759051997129e756e7ed20e410150348adcc70c3401d166bef7cca32218cc214b8c98fb0f02ce5527ca90d549b0603f0b79ffa690ed30a4eb8428c489205bf70e0486b66796174e66699d610d648c4a4245f3baad9aebb63bd19462b225123c3b1ba1f4ba39533aeab01b540a2e5fb225592385d164bab0e0e46913e53b5e356018ed47b1af13e36eef1a37cf64cced0e9ecc23e9ee447c8a5be550b19ac37150a9d38ba3f9c69a1cf7ba1d1f44a8b7e335a7352e32365a4e7b4b58f2710927b31f7ccec40d54b3b877b39c84d4b37e60923f66c74c6bda51b0831ace8b980c974a13c3c8020a4482381cacc35fa1f834c45a2bdc20dd9df88da9236bf3,
  0x100000000000001506538c279831f7e3518e959411008c44bb35d134768a494493816d442a1571583e536808a77a403b43955c158c7927da53d6d78f81690531437239ddda08bd19ba9e4f6ae1d5f2756a1d1d63d68d13d72242895906ea64b7aad909d683a1cc75bcc06bb0130d017c75d66d5c409b24f40dd1cd586a515bdf1951ac5e1435afed7176f25ab9c431e7d1bb2ccec091c9daf085fd5142e16acd9f51a800e721420e8242cdd4339da629edc2e51ceac2dbcde75dc113b5508d96626255973e0ad949fde58442a7c68f354d6d572a2af3a5ac13d9d8e046c5fb5040b640e486b3c8e76182d4cb9cca70d20c2c3e7e80903f65e67794f1c5caf0661a10258955458ad3093ba14d8d6845fb89f11468e6a507f6a945a0a8ba2fc0d682428f38e2273982da8f53eced6e891f2772273a10b2580f30b1d76ae3032470b26c0fb0b743984cb23d2981de3a7626cfdb7252781c5b95b6d2443c143333f009c9b2ce5b97b9fa8cb40fdb7daf682164459893cbfe90fe0039fa9acc70534a2a608289c3584c74ab8f33a1c1b254a775ce0e9730de4ef6c484affaba9002ed98f4c24504efde4871171dbf1479bfe135f58eb842f8e0ab84c356e7be3c3e132525017cfc063c7e3b1642b5ac6cc54dade5f2dda13ea9a97bec8fd179cb5898ba51b25adf0239a8bdc1f8c8d74915f62edf4afc3189893ca3a71fb513a208ae24754c7ae85602dec6de64aa46ac366cfdf959fc330daee54d234080926a0b29c77ceea160cba7ba26b9c6b68619d0a3dbf1e4fedc61acab4dac53c04b9d67eb8f336c3890e2ad0f2f67979b49f8c0c2eb8726907bd0f3c41e6aa038b2d4b5d9593a28216d33e2ffc05eb093dc4b3d2ca9d1784fbfd375eea4dee8222dd6ab9cece00188c4b3d3d276a8791570e92f5bcd3b1d24d56aa70b086d833653ac65ea35d24d1d773800187ff6e4c2ea76d7839d2781b20ae43d8b1bf4f754b687c1a288d26ac360d294f726559aa801725b819dad,
  0x2000000000000000011ec6db34241676dbb6066c7e14ac59a796ac0674b9d9ef1bc9313f87e4d6fd38199aa487321233a2f6f251ac0eed7a9361bb1593687114b7325a90a8070f503e8664661a621105eb8935dc7c36f2bcbcb75aa0e58dd06f243d015a7e2956128a4f60c6caf382dc4e8a53655e1c437dfca8169132e8c346f9565677c52cf7873acf6e45c505e3a68079a9d6e2ca9c62a3b57653af1d9f038619f283ca07f394d5aa945236fca44e413d6db5bd9f82455dca40c1c881708e3664f5f1aa396493f51c919cade5ea659876e2396e586960d84a56c9be01f8ee575912821609299e3a3d7b103cf82f0f7c38a83a3e531d1376e4c604c87846c22b6da5a591da28dce6dd301b98ed6ffa89415a09ff1ff01d0a4053ae8ed543e9a89aa0b62f48bd2a4acb670ad30fb127e0ffad25e70917c1226525c01071fcfd68b5daaec0291f2b16ef9daad2207993166f8aa5b541271f563bbea4310514400f6756a650db3b40014dc306f4ccc3183834478aba5357480c832252fd048ba049613f86adde7c969b16e8f7aba391c56d010370561a56e1aa99bc9250d183437bf922558a9e48b1c78e29d0b2db1fb471cdf38f0059e3256f5195adac1565377a1e28580b81fc299b744447163d2370f5e8b206b79cb74df68ea1c4bc84ba958c8ef593992f0a5c08d43a21f028a0b04a804155639fb9e4d67782cbf282569669b1d283cd8b6448d1cd0fce29e6ad8e783612011326e0a9d6ee8e9853460482c0fa18b1b8674b1074f19bad4c6cac830aedcbc17368e7e9ca0f67455202e8511743cbaf07ea6e7c8a92dec59877aa1f2aa2bc27b564b50b051196b5a48b823d253075b31de1ec3692d71cd95989cdee70c4152bbe8148cbd0c90b58475d95726cbc30d8d482dbe7f0044276b220e91f22959983edaf7c19248091324fe3263435bc111cfb2d52d45e2c2f3568f38476a1f23502bcc8e6405a4b8e6072134719ee9f08890d05f8bd570d315075d4413f9ec5035,
  0x40000000000000000000daf0c1457801191cc5c6720bef901080ccd0e67066b07c394884bfe9e974d8a8d9ef2a2e7608112e0e8a8d603d07d11376edfb4c307ee28aaa20914424a9149dcd4672e750628b031334053e8dbe817dd15eb6f33dc2f0a23e90b55d208e857162908d4c57510fc07c420e5befa9254aa4a28833a8e7e3516e776302c550f0ccd2e3ddb993d7a86df8d36ac21eb6421dd8e32af2ab26fc143369ab7ec8e1a12d84826ac91f4a58db4a0f4c8bf9c0b4a9e1bf8a9999cd5de6d7a394829ec13e578a5968d50f129e2d5bb41f8ad2770ce28cea02e95e1c2e33d9ea9052c395cc66a4da83352ca06df0c261775d82921a728b2292692f6f23e45a619b5cc8d2dc982cfac44fbd18464b98f1b658b680b4585bf0b8e9f465102b3222a23557de5bcb36faded81e6bdc1154e3235d563dccd20b2ae60759f23cbee928494f69c697c99b76746a82cce80b0d8d89320ec48c57afef51571d13e8d346ebdefe1e9624e151ffa5f7bee8fddd964a83f7350d16817d7b3c1b061c71944b3212bb686f2d00a7d14b01892a9531feef8402b2a24058a71c535c8ab8dc64980b09c82a22901d7cad698134508bb052a52a77fea4ef4e38ac77213c63b77e7b47c8551dcf199449b1219566d710689532941154be514b597277b98bc02c985566da1ac9025d3b6f6b116328d5cad33255ee0d08637bfb6c18bd4bc8451cb979b392aa949ec92279146a55bd7b4a2b21d69b10b5baae469d12bb5033f10cfd7406e83692ab199aeaf28842142499dfb954ec61a9edc003e4c9db6d8aac65147b399a8f950b6296abcc1d21cce81e0cd260bcf3594f5d2d1f5bd35a8b422905df0cfee39895d86f0a322b0bb572b4d59146e761ee97ab0419f58dbb66e300251f77bb8f594e81e58319553c2e00d8adc85d57c64e2f164d6912af6e463a48d1e16d247d13277597424555ca2359000c4fa6f24f6c9cb7ba6ba1144f66ed3fc4a76ee4cae71de6783e143404e6a80402ba9147,
  0x800000000000000000000000abedbdce145adf5c1b0cc384dc1c5e8c576fba6d8807e081aa7ca7bb0111cd90938c8bf83997f90b0619e2cf8fd228977a34a3a31291fd0dc029857c32c7f1e1fbea385e456824e165ecea7cffd62376fa99d14676b48ac871ce547b22e9e35c2e779c6a913870a0c56f5d187c6702fd4165d3070b6cbc3c645940944d31a9c323cb50a3e1864391d7e5d3f6c5dd13abcb6b312a61dcd59344defc3d156d22fcb7e9b54eb703b5b7b9e15c82f73a152c68c52f007f67fa026b09a83bc7dbeb40840da069c486ee716636669f1a6a9d9cc3327ca709dd5aca7956e00ce0e72f535e84ec30038f59cfa41d3056f2e0813a3eab84b03cb6b15d3c1f11cc41aaeb9d656d931804b5ac9ba8f2aba831384144d9bca05e86047dab70afc4a6809e36e36b9ca2d4beab5058d0533d4597e2a1b575710a7f0b2e5ac7f8f149048be1744bfe71d3c36592734e50941991e45a772135e027315a172935aecb6db864a8f169d7e8e4108ea1edba5c315b6cd862b2f0b17f5aaec880199c9672ca16ada0c984e1da47ff233d229e66b7f39fd8fe37700b2d3a02cc8590eb8bb2200984df95d3c073a758109a154b24ca01132dfdedaacfe4ad754059b840ab9be99aa6c81665820e3f0c3da62e46535d8bcc247178e4d0d3c7028839c8271b7960c10822e6ef9a0136f41edb1c05c162501a2797b989a44288bb1c69776d1e4aac20ac8d15ddb6d818b73670383212beb7c02e97ba08a5b098a190c949e7151ae2b72560a3f8c916b1eca18b0bfd97b96165df3bda2848d4f731fd05c766b0004be04e85595d0b9757ff817485510d2fbecb8b7791e17ba912e558460bbd6ab3a3c5812f5b32d0ba55c9f17e42a6f25f6ca025ffcd90600b246d3c3c3196170911bab7ed43827918c4af23fb89510434f8c6866481ea7522eb2ebf7c4eec8b8cfc87f80f3133d0755a910af1aea3b8fb0b7dbff5a05930aa760826b5b0c40ea9096e85b2fb8e1b33bbe2c73bae4404910]
private def annWordsPage1 : Array ℕ := #[
  0x100000000000000000000000000cd79e0497f6bcab5d2d795a3e9008ba5cf10e16a4c846cbc32f3049bb0a382fdb554d8664e89ec21da9a6bf00020cb22682e5826b5eeeb5a4f6c7b6159b6f6ea9fda685204fe4a34f90445bf2fe7779282979b5b66d9de6e959beb84568244994b761661b6dcc5fa65bb5101a8fb1c11b309943488a48bbd5e83cafe0d5741a676ca26729754517a0a39d61a030d95908f66ba56c9dcd6b296006e9442849f5044321aae208cb90986a207181808b74c8c7420eba8764c2c56ee387792b5cd7af0353519befa0553d930c7d019e263576bc1bd86408323f7163f15afeb8774667aa2254dba13483d07be242e5f5ebaa6ead53be325dbce3c7ee5e51372748488c5ee0b93caf0b8822c927863a07ad1dbdd8f8e08b0aa93bb0ad64938a3869921be2d1a4ff3b09ed11622971cee8331184235a0524c045362962307e72ea3ccf38dd9a55ad63e09aabb16a91c0874acf5ae02ef9a7d409afd3c81c9f362cba44f528aa909cf78051c476acb9a3bdd4decbab686dadd8c9f8755cba463e35810ae62a2582b52536af0738d1a78390177a2edea67315ec8d02912a9a602212a4f2439168e4065caaa57c374340050e68e09e702c6174a8fca0a19ebdc3283f94ab977cf2058be352c3cd9a3992a20e565f22f1fe50e78e123727ea9b48827ce72f7461f7951c9b08934542185348f0c71f848c6f7be06ba35d0919da4279b66ca945f2b60e56b74aa67083d0ce11b6e32e30eeb12c432b8f76e367485f6ec5e23395a35dd3cfda9c8e1962fc55c7388f49d66ae890c2a3985614b0290dbec968e8a7a8a6cafc0c7bdac230d0a4afadcbf79fc09c4052cf6a18d25b21b9e3add0a06429a13ef9e13b0b44de71cac3ce2f9fb1b05658cd1dbcd9acab64ed150409e5ef23d3264c29d159a07d45502f7b1fe509d0e241300c3b47e016260b9b350c3156b23f503c61d19917204e83d8f1df861c7e96abeb3c498995056b718f45617a44c153b13c9b3d700d1740e]
private def annWordsPages : Array (Array ℕ) := #[annWordsPage0,annWordsPage1]
private def annWords (i : ℕ) : ℕ := ((annWordsPages[i/8]?).getD #[])[i%8]?.getD 0
def ordinaryPhaseNode (i : ℕ) : ℕ := CriticalCyclicPacked.digitB 13 0xb3b26cb278cc96d579ab97f8a029cc133364832129991d52e897921b01f810d434f91424bcb383a88c36701a1797b8ccc0a3cc7fde577f4620f39e23e37e1ab72e7c1b89f29aa83220532cb2a22bbee5c419d56df01f2625c9a35e0fb49567acaf01d65b27348140485c49d5973dd53401cedc7b5e349833d181d32ab8ad9b2b12db95c9dc216151f3dc81355792a84db686bd7eef45ba81298467d939e15ab9f2709b3d934ac8fba1986e69bfb70309d00c96b472548e1c96e276f20a7fc36b4a0c488f5ec1dfabc046325ff077f8db7fb94e610473d3bfc796ba1e2276f2a659df1feea4e18675c2442892790bd1a1f5cc181406259918435f30b764ad35c05d85253c78b5af6e147b4296b6cc04c455d9a6e8eecb96288eb2274197cdad659540fd768fffdff8088ebe1d457acf5fc4ce00b66b5e513d9bc52ec4396a995a9a4f6213d4735b7201829a08b6062ee8319523c83bdf63436fe0318eb718eed056d1c6e464d7e6e92499d5694d5c70a08dc4f02cb559868d94ec7a58c44f6fedb1988c593bf335486aa110c73c9891c3e64bc58d12558a95608802ea2a9e528c1d25432b73b0377ba839636af2019a409aaee49140b15a214a763b2c0ae0fc65eac4c2698e1a9709c864694996fae5ec020b82e9450590f586117c2ecb459483c8e6d097148f9526d2841e9ca74f3be4d29d57ba9a6484f44dca44d5c8b5046e0352c47e403f53324bb30eb23e4720bbcbaa839e0638877d42aa7a3cd989d537977e34c0fc4b0c0f6b95c2e6239546210bfbc6fa6a21197d5a725e46a783e9ebea5f1b0eba7696fb8160e8a8ab152df9cbe59a3f42286a637ca788af3123066383d5f0568e44f836f55022a403f362510f7ab6eeab5ea2cd9d81a7099d95112010d2c3249e774f0425ce849b32172c97e6fb528b9d239157c7eacb92d718019f48f888a5c9a953e250d0ef56338aa478a837a5f8b88de9c4b526867001679472273175a0e3c6a01a338809b8a9a73d5197a44ad166859807abe i
def packPowers (u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x + ((packPowers u n (x*u%7723)) <<< 13)
private def phaseWords (i : ℕ) := packPowers (ordinaryPhaseNode i) 44 1
def data : Basis 7723 3861 10 449 44 9 where
  bits := 13
  lane := 48
  normalDepth := 4
  ordinaryDepth := 6
  powers := 0x1ad14d7c75ac313377c5f22cd0ce220c928ec24743d6270578702a72dfd27437d09ce238d26fa36696a6c16af0316cacffce98b13160cb2dbbed52fed0e2d13d8a18d5b6fbfcd7a9213e699a3a2fb2b410a6c32e3cffa944e6185aca5f0939b569bec600b06be3ba0350bea98015721311be6cd1374b233f890f2277cbbd5469b59fceda934b06b19ecd0917e5f0c5e40a1e6ecf53767c98d058492511c76046336709cfc9fdd9573e42e20296b69360e7c0ce1b88ef1197b08b20903185d15a8135ae359b7e7af402a1442cdbce7845c03e1b0ecc6790c41762f1d67d8c450ae9b6c186a248f1a2c70dc61170abbe4a08a9d2440f6d4f98a1812e50a722f95c99336d6f8b55aaf96e87fb134b034cd6c7e92d0828076ef49502319cc5c6bc6569b20b2356f5fc960b31b718fd4bdac70279af4686e3a99a6821c2f76193f811c6c4136f6b7ddbd6426baa60c690b0de792a95267e164df489dbc5012cad69955e48a61e7b13e19f149ad159b8aa81357a3a8034088f879f60e9b5df2cf70b1fb6fb94a51c8c4a8b2432a3ea9332011043fe54d2d56133b090b150a98ce659318e7878271f35433b82c5aab1d31c70341e0c056110fcae5bbb40663e70d718ae8894ac3fa5b77bb08194c15af6d666605b5e2d95922b45cef26e665ee55b9f95c935b3cf00b80e0c77c21781def085f755c122eff095e8e6d85ed225dc55aba6722d0325ede320c36abcaa7097a8c0fac439619fb0e6a256584cf5e706779de4a20685276fdae73183d911a4c48397068bdc5cf491d151ace7f6beed25f4a6316a414236ca3f16876e3075e52a78f120cc95bd4824402039a11a3c6a37675499ac538189d2a9a74b13e44753999e063312b7b18e7ba0955ec7ec2f47843df16b12e2eacafc90e08e3077edd3c8076613fd89315da97166a7f3dd999b8822a82242b7a573414a519efcc6374752d00280d8cacf8fb15676d2d1a5c1c82b9a49e83e7037944e7d53c9c669806b640a200900090c3448ac0b8150860eb5eaf431a5d3242b0491949e98695e1c08b9dab3a456a3e90d8e2585b3d7a58b855ab0bbe0a76bdc90ac4892a58984ec04635e38a539a62a8d307d8dda24abf6c65e8e133ce7a42846bc3ee3926e72e5d6b0b5124e6d52e4d3552c0457f97ed40269e0019724c46f8493d17ae610ccc3c112d86b80fbcceb9bd3d6a748f51775156332dbf17902879a49cd1820f95156fc8ceaac68faa2ce37596f9cb73f9a8eb880a4439d12bbc53386e23bc0a06df74f7446a6f356a04d2f33a161734454a814b262dc8891700f86c2490e5952d9e74dd4e6b52e92ba6db0618a6559b1264e6f844d14f6e6820c499103db178a80321f2a1e3dc1fe523d505f8af29c935ba1fe887ade141fb94c68920a01d06ce7158c67313553713b568a154ac126517acc316a9733e0b9149e114fb04a49ea4225937bee5d38a470bfacdb25d7ceb84fa2370d53792c20fdce4b842159296dd1fc6f4eeba05e0b9223129d8f747de3f11eb41a128272216d2b4fed004131e723368a9a89cc6ac7933b1119bc6310c0190c304719d02a4401e99c84efe936f37466b7d28072f5d00bbb5ef2ddbe00728ab16321786b73fd0618fd5807e657784ddb178f8d1edc1c51e6fd3bd9e269e65ae70556b265799816c0eae90ac5625cd28c4977b865885a75f3a7667fae03831df085e077071f7dc65ac8b0abe74d56f701bbdd770654f0e53ae4728a0a27f0d8cc5c7125e2a5425a1ce9c6f737a88680933229654604b287c8f549cce0c115107bc369220ab0bfa2c9d5cbc8aeb81265df0ec6477d0b615a90508db0ad15a1268657ec09a584f7f4f97deaf390080e4a1b166702dd7e350b896b5e91dc3d68bd33b1d4e667811414e86e3734dc9a5b5a1854466c07d43baec00727c2ce38238c1df99214bfef7d39a7cb5762d15d521a1a25e6e2088bdd90a65e607a528550d52d8d957eb400a03630d115c1559264763d7f0af4b18e9750868de14e2129010a84a3c2f6528802400206b620cb776b4e5c23ac10adbbeef3c9033664616227ef57833cb049ca318a704c60955d7009a56edf0d380beef829cbe0b2cb87467d71093b0118d78e285d09ffc5211f6376107d1ad455b97d09bbbd18aa998fb8e48c86c0c5e6af199384b3c42f0feb00249b0f76d59a615fe973310ccab398993b593321da885a72b21301db5bda73b86b2789837fe9b6be450de44a03d35d89b23e453ed51f3a8ced5bf1285524b3b90165dede2ff52901d18853493ce04e7f9fe9eda9bcc791a9bcc69293407c6dd75cc1ffaa016729a0b0c896a3e0bf2b2d9da4f0ec918b2e224f4eae84cbd860b69756c9939b868f711f18e7d52f9615056a1d21e187c2fc56c47f8578e2b857c04e50b847c6f43bda43968b02fa248280741b39c544ed623e0461cb019a85165a498548ba550a67a106ceba67808e6de719c705c964dee4f6d1d31c02a9c569ead92b3131024e4f18eb083f739286875642d0782373b4a4ef67bd2a07c4a7632817d0bf05c2febf22718844a9def75d5136811542c479bfb404b9350964466f113951d9605486516e4521ea81b75bbdcd6af63cd9a84c71f144c43d3453e898cec76cdd2e2d4fa6ca627b6d7e3f19aa16d6c8937300295f739866d479bf4ef67892eed6b8cfee96a0acbdf5b03ab2b7d32d97258d925845fa4c96922c6f57ae8bf56bbfd3f34d1dc1c784efa54b16aaf9d346a6d65fa6e33fa3cd98d2631c84571144e5f4e94839ed70a496873a71b27d6f9faecccc11ad51812c29463d161a64192f87c348bb3289f4df6e2f92b3dcaba85c7a60d9ad9184bf043803d421895d1976ea16d5f82e59d641a378e14f44343ca390a415990bafb77d4269a74cc6493b3b8ed092afac57f63d3fbbedb9bdac66912e7614203b76da8b1798eb94eeb38e086a57b8aa033e8d3ed2121016c2bba78f2684a6b317c9751495fd2d8c93d4a062ce35a70b9a2ed528023bf6197eee4ea06dc9e19744751367a921a37817324a4042287565c13ea200900081ad8832652748d708eb042b32a3da14ffd4e58d5c321916ca9a264ce54be290c2f82465ed61ed03d5134e02f06dea70241d276ccf9f4d2ccec04617b5b5f8a1c7454847d864d459aa5e240ed4461347362a2db428baf54d991b80fc00e6b53b990b87a2dd519b4ed60d386d57f2d1cfea5e9d5b66492e3cc876a2169cac84c07621eef4b0d9d1366085778af07b87231280f45eb66c8f905e4e31999f5897e6ca1183aec15d92d6c28637ea4074621495f663fc89b2f6989c434088a4b4afb34cd01f1993181a8736f55d728574a765a8f80289d2b7a3be0d505acb0fe40e2d75419a52af79e44b4eb1dfa3cd30dc2e6a4f8e93e95a0e9c7843c54665eba1b56cca0dd5f013851891f1bd0ef4ae35a20bb6e0f2751d0308b6cf49e9eec86c72c0662895d1326060cf0a46420591b2448e55456da5be710c6e765a77cc58af2aaaaa62448204a2bc4c40939389e2df50c6af9fa1c67abb66b8626b37cd38fa469f13e7eebe7ad9abed59a9b71c9c43e5391832dafe4da045145b1e42ab8fcafce602202d23d1fab0e8feb0389631487aa06d21e7cb3ba6a52ea4b31c7c421b8f494f6ce5b3b1db191db73cd3b9ec9ecc48a5bea525b4c0ccdc0b06751dd099b158b54fe97f83c6ae05f6b9bb9ca051517aaf21754505e79d7208d0b17cb075a4126c106d770bfb64da7bd34770358b3bcb274cf7335a4fb84e81b4b6cfcac774d8d32aca246c51397974e2f882a4d8e775dd2dcbe6ac226d8741a8a5b80a4b02c65695c129f0cbe1f095d6e9f27d37d9a9168105cb5f571cb57755a80b2fc10e00f142a7d3723f19cd05b8ab9675906883b753c1f78f28e40ad974eaeb935b7c7bc8de2f924ece6b045f2dbd41deeed39353312d810e194f4693a88368aefab5e63ae1762eb5adfbf4f9269e108cde58bf2404bf4f5e6ec7a10b814d465d08ce8debd864f162a99ca35e37cc07e13a75564dc0e18f299c9057f765c207888207986865560732901082925d1a4f8a5524002010df29d2a8dd2e19fd7f9969587c034e8e23a6fb647644489ec43338618a03f0b860fa64e71bb5dac3d380bc1b78b95906587ba8cd4f771c9a918045303da871d115ba135294d668b4d9024b0d849576992be24a29153450c6e03f0038bbef5b468a05da13e6d3b5834c3896e6bbc4352890e57a074f365dff07ccf582f3051d80f0c0d63665379f755dc4911ee1c8884a3d010ce2741ea87ca25ea239ce16f36ea493cd984ebd04a18df8ad5677cc75b829e8b1096d67f93cb90ca929666ea742a83b4a4323f1cd084fb473313879df41aaa26597b3e7db3500ba1433a3888939509bfc18ebd1daf5276e6f78186ae1e41e26cf5683a71e10f14283823c6d4c1c8ac5b6a4e054cc7c32ebda5d61772aed9a119d47400d260bb36483061b1cb019829a77f2d2a91cd88d9081646c820d9ca55b4b43323f1b9d94bb3400abc8c7dc6d1874810a813ef90eafde95da93b1a0976defad4f4e756c9acdf25cdb416999088d0ee604c2be15ea6276e8e507eebb4cb11774529141512b3aaae3f20a3780880a5798b92e0d5cf48365888ca07d1b40eed84b1599c0707d01a0e50e340cb782655d617a6a9f308dc38b2ae9853e19e4709d6d02f1c5aac19d44a01e6c19d38e6d1df6edab817cbd0f5c68108ee07f5e4e00e5220495e1f42899adf177a8d5a41889bafe242ef6b78ff1fe12729ae7142797ceebb0d1b65ddd75c5cf1695f4c8cfd91a22eb0de2b7be20a93639dd4a0988ee2048988db954a9685a73aab8e5dfb5c79973e28375b02d3ba696a5efc3aee97222ce1ef01beb5e77cf9a43803c1452121d78dc6f4113a7117ec3da20edc5da853404bad5d39699c5df1160f300d800ca0fdf7c20d7c98c9160d1ad1f38764b60430da40c26bf20d2a0c256882f2d6133ca9d530bdaf969592320f5efc9010291ed8c616dbf0c3c3b9e9450d54f04b9b15c5284714c55451f1b0da4a5cdb5b763c2dc641055ba5a89362081e43752b4c91cdea4202be78133e0b291754800726a74318786267c8bde5a19c358b48c9ede33dcc69fab11b85d08a94c8844ddf83cb67325f86f08b79faf0318b0295ed708b52f711eb0b5489ab14c0f629177eba924d42c85d4af095dd3ada4cb98281f073a8a08f622caa28fc00e01b9eccda28174a23313f85ed30e244f9fa0ed484172bdc924082868d7ef3d063bc147603c30358d985c88525b1a32e82d75ca2fd02ac3311247a83c710c6fdccb75bc62f599d8e330f02ba8619b5d2933ef1d13879774b75f021b9018c322bf5d42d5b9948ed0ae18fc734213929bcc46937b7a6a8a6d7489a97c4b4ecefa4ce8e20423542339a63820581ccd83b91ef09ab0ee4788c26e8ab4bfdbff0fa8348f1b50331ab1315338061cada96a7c13843f29c65edc392565ff4982ecd920c10e1583f6602de6ac767d64770da7ca590c0a8ab763ba7aee150451dfbcf18b8ecb6753c9473e1d2040bd90a8c3a0a76749c234dd65d9991d27698e0ae885a87895db568392225259f65281b15bf7e50c5691fa44cf2c0986234c5017f2ebdc8d0b2a8d859f1fd6d0ae49a09826af79d744fd1f46d03bb06ab5667010cee41239438d0328387a40e6fb4a69a12361cc95b67e90708064d6e0bfbc6254b7b5a8f9db30feaf2917735f1aee8a5f0201ed0e79458d1fc0f2c78d4881240e6db9e83da83f49f56906044346d580c1560135decbece12c83988a2e3cc134660c7b03abe683bb6de1f5c963d12f4e76adc247aa423dfccf9fb23b0f644355435522cf569ceaa6ae7b93ac68310748dd11877ada1a70cc2b6d8f5c8128c7bc06e436e5442121ca8f014f24848a187adb3f24645e46eec2bd4585494d01290d37a3bc6d7788023cc0360030a11a9d96da2ca8a35825558b727573c290c3690308be68a96f849583df614cc1d82380baf609567398c83d70a1e3eaa464c2d8598d130e1d881a543462692e2ffb6c72f153118bab6ee0b19e7713a869dabe6579556cb3f24d0f74790dd4348647197d16ab6e6b4732ae795d52001c98ba54d66c879f04cb2c7eab39d631c82c54458979bf4bb6c6e5d2707211377866f05bd0c6cb65d6053435512644e89ed81dfb61c3d81dc766a88da3d82ba6aa6fc743ab9678d3df985ef2b5a7cb872511ce29d45ad8b22ff42aa3806e6492ec4a5d0a614c46c77695b4fcd1b3376f5146b6c64902083776e59a3f8ec30fedffbbed6091f881d4911e7cba0b52226bf40aa1b6883a075006c310a6f4b17daa1cea1a90bc3c0ae28d4c53763d70523f1c67b13c7835c6e40621b2b725a8782de523b40d595c562fcc34e165cfbacf8e7aa0b89681ee036ab49cd48f3a1a55176df299678e081607336093c3e81eac3b91e20359b89ddf7c7befda8263c12bfcc633950471aa95cbdf5e435cb2e3606d9798e16692dedd5ebb0907b04385067ba6abee726dd9ea06d95e67d6402e9aad23e6f67e43cfb8b234bb62e3b224cf2ce2b89d3c8551392a21d2a9d9d2434bc5f9eb4bc375bbc2ca0c3e9bf325731022b988858084e4daee2b0c99b855a47e821d95fe7ed8d222aa373cc94f3aca2ab567c7f44a1c41eda326f453797b3f47d049ff9bfaac682d63f3b9048e506a94ca0e1cad731ddd968598d87321a821791c201935b82fc1d79c769cefbb9414b4731c631dc0dcac5277c08064a2e5a56347f03cb1e315ca49039b32222c9be3686e09e52a1f6a9fa3da55804c0daefb1a1d4cde2212dd883d18190f707077af8f507c23ace9decbd39d8d4591e30556cd8bb9c1161413b0d45f6e32bb25e1ad67c18f9470972991d237409c608b0de4e2ead88fb87fcdda0c51b81c59c6484872a3c0177321045b1eb30a2cc2262aa5b7fda9332753404a06f6063005a18a1dd01a8d800c0a19c4b5b6127c4616f2e40adc9d5cf0a430253ec20259aa5090e7350669b2f07060b20344d6559ce44f5046a878fa8aed3f5a50a8c3c38762069147a984cb80ae609bbc45aea692f8daebe792746f9793f083a1fb95aed11a9417a015a0fd965914b735aa62e746d052ca38b3c7557df153c43b96cd3f416b94721ccd7c720b114ba7db8d13d7b90d748d068b968df9bc16e51bba2d75814c1bf884313844f6f1862c70c8c587ce1f453d04ab5e71ec2c61d4ece6e47d6334f60ced9aff19447382ea56b449d4724aa8e00c82b35b87d740b593fbb92ddfef1343097d615351a6265994820ddc4f5eca292fc3e4def9f775565320715eab465a7ad40fed1a52a86da20e81d401a1aea9b966e13f0e86fbc6013afab82aa5321e78eab8ca2ac20990088d71b901886ca278ef9b28b2a7f7ff7397fea1ef0d1a2d828f286e96fff0e3b66c30602b35ce0d997eed35da129e9428ff22d1cc231f2b6cc5c0ff93fdffd6669c7b8376beb5a7e5654ea65d7d5a44c2a52747067805dad6b8c17ae98a903a8ebf079230955f34856c3f9ecb7f0a394afbf79ef741a145caaba632956ec146bcdcd8ac896969a2f3d5a8cee2ae274f215088ea8874a2eb5a0fd2e26882250e1e58f806830fa428b9d14f06ae43f56ec939188db6bb2631bba3a1750eb5ba218951d11f551d8a34b8b9d7225d9a1a537190798619bc237b0e737a115369b1f702faf4e7999de4cabffc04f281a45d314ec7a02339535627edb25e470806421debf075e71d2e8c2966d93bb976f8c49c188ad49847f1ed3759de5c7a1950168015ad232aee15386b2424bb7ac9cd4a87da2f356bd56013036b09bedf34209e7cf1a78b71fe432716586db76a0fb870b794f3deb25f6e964d48a5eda86b8d958504e86fa8c4a29f78fde785d94db016606a6474827fe8ed22c37938b8d355c31ff37683146e0716353a2f5d92f756172bea2568214d874dd98a30b6aeefcbc9c5ba9281bd818c0160d7c77406a3600300a393eb837cd9b184cb4a61c21faefee79aa9c4d2559663096439cd419a6cb0cbf82c80c21f9cb590f4be91a293424ad890c09b7c4e139fee7da415927e73caab9826c1cf819e19c1ded83343e46c2066d120e0f3cae7e03ea505e8054a13743a7fafa1792a18dcae4f254dacf1d504fb54e1f8b0af6d1144ec6536f531487ac41692141519048af2e29f6d9ae52accc6f5b8558b3ae2df5306fe210888a226d25d8b1c304eb1f30f254f412a5ee52aeb18752498c417b0bd3c192c16636e6e563fc58e04f35eab3aaa19d54c9d4b6cee27f0238d8afafd77f0b9aca30254c5529f8e9fa255a2fcc1b9dc6913b7c65b2d62d3a368915b52eed788bc5435aa3eaa04c7caf47500686ba2e35d624fc3a109ef804ebe35571e502eca1c0df288cdd26402235c13bf620487e58c216a2c3146af62631cf0f04e3ee33277600c5563a638e6104c180acd72195e9a3d21852ca72c5c5d18b473013cce825d5929aff7d7b857bd0f90632bd95a6e5cfbc6d848e539308b1de0699e01710d70efdeb2d7c5e1c0f0abaf865fe8b6affb84cd2f0bba8e166355b991665cc65827157d1a5f5a5181f5c4cb975e0285f654eddbd5dd5d69bcc9440dbf5687c5cedbb777a17489072ec21f60e81423aa2e7453c18d650bed11d1ea7b306dd0d51e6e675d43ad323262455ec7d181a80b3cceea538fbe769463b458a7038c51534e9719245461b52d6466da7345eb233282bd8fd94fee93783c9bb306ce45be9fec1c7790d0a9900ecd195e62dd3c52ea58c4ef63616288f8db22b160b1fc7b464b7b3b76765405a00510c7caa4e4d1c2e6592e660673164a13d4425e9b92a4c062166f99a116c8144012001
  colors := CriticalCyclicPacked.digitB 13 0x3dd1ea0f2c7843b91d80e9c73c3951c60e0c6f43711b40d7c6ac34d1a20cec6643291900c5c61c30517e0bcc5d42e116c8b4058e2be15a8ab054629a1488a204fe27613689904b6252124890046e22e112887042620a10087e03de1e60ee87503961c20dc86c034e19e0ca863030617a0b885a02be1560a68510276132094848022e10e08283f01e60eb07103641a00c705f02d41580a304d024411007f03b01b40c805b029012408003701700940380130050005e1af0477dbbc9dd2ee076bbb39d8aebc759baa9d42e98747ba19cfae74735b98dcb4e5172438fdc6ce2e712b871c26e0a700b7e1bdede66eeb751b96dc46ddb6c9b54da16cc363db0cd7d6ba35adac4d596a8351da7cd35696348da34d1168433fd9ecced672336d9a4cc966032dd95cca564e324d914c8163c31bd8ccc5d62a312d884c39618309d83cc15606300d7f4bf15f42f817aebce5e2aef1766baa5d0ae6171eb865beadd16d6b625acad4168eb3e59aacb1646b1a588ac215feaf6576ab915b6ad2564ab0156eaaf553aa7952aa8c541a9ed4e4a69530295d49ca4551e28cd454a2150ca8414109ff4fb27b53c89db4e927253809b74d726953389934c526052f096f4b325752a894b4a124e526092848fa45921a90447da3c91d28e046ba33918a8bc459a2a9142898447a2190fa874435a1890b2850423a0f906a82c411a0690228083ff9fd8fda7e43ed9f48f927c03db9ebcf4c79d3ca1e2cf047793b81d9cebc7553a61d0ce747313941c7ce2c70d3821becde66ea3709b60d9e6c635e9ad0d566a234c9a40d0e67e33a99b0cc665a3289920c7e6363169890c366133051804bf05ef2f31774ba85cb2e116e4b605a72cf1658b1a5842bd95c8ad25602ab9538a8a53c29994a8a4251828794189fa4f427593889b24d026392f896a4ac251926892248823f91d88da46422d914889244021b90b884a41c20990288023f81f78f99c20c22542a9413cc9cc4011b44d9269d31d98a8a943d118a88d43709e5
  normals := normalWords
  ordinaryPhases := phaseWords
  ordinaryLeft := fun _ => 0
  annihilator := annWords
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
private def basisPrepAt (index : ℕ) : Prop := data.ordinaryWide index=encode data.radix 440 (data.scalarRow 0 index)
private theorem basisPrepFrom0 : RowRange basisPrepAt 0 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom12 : RowRange basisPrepAt 12 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom24 : RowRange basisPrepAt 24 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom36 : RowRange basisPrepAt 36 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom48 : RowRange basisPrepAt 48 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom60 : RowRange basisPrepAt 60 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom72 : RowRange basisPrepAt 72 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom84 : RowRange basisPrepAt 84 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom96 : RowRange basisPrepAt 96 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom108 : RowRange basisPrepAt 108 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom120 : RowRange basisPrepAt 120 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom132 : RowRange basisPrepAt 132 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom144 : RowRange basisPrepAt 144 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom156 : RowRange basisPrepAt 156 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom168 : RowRange basisPrepAt 168 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom180 : RowRange basisPrepAt 180 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom192 : RowRange basisPrepAt 192 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom204 : RowRange basisPrepAt 204 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom216 : RowRange basisPrepAt 216 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom228 : RowRange basisPrepAt 228 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom240 : RowRange basisPrepAt 240 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom252 : RowRange basisPrepAt 252 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom264 : RowRange basisPrepAt 264 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom276 : RowRange basisPrepAt 276 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom288 : RowRange basisPrepAt 288 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom300 : RowRange basisPrepAt 300 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom312 : RowRange basisPrepAt 312 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom324 : RowRange basisPrepAt 324 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom336 : RowRange basisPrepAt 336 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom348 : RowRange basisPrepAt 348 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom360 : RowRange basisPrepAt 360 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom372 : RowRange basisPrepAt 372 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom384 : RowRange basisPrepAt 384 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom396 : RowRange basisPrepAt 396 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom408 : RowRange basisPrepAt 408 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom420 : RowRange basisPrepAt 420 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom432 : RowRange basisPrepAt 432 12 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisPrepFrom444 : RowRange basisPrepAt 444 5 := by
  unfold RowRange basisPrepAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem basisPrep (i : Fin 449) : data.ordinaryWide i.val=encode data.radix 440 (data.scalarRow 0 i.val) := by
  simpa only [basisPrepAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom0 basisPrepFrom12) (rowRange_append basisPrepFrom24 basisPrepFrom36)) (rowRange_append (rowRange_append basisPrepFrom48 basisPrepFrom60) (rowRange_append basisPrepFrom72 basisPrepFrom84))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom96 basisPrepFrom108) (rowRange_append basisPrepFrom120 basisPrepFrom132)) (rowRange_append (rowRange_append basisPrepFrom144 basisPrepFrom156) (rowRange_append basisPrepFrom168 basisPrepFrom180)))) (rowRange_append (rowRange_append (rowRange_append (rowRange_append basisPrepFrom192 basisPrepFrom204) (rowRange_append basisPrepFrom216 basisPrepFrom228)) (rowRange_append (rowRange_append basisPrepFrom240 basisPrepFrom252) (rowRange_append basisPrepFrom264 basisPrepFrom276))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom288 basisPrepFrom300) (rowRange_append basisPrepFrom312 basisPrepFrom324)) (rowRange_append (rowRange_append basisPrepFrom336 basisPrepFrom348) (rowRange_append basisPrepFrom360 basisPrepFrom372))))) (rowRange_append (rowRange_append (rowRange_append basisPrepFrom384 basisPrepFrom396) (rowRange_append basisPrepFrom408 basisPrepFrom420)) (rowRange_append basisPrepFrom432 basisPrepFrom444))) i)
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
private def basisKillAt (index : ℕ) : Prop := rowOK data.radix 7723 449 440 (data.digit (data.annihilator index)) data.ordinaryWide (fun _ => 0)=true
private theorem basisKillFrom0 : RowRange basisKillAt 0 2 := by
  unfold RowRange basisKillAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisKillFrom2 : RowRange basisKillAt 2 2 := by
  unfold RowRange basisKillAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisKillFrom4 : RowRange basisKillAt 4 2 := by
  unfold RowRange basisKillAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisKillFrom6 : RowRange basisKillAt 6 2 := by
  unfold RowRange basisKillAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem basisKillFrom8 : RowRange basisKillAt 8 1 := by
  unfold RowRange basisKillAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem basisKill (i : Fin 9) : rowOK data.radix 7723 449 440 (data.digit (data.annihilator i.val)) data.ordinaryWide (fun _ => 0)=true := by
  simpa only [basisKillAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append basisKillFrom0 basisKillFrom2) (rowRange_append basisKillFrom4 basisKillFrom6)) basisKillFrom8) i)
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
local instance : Fact (Nat.Prime 7723) := ⟨by norm_num⟩
private def successiveAt (index : ℕ) : Prop := (data.digit data.powers (index+1) : ZMod 7723)=(data.digit data.powers index : ZMod 7723)*9 ∧ (data.digit data.powers (index+1) : ZMod 7723)≠1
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
private theorem successiveFrom3840 : RowRange successiveAt 3840 20 := by
  unfold RowRange successiveAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem successive (i : Fin 3860) : (data.digit data.powers (i.val+1) : ZMod 7723)=(data.digit data.powers i.val : ZMod 7723)*9 ∧ (data.digit data.powers (i.val+1) : ZMod 7723)≠1 := by
  simpa only [successiveAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append successiveFrom0 successiveFrom192) (rowRange_append successiveFrom384 successiveFrom576)) (rowRange_append (rowRange_append successiveFrom768 successiveFrom960) (rowRange_append successiveFrom1152 successiveFrom1344))) (rowRange_append (rowRange_append (rowRange_append successiveFrom1536 successiveFrom1728) (rowRange_append successiveFrom1920 successiveFrom2112)) (rowRange_append (rowRange_append successiveFrom2304 successiveFrom2496) (rowRange_append successiveFrom2688 successiveFrom2880)))) (rowRange_append (rowRange_append (rowRange_append successiveFrom3072 successiveFrom3264) (rowRange_append successiveFrom3456 successiveFrom3648)) successiveFrom3840)) i)
private theorem rootChecks :
    (∀ i : Fin 3861, (data.digit data.powers i.val : ZMod 7723)=(9 : ZMod 7723)^i.val) ∧
      IsPrimitiveRoot (9 : ZMod 7723) 3861 :=
  CriticalSixthNumeric.Power.of_steps (9 : ZMod 7723) (by decide : 0<3861)
    (fun i => (data.digit data.powers i : ZMod 7723)) (by decide +kernel) (by decide +kernel) successive
theorem lookup : ∀ i : Fin 3861, (data.digit data.powers i.val : ZMod 7723)=(9 : ZMod 7723)^i.val := rootChecks.1
theorem primitive : IsPrimitiveRoot (9 : ZMod 7723) 3861 := rootChecks.2
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
local instance : Fact (Nat.Prime 7723) := ⟨by norm_num⟩
private def topCoeffWordsPage0 : Array ℕ := #[
  0x888b2722c9c722fbf7ee67e44fef048785783abb71c335cb6c4472e0250426c63e8e456e85b2ee64bbbdddfbe1788284d453f9e320a60e999c0b278c95849fcce1d9503e621dad80621e0e6e02ca0f63309b4083e37361e5d9db1e14202523f06e01faa95dab228ccf523fc5dab5f4656918d91810ebad74aad7d943b359980e13dd77ca7f1caf84c25c60134e6ab314ff2cef66d433fe14f87f241808e4817034c1dbfc5de4d501774972c64ae3757687aeaf2dc83009b683c08d0f0b2823e325193de1c3e2ca9a84c48b12827edb08163729b9e068a19e5e921b2e7f0209f414ea7abe41109bc1c6a72109cec7979cd19ac43d403745b75698bc0420c9b7d709867270ca2e509c97970e935d7354219906a76e21479d01c59fac573913a99cc36a1cf89b8c826814dade01c5c2ef81beb8b55154628102a9c6b83242a34e77b0851a25cc22acb750fddba4892ef575e965b80b5388fb127a6559c5b9229c571dc470f6e961f1e3fd94b4c19a44e6e2771e61e18f3267d8b0df8b20a34c6d0d3fc8a3467d4e1d14e2c42246f361063f010b39e1e956259935f029035e01e8aae1f41def408dbb5b0ee2264f22a3d751b8847140ada61fa8e82d03e942fad75af391acbb50dacd8524265c1460d1e48b15974b5e628340f6f5bd44f88dad595adc6d6e974c7bba7a2c03cc78d55311ccb3b11d740122eabe15fbcc4d26b2036779f60a38bd0f845c62c24159f4f1929589134cb5a32d91e12640a7c9d02d9e243274c5929dd7294d4c6fc28edfb45d65da6fab9d528e0f9e3965abd750f41d72c7cc3217d054975a88039f438916f28aa90fad025a44ed30cd1f95a9e06fb2d2e4bb2d022065363508c78818fe5071ae474d8e9513457ec664e9f393be1b52df9db18eb2cb486ad7f80789499a87189476769712288f78799a1c11a8b6c688dd73670a8e88441934e5cc6d85bcdc473aa0c8b87aadab3d720a65af1509c14c5cf7b0302f9d9dbb878d047c,
  0xb8eb79b61f8a5eca5e2d8b8058b55abd54064672d3dc93566b34b4b6ee994581eb1a65ff61f50acebc3714331ecc8d712f1121892c3cca9816dde837a5be7b9af79d7d11578276735d530f53021d5cd00217be7dd97622fe4e83cc4232678a9dbd87acb295899162e4bd8e11308db9bbda04d3a3a724787f72027f1bd984780a2e9c8af2bd505859644b2c25da437f85639682a8db7991c9673c8d2a1ce5a39beecc20f7173e88ef4d6f9b26d7a4bc7d278e132deab481feac6782b6c8c2265e8305569ca5d37ac819a66f3a1c7df5a864406429fbda2e3ba6380633ed3d5f1793c31facf2f680cbeca553ed16c9f1ad9b7f26a3b201154fd8cfe8499fdef2c000489a3c76cd7da23fbfb2fb9faf23fc92bc898538d03b88bc16428013f681cf1c52cfaee097928ad31240287df75bf76e732733bee6f5153cf4ab54e7609131c53626779200f3890d237afc4b69e33827e802bed4a5ce8544443afb128ea42efdda073c7ef63c6c0b70af9601d184490ea4e32becaacc13e9a2dab04bf222870ad2164825ecd9bdc5d1d4a53c3703131343141ae208edef20e0d7af70a0e6dfb20845304242bd9843b71ce8cf39fae15ce16f84faae779056eea8b5312699dc0cc618c60ec2e058539615b0f5bc7472f1ddd486e41416b59575826a992e0035a371a36a7708c55c61e7a473ccb905b177e3447cb6db07ab33b83048ad7efb102afd08e6473994600b4dc6f84ba92d54870a02cd6f4ce3862884449afdb8e57983649eb6752730679c0ef1364524caee491c093b14a924eb2c9e99bd6fbd8b69ad54e13e35f648ba51d9d4abc54c0715d1e9cc74143e82575b1e2251b3ab32fc15403dca94908ba1a2f134094d91f875642f2bb884d62d4c6a1a6877f944eacfcd5cf4229969a5197627ab27525292fe338f057b93858d34fad909add1d498bbea4ec31c84bc0036a06e0bf893589ae540322adb6038b37cdf93c0420bd3014694b94abb173f0a23526e2e,
  0x55d8aa4f06afe5f9332978ca141b8c4cecd0bddd2466fd35701fa6669f25c70982adb0528639eb86cdb2971bba3d4ee47147e2fb8df5c6473f7a3b0577788632c7ba740b04b4c9d31b3af8ad92d27c538cb4202bdaa0393f316c9d6b8b4fb63a49eaafd2a69fabd34cd046a89a735ee9dda9e3b97b65317324c85340522228cc6c59bf3a4cf87b5ff1ae86cae6b35d59e587a036aa2aadf63d337b649950e7bba22251ffa80c232177160eb38db171995e1825d48e70c6b682f9c30f503958b08cf8727dfe6234715c3906e8277dd652626bb64aaa7055f7675b8c042d6c54feb8a7bfbde297bc1f150a761c94f2713a8d07a458ab3a215d7a48e051b3deb8cce2937a465fc4eb8a43722d480130be25439006d9572e573a7b4bf43065876e5af41a75373da23a99330ee294dc06992f015104be650ca24e2fc8adeb1a4f685e907862368dc250afccc0cb1ac0f2734bc632ae155d40daed2d12d1f36752115ded834f87b618eb35c5155db7b42704ce35256ecfe7677a90da02d552f3421f5e2821db19e9576c08c689c62935b1f7cf1558e1acdf18db1e6b83c36e4362ae60a5651da03eb48e66d56e3043b1d186ab4ad63a89e59d255b9d0a2fea3a8a9abf9d7f619631d42a204269ca089a965fb8fb805bfc1121a77112c74a6b086f51d51827b07c28b9ad05afdc6b6f9cbd97d3d8a285462b77e27e11122e85bef924a3df5c989eb042225248590860dea78964f21b62cb2c89692252761e77ebd388944498b398137af32cec0cb3fd19b2fd4091390fd0b0349f5f51c12995dd52c16db958c5503e8f6aa8f32b8c0f434a5e314b3942daea4af1101394a1ce850b3fee71f8aa644dd3c3ebc83c203003ab5caad7fb80520e12c5971ca345a93c1f142dd75530881deb5e086f0d9f0d735e227af4364f5c927434df50cd563e9e15600b86c62ae4c8c9f4a68f69f27a39946118734aaf82a2fe4759e7b1f8a51ddd4a9e1415ec4df3d43bcaee81e2,
  0xa7788a9f3caf9931f1f79aa14bcda80e3486b24e96bb772f37896343ac8533c3b367c19a302313df34a6c51b7400abb2f51ca52a9b6635996c1cbb717110b688d0ad918f210c72c97570220cb744c533bf2240f8610cb4a4b80028b11a8b2af186c4daa0287d575691a0f00e896a4c0355c1e9809d1cd1666abf20f2abace50012045f3b24f12c1ab0a77011b86ce1b994efa7eb6d289ae8e8915743324955db53c9b21d309ecaa65fde905ac7cfcd79b94c6d2b8ef031ab779b6ef3a881dad610b29ac7634ddcff027dabdc0c91154fc44a74d79dc72ad5036e4249aded88d04cdc4cd3824f2c70050d0fe443d0e7735ae8410743c440be9e30b45a7be8efe8bfbace301cd4a86a33a71dbf293ddfa0be70263502e72a888750a062b321b049f51119b4249a46503b66a9e66de3178ab0678219db6fa77fa467340a3e2a1d0d73c81763906df896b4abc83a6863be1541ecab36f0c1df07c2975ca416c00b89d69d0855df934aeeabba50129aaf5c9a5cefa8f91c4276f41ee498658b8a9b00a4184b8445bf91a667501e2cbe1819e17cb4c2260a42c5cc203d52f73b723a5568d88bf3b2c616b38428ef0891cc58c9aed663bab0ecdd86453d96639664247b7c68df32ab9155c254fcd61f2764f6afb6e3d0c5b56468126dd4cb0c26f2b7475a451f8205a172b55fb65ce9e47ce2936111a7604ed3df2ed9c166bd5f7e08cdca7d9a37123ad8f556d65e8cd29bdb18722b2941e26f85a0f0866ff241026d16539721bf16caa80660c43829aa7a51c6e6d8bbeea4187552a6b6408b1c5497f3d53073e7c1b09457dc82c374aac15ad58082b6c9c2e1c49caa40656d101f89d3b9050e0b74003a2f0df94e6e95c22668d6a63208290a55bab814cfd572c258cbc0030604a460d9332f42a5d144b217341dcdba1610309679eddb75fa65c743bfc4e467694c799bb1b84db91bb03139685c91c0f593a73a7448f57debc7ccb685f13afed2c6282e5d334379,
  0x107a0010a925541829fd7e729b43eae36d05988ad41f8a48506a1342e2e963dcd615bd602e0c3ac0756b86eab9ec7693cb40a6908cb3caa02a9caaceb3fac5e89ac958f423861b40c5c10a8e8b87debd37a8ced56c1c1c2ead6c4e1fce2ece757a84746afaa9a8e322abcb146cd9fed637995a1a72399928d5a92542bdd54f02ad20343f308ad20b2942c7b12335f4eb262c8709aaf97e65ea84f1f44cdcb0cc0f7df620bc6312876d27c8c9d0bc1efade52dc81b28965d9c562486f5062526ea134171e13dc5c1f2171f8e3af017146130cf72f7e5c3a8427b6ea57a689b8c47a2f2000892e7ec4baffbee3f9a01ee48409de29e52ddfae5df742537378f6d9d5141022dc5c15deb3b14d7fe9ea4b5924dc5cb2b8885198cc10b2021436676d162914d4ca0a0399c217f24a9eeb9def88c007bc8ae7f0a38594d814a61ccebb66299cb9be208109315a78c11809f6ce59ff5db9a98f06fb53d2022ca2baf6a8e854518406bdbeb13d4ada3bf01429eddb994d3a3111e501c61d86e1dd46df5ae6d6c66f090927732377b4c712caf7193fe2ecc7bcad32219bf446af7b09557de974d1391affa0a65612d7e7e63175dfa761c594172240113173596dd87bda4b02693626173bbe0c725dd5b5ad66faa18acada7b90218e5607008ef756b0248b494cdb16b24fbd2560cc3dc4b6628305a179dbb1739edae404d6d30bcb49d972a7b98a6de406b38379436d886e320c611fe4bc7c52320c46776c9a6d80e2359819fdc40bf6675966804835af13809a808486a2469d4303a63c1d89b4922750571ac2a35288e9fc01849e369052b7d0f26646a9bed67213b1b3546b4ed5ee94f10ada12a2827c71102772cdb1679dee524afe4617dda05a49a1c724f83d3f80d4bc1e8e16b9e9e887898e353784a0d4891bad8764de4d541d88a821d0952ef3b0073724d2b2f9acc9e70049cd40827ec88ec2a50419bfd3f044bf7e8035872c0c6093e5a6d855f2ae2e9c58,
  0x1fb95e98e169a3a729b8675ccd2640d618fb2c299c587e8b5c6b758b86d72768b6ebee4612ae754cc36918fd2fa07ff1be54fc2553f00cdbee0f3d74cb5f86359a4055734baf0deb74920101c7403a58481ad0d74b408f29d85b8c8ea59e28e6a3797107d58c4c8c5983d825c0db8267ac119a0c08eadbc7ecb9228d0d4b119739efa3468747a74ce07e13626f532098f65a41b50a1927e2519722d28d468469566d871ff467239b4bcd8501df392fb20570aafd69bf3aa039ef2d98196a330e8a795ee79c6bc954222f066114225d389e64274f626fe371154040648673a04c88bb2a4eb95ef0f547b2dae03c540c7f8a3d02875db54f3fa2ca3afcafba9c5e048a527a4d214590a358add320022d36f1c278055e79929779d7fad5f9989780b9e23705e48a13e03b33b702127e935dd806a5f68cdbd0dead8e88033e59e41724c4834ed0784c04da97b955709979d8a10c0068c64b5914d01614b05b58d9dd3e2c2e8408a88eaf6ebeb38031c21bb393cc43693e25fffb34d699aa81b58f9c6327590852ad168b2b10baecdad8e0f07b54a9c3ad45f7fe9f47d1f29598b3b12f9a354c987ac17f901241e33bc6846859a270e1704bbf698050192d11b15c41e6548de99d2a46a6b781624282ddd41ddb78c322d4550d82a97a3c512e25a596477e912fdda40e277e1c1d825be023859470129607d7b3c412d0bfa629681484e0db34d31b95c15944fa667582765cb51169ab1007c47854544a89acf8d038226b83539a3e014bba4d9a10adbe47377fed23034ef0f63a57d1694e8b870bbfa71d5e240c1ab9e92b021df8dd2bab971b330859ee8479c92c929eeacda261457868827780904f29ff482c336c0c33a55ad6f8fd4407a2623b2d011a359620f8cfae937e26bb17649a93f2db2b9ac98d1e76e4ee4c398b22a8de9c9b8fbff25710dcdfab031c2355b92cb19519cab023f627dfb8ada5893ebe5e883cba3892c2947721e6b1669aa3a13424c2,
  0xe1390b29b0823beb6ad4d1797ee60eae9d9ef77dbe3e7d1d790d69d18d3bf1aac295845b42f1e58bbc46a95aa477b798f11afdb12f8e0be6f7dfae10adc5049206916da09d079cf15104ae1df3660aa9c99a5205a8e8d277bf3cdb97340720e25b8cc51b97bacd404c3ac370ebc59522d76361c2a73c2b7f1e424ad3581db1686392957d4102f13687b49916d5ca1e3f4645061e872084d9acb1a6c111f446f1de36d90c723ed44ed1ab5bc689568659933557b767dc7cb2cf6abcd3810a2ed7529d9d713aa430c4098e1ddcb8be17e4538eb2521000e6734c6b7b648f39645c8e7466268baeb8eb164a825a159dde4f78fca3399995b7b0786aae88be65e143ae7d2e86a41a400dbb530c1b4a4b876e04d13bea69aed3d5851a8e80a5d12fa35d00a9275d2680e460f4ce4316331dd7c485965f586e2f0a8050baae7cff15bb8bd53bedafa2a8506674eb92bb86e424f526763095665999073b96a17a03ae9934572baa49b5f180997044866a7f81b2efb99bc2e2e1d1769768cc0aee012366eed0d1893525319276adddbdaa6831d52613d4247e38c0d35b83e03999cfcb2033609ce6e03e8ed15974552c7484ecf1d328a315462b554e9145b65a82931c7e73850460a6d752318b86b5d87ef903811b6447eb47a9eb0ad208e251a542cad8dbb634ea6c96bc842a30cc31e9d219d379ad020d7777a1a136f81659d8f281bcdedc5fbc470ee910056cbce614c9d2862ac62924d60ee6c8918e3966233396636f3b89f87edfb862e152b11f16534ddbaa3ed3473e906e7292deb618a4cb98d93bc86332a680fe72506962cc5fda70386d3c3497a2158e82dde809d917cff5e8074a54c22c7c4dbf8dc11f6e06c5f16a9669848b926aaeb4769830c6ba7fff382b2888c98f8a705ee2ccae604fc0b9ca3ca0a5d4d1d522970c85fc0407439d0119b05a8c0cc8025ef0324e5d2dc8b26ff7d6bc292d71c4a0392d15ff2a9c1bee93b3d62ec1e1c9e3b9d942,
  0x332b6ee9688e8ef470817906a78430dff2a65bce3a3e790482f337871c1505e157637794ec17300f3c5f77f3103abb33b7938acb333e7a9a7a1cb8810153894aa0cbe2bc13d648f5e24ca907362ce8e5ea25675cbc83dd4d29a5644c2d264fb35d2adc8690df68e6c6701d647a61deaba6ce9f1b723d4e882ea289a1d771d46b449b1995c95a9b183e1e0f7485b01491e15df4d966a343a2d2f65a93077213f4a9bb26d387655baf64b9b5eac3d7779be97464131c52d27f0eef3157b1bf5d50d8a605da659a30177b06b5d3c9acd8774f9f0258f2dc97fa6154f8f48d2403cde7a9c04b4c0a84e2e9f4a1ca63c9d860e2f1ef1f158af34d3b194039bf39fec560adafdc1cae3e144849509cb6622d19b534d4b44dc628dd090a2aea421e5a9e1efa9493a97a4b66846a299a087bce1a2c0dd1c63c76978e8cf4f39f9cfe2996d5d74ebc7c19eb912056b250a3d92a7a39503ec0ee26e00b625a9b5effecd68ea6db18291917d61bb690ebac66159e72de898096ce024e70ec7c7ea3f30c8931829561cf27eeb3847df257dfbc8cc33b0d0f70546829d6f84f11935f78f730f7dae6ef6218e900769fe22fc648d672c1841d7fd14fb92942b18ee422eeeb1ca9ce873f45b307bef133b0d53a14e3659e5cd5cab8192683cf9b0b70878c6acc87af3cd0296449167ae6421780cd9dd576ef56648201fb8ccafeee25bbfce8d04e871d00ac35c785d578ff100adf68bcde8d5c240b70c8c9452e6b903b58f3f01f94a8d08972a98ebe5d52e6defa9a4c11767d190a6c079b59d01361e45bae31e1ec05fba02a6c98abfac053de3880bd77f5324529cd6e6d957a3bfeb9570f47577f7ba76163e293fb0c2465ddefba0811afa2d12e9b5fde0e1e2cdc58ff0953f92827c563dfe88c3581dc72aa3fbb0ce39a2550256e5d520f50c6170ee321f04e4ca1a57ca8bd189aaa8a3d07552dc6f93f42859f7b25df66a047c1f098132f268d69482b00c92f0b8ba240]
private def topCoeffWordsPage1 : Array ℕ := #[
  0x802dd594178673a360bee15c607314f21da4a9998ce96446000cd03a3549d07139ab84f8d7337eefd13a6a8fab5cf564533bf8333e2c4167cf5125ff381b0e68b58668e2e27aefbab7dd573301172b5c2a32132e878fe2a73989437754b89a66b5f966b71f243b513702cac9a2244246b17729e59dae23b4e16772fdfd73a1b74a6cec173d78987b34b6266e716be72618265fa0e3b16ee7b8fa69c5c42d9dc1b3593ee182358ac68e0e7dea0ee70e7bcc110e0b80df3c9182d7705854b8219ca2edd5d9b84a95db545592ee75496042b53b96ac634bcb2eefbb68cc1b2b91d5a51b76a355baf9cc5a5c16719c40eefcf1f6b0a42d28b3466032a3b02c52c76ca2df64e4c1cceeb81f5a23588c347f8b3321067ab3061bf3509caab7c08d52f960b5ffc0dd3540f0854ac3a5d37b36aaa961dd372075ed60015d26a8e8e2bc931622d8607dd6adc7aa2298e75e0bc5aaf1724a049e4480d1e601c420221c719f46b84091247d36b10aadcbf7aed9b1309c35d115aeab20c7a60dd9271d38a9e1ca2fc9313630e7cdf7e3f2b7527440f72af826bb104f1f1a065185d3521dc061637bf07806742647e6f714d1a41afd2ac9fdcdaa77cda667ea61c21ef4396f0e3af898a5937073314ce0c4229c4d8adc034b7e1d07ca6ab0ef5195e2578f74654ab1cf3aa6aae6074793a0e15802eee6a64ca935602c323ada9204b62b98f466520212d1e562c99d7535e7c3ae63205453aa2a0f715dfb6b6e0be2a741430d56aebc458e7b83c643fbe635889c8a355631ebf9919ed45cd4483d2d7d79215534f19101e273381fb67a85af0dc66a8c31f3548a96e172431c5e0aeec4adafb3ab3db95e9d7f6d6218ef35420bc146f5a05ba127ab68fb576a4bd59f5b3942ae6a15d75febd3010483e1e82e8e0f5dc3a719bf50b8f6b7da5f6b2984c587083981ef1c2f0fd3854a16bcbd946df6bb7d6d7754a9b8cc64eb0427d12d5a5889bd5f526a1642ccafea6702ad0b,
  0x5a56d1a02e71b1a9005367f3841bc54fdaa2cdf8cd19ae556c999346e0f9e76810100dccca0afd4c738b88492a2f04b39a0e61d2494eeca6c8dcfa538825c0b8e8bef2015a468703bc174dac44d7418748dd55d4a35366331ac01f1811fcc144f661aea4c84a7b268509f6ed5caa02601e6936f6885d4f38f48c8e9b8f16694db7a0655e7fba5f8831b3938eb21a4f8851bde423061c3cc3f40db14418ad6415ebcdc341643fae66d6c7e705e86b42b925ebd25c8ee219ba869bcdab3ce7c1085672127eeaeeb935ae11752efe9d1110da93cc55fbc70dc9d24ddcc4a102d2d6f97e581c5800edcf74600f6c2b5e71d2124303e5970fefbadc643b82686bc5dbf88f089d033f121ddb32f81f2f525df4ccaa535465824197dee252f0cbb6701ed66fb12c958c347626f23e0aa2e3cc6020db5301ab7e599e4891ce915869aacaaaf09aa76247776fe9c45f3b292ec6cd7478b9ba8032b26173775028ff009e60e16a516a596978b3c1830666cf16e48c4fcf2346a2c809492931a99709e12e97b60587467c1f3af4fde9761826c286db3ad399788621269447adf82b0bb7dcabd6f34026917263b918d00ca0445fa4b259c06253512099b6e5ef4fb6d334dd2a3c91c6ba4456db04f6cec7a50c25886d7a007bff0c076aad55cf28b57752558af2e100a181412f6654445598d515d47346da292809f111b9650a9c3ab55d686ccee9ecc5af9f87da3d5d3c4d31136c12a9e35e95087d1dc6d2b221de524b94636d328029205abd8eb06294ceb6661e7e2224d73ee7a45804c54b00019a764e2a2dc354ef0b7681d0468740cec6b37ab26fab515c84709745637647b6284e60335c035182c210f241cf40441acb5055ade1495241063806cbf86d7f299dad867ce93cbee6c1645dfd5ccd15574145666b0a342835ee909778f2135ad04b4c2758286d3e0b88a42da8a5c535f769c4f9d14463eab736d8ed19228b14f6038daf480915a0ac105c319cf76644]
private def topCoeffWordsPages : Array (Array ℕ) := #[topCoeffWordsPage0,topCoeffWordsPage1]
private def topCoeffWords (i : ℕ) : ℕ := ((topCoeffWordsPages[i/8]?).getD #[])[i%8]?.getD 0
private def topRowsAt (index : ℕ) : Prop := rowOK data.radix 7723 449 440 (data.digit (topCoeffWords index)) data.ordinaryWide (oneAt (430+index))=true
private theorem topRowsFrom0 : RowRange topRowsAt 0 2 := by
  unfold RowRange topRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem topRowsFrom2 : RowRange topRowsAt 2 2 := by
  unfold RowRange topRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem topRowsFrom4 : RowRange topRowsAt 4 2 := by
  unfold RowRange topRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem topRowsFrom6 : RowRange topRowsAt 6 2 := by
  unfold RowRange topRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem topRowsFrom8 : RowRange topRowsAt 8 2 := by
  unfold RowRange topRowsAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem topRows (i : Fin 10) : rowOK data.radix 7723 449 440 (data.digit (topCoeffWords i.val)) data.ordinaryWide (oneAt (430+i.val))=true := by
  simpa only [topRowsAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append topRowsFrom0 topRowsFrom2) (rowRange_append topRowsFrom4 topRowsFrom6)) topRowsFrom8) i)
private def coefficientRows : Matrix (Fin 10) (Fin 449) (ZMod 7723) :=
  fun i d => data.digit (topCoeffWords i.val) d.val
theorem basisLight : data.Light := ⟨by decide +kernel,basisPrep,basisKill⟩
theorem ordinaryInjective :
    Function.Injective (ordinary (9 : ZMod 7723) data.color data.normal 44).mulVec := by
  let x := fun d : Fin 449 => ((9 : ZMod 7723)^data.color d)⁻¹
  have phases (i j : ℕ) : (((9 : ZMod 7723) ^ (i*j))⁻¹) = (((9 : ZMod 7723)^j)⁻¹)^i := by
    rw [Nat.mul_comm i j,pow_mul,inv_pow]
  have shape : ordinary (9 : ZMod 7723) data.color data.normal 44 =
      Friedland430Leading.samples x data.normal 44 := by
    ext d tl
    change ((9 : ZMod 7723)^(tl.1.val*data.color d))⁻¹ * _ = ((9 ^ data.color d : ZMod 7723)⁻¹)^tl.1.val * _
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
    data.row_cast 9 primitive lookup,Nat.zero_add,phases,oneAt,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,slot] using eq
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
private def packet10x9QuotientPage0 : Array ℕ := #[
  0x1cc6744b28923662f22eabd851b261d17a279045c30f0e9cff2445b8c5625ca017476ecdbe66105ad436d7a33bbafb430a805b345ab60fa572a8975857de9771409f4b983e90dd014708384f62d6565278a3aa8125e3faeaec8beaa6fdac6d985a48152d6a2f95e3f8cea9d990447cb65c5fe9e64eb5c76d99409777aa6a12ae8dd983058f77c0c5617b58e6041d419021e1b,
  0x1f3ab12099032ac17109d20b56c857565d16cb0c23e8f984a5c1192ce993d2e40d5c34acac700d8c4b0f1a9b6f695a4b073d5390f85c2d69fe882a4d30d616dcf3070915da77cba6eaed6a491ce09b291f671d11e74809f5edeedb5c514237fa8c977950a4738c6ec6abcc2c13ce62125b0a4825a6b0f4170072630d4a29e6494ae0ce4c9f06dc175f2a3b40154749dff5930,
  0x2eb98cb1d68908d6abd0da96aa541cb0cec03f3a38d68499603bb85e9e0d5753b4890c5b055edaeba933f40de3a9e74f0473692b186d10e47214e2fdc542662c60522e4fcf03a095fef1762a13e10c7968467c20b404186f8cf5e190ec7ad211bb1987f196c52649475a68bce8af2d4b08e94b896a791774f4e01f19f6e360ec76c45800aa7ab78c9688b25057c1e84d3cfa7,
  0x1eff0e788eaace992e6828f04245ec05c0ba747c71f3140faca0efcc9bcc393b2822d3e49e9c5fa3d701598b0bb2bcc03db176bc0b3c88e80032194a000911b752b10eb27809e090dfc88b2a0531666b3e5b7286725638448ddbca495e434d2853d9846c636f0822cbfd4177ebf82e81d765580dc1c40ea5f288666369dd627afa0ef0fc75ced83abd112cfa5cd5c04afb258,
  0xcf4dafe732e277e2f050eada26d391004ff29b14c41a6848e12cfea2bdb318a84a80f1eb255c6063cb457bca505d7659a32487465a79f99bfb43298dbf01811d34399cf23f34788015087b34bb5e3942949e9d73979563462792fa7b1494c5f446dca583a1199149af12165249f4e28d0eadf2f1e1deaf05c2b538028c0eb31f860596625765e54c0554e8802a0fad479007,
  0x3ababeec6bc41cab182eb580fe5c91774a5b9ad4b0ebfc5013af329b0ff835a9e61a07ed0eb99669037046ef52c01c8fdd3e70990b7dbf51368e60cb49091ccb38cd8e37f7b7ebd81252c8ab080412036aa13aeaaae6916506544494a6254a0755c0775927848e3d64488dd6784a840290771250a7e2096655921d134fd74ee9c052cad5dec978016d5737e843286376aa7b5,
  0x1fe9d5934b85e624f279a3ce67e0b03c5ae84c7b790427b931e7b17adbfdb86964ae287d0fe64a4f5bd465f2c8ad4e6dfc1cd709ce0a3c6895166c6da2867a926a9b755df04b6996c331a71edc8b0322d8b9f1771d9f2c2dad1dfa85123b72b5bf7eb55d7d3fb0871e682096f6f5a625fa54a5235f0a60575be68a55d223b679fb1e718117cbe45071a55d8a5db25bd609a85,
  0xf8617dd5402b5caec878cdf7356ab1999094241c325de1c018ebb3f69f0938810ccf6db0dadf0ce04f2ae626e6114f1d6d9d2a8bb78c86466ab4b8e904a6e775370675faa2202d35f2bd0f14b8fad7ea6eb7047dc3c457319d001238b87c985a569bf30b2df03f46f0f5d82fa01ee79109f75943b101a7b1879ba40cf11666efed0c724be7610b22e194e7205551993fe24c]
private def packet10x9QuotientPage1 : Array ℕ := #[
  0x252ac3115c9445ee83528a5c5add10dd40d3cb2f01f1ee30bf6201769a7cb03b2f686799a6d87585a8345e06a28048af5f21195cd60f98ed444b1cf9bdb2b24f41d1ff5fe81fb252d28437ef7e74f23c572041728a2b865ac636af18afad96e43cc89ec4c3be6c2ba34f3276ab140b9f2fa6ca71f6e0678b84c9a55566ecbf725a0d2b301b4bb644a2a471513dd009a03f8ed,
  0x2700b41c0f54b03268597a4be7bb0a27db332a5460d37f136c69f7d44b4a5b61cf215ab5c4056481ce58d6fe733638c5f230194fa1d46657ea9339f12a5e5061d1d212e5d3557676469dd758f95aac1559fb498dfcefb3c58af08670057ee7262b6d9bcd9f2822dc48c093719385a1616943e91dad2597b65cd3925b07001c4f2056aade8c092d132f6e27f7356ee9b72d578,
  0xbe435560b036692ac637be35054fcda375124c7b6765dbc313673db5179afd3e8c3a7f44d6a66732ea426c7f624015ba3f0f11ac5302de26b73203f1bb711d3544e3d1d6593d082536de0877e8a07743ab37446b5c5c397a28ec191f4730dd2f1f5c7098fc2944411ce1718f1e485fa747fd6a4cb4e2d6025a8d36fae57c6b82d7fde8caa71c1811a877abeb36f3ae20cb42,
  0x19a537a907e1266a32446c6328fabd2345f00cdc5de96a64855466c44916bb9cccb4db37470a3400a4740df84f031428e847f575fa2a10d4f4b62dbc314536bb155d7804970122f2d40ccb35ee7458e973fb38302e82c23121e3d45fe31937315dc0a06352527edc6ba67971e2c6215e5184739eb8bb8147221bb386fc4b96687f393ac5d0677e21973a2a55e97460c7519d6,
  0xcce1d094e5d48f8c3c0ec6bc0ef8cc26dd356d8da5b4cc99b73b472a2424c3071e741a986b1f1ecd34edc9af17e0a4b13904931c7b252f6b11f922ed2f949da2a68fbc57b099a2ae443338f7895f388ce5a6447cc8e65a4577b88d0cc23baede6d0770381942f3b1a6661423224097bbd914931c893f9b34146cba8d6827e84eee4aa17743050bf405ab5db187a08df4bd49,
  0x2bf6110a7005b8ee87cd7a54025b5a8b7452937d0d90134806d9250c58129baf7b9500f8a6ca31daae016839d8757f6eebbb9da52446e92cb869d0e03a4de14e31c1dd33ba252a48ad70d26a96c74525877b1f98c39aa385269dbacebaf6a2bacc125077db8f249f4af22bcaf905aba281920a0a358bd9b8e715dc899d969186e01b071779428c91ee695520e3baa8e3b3146,
  0x3439c318948c85f8604d8a340c03d42b8e52b775fb18b1779563f67941f678062eef40d43e649edad8fc83bc077ec1a8b922a9d4383fc0e53d6f7addae7f9098a26b2f795a32326bbccafb5f74fea77838eaa7d03bbe82445535b0d4418fe0bfaf2357f57bdc71e8410431881e2786dcd7c346a511d696424bb96ce4f5f9f8cc2d6e06a3d48dd21ce0ff0817406a7dab05380,
  0x3092ae1a724c130ad00b07c42903f37aeb68387e4060497ca335566c8ea095199cbccbdc20a6434c550daeadbcea87246926d2f3f0503e3d287856c2f56b504a67f91014884cd8944ae7bad0335e0bf78297eba25a9b37d4e6934022a1bd54faca71de029e90c8e7c36b7008923a736df4b65c3d6408e82798ce02b66dc8fee89c0796a8e8b7aa2af0e13bbd04125e6b5f2d4]
private def packet10x9QuotientPage2 : Array ℕ := #[
  0x1fec6f47b223cb7bb93267284d2a40da5997de270da7d7c212487838b2ccc972138a1dae826f01403509bb892adcdc363d46d5e9975ed010ae8c8ab7c70cb9c962459caf002a5340b8d9fd09edf93655873aec879bae33b19c35ffce55b340fa77e12a2f4d739a19daba2475c020599cd86087716f5ba395b3523b5eb94d1b9e28f668da5ac8a5a2fd76ac3e2f937ece015ca,
  0x10576c44e543c4748395a75b59d00608922428b996cce4883ab0b7613a14309d2055284b3e10f159b04a544b8e55639a75caca2c577e599d5ca383c190ec9fbc2326a68734735e30b64bae0f6921f1f0c8747a63934017d5a0460f59d21c0a76c463421c832f53321a87acd13662911cad0725a1f2798d73a56349dad845f618c3f55b80711a134a191ca44aaf3da9205ca4c,
  0x12e70c15be07f470c376dac6e289f04c4521b46375d4d7e4edc162cb84c305efd46d324a70e4011673180e7651351e720f018c7c0acca0c228152420d2abe996bbd4588af15258cfbfb7dfd95a4a695bb6a3af43aa0034a99261b9ebd6a33455564efd4300be3f3aed6d56564fd9d56bf1326eee9ef8e84c1054ba479067325daaba160ee9e1863a06739accbb4abf1467a0c,
  0xfc18ba4962bef73d345690c2169d8186c5b9f070c428fe0937861685bd10304823cc49790b4bd293a55228b43d49db8d790972cd9d8d440d7b5b17ff4080b22331672f57395b2b31b25b7db0448d3f385d97530e942f6f444b5f1689903706b57fa1b170a7d550422e8c48b4deb1b32b8f1177cd75d12863bbe8141d29922c2b36d6f735217c7d8bcad6911546cbd4a8aecc,
  0x14fa308b9796b755a8ed5a64332e3c42d9961d0c8160648ecba7dd90c2a9154753506203a74b7a755e7af3a0d13ba48a6aa4e85f5894cadce7349b05b5f2d752b331deebfa9fd67dae37bc1a4f71f94d2262c02b6b34221eb5eee077ea8625ccae5aba02314da0a1d8f44b6ecae17e2fb6963d1e6e3090b4824dd0642ac7438d7bc0afc448c1b43bacdafdc03a235bad170c5,
  0x32ad6e7544dd46f2499f2913739f96be3dc7087a757bcb76e0a206a2922d971bdde1b46d0fd34c901b98fed37716c5977908c06ff938d589c2ce174ae7e0df1653f21f87abcc505b5440fe9f457558de30957c38b2f4aacc334ba3965441a5802750a283864ca044c1beff605650589bf7cd88e89ff0bd51638cedd2071711d4673810db60d37cdda4bbbc09694942363f933,
  0x1e20121610077f1f4dd185642eb2faafc74e5b3d1caceb7b60392eddb7e636ba5dd300c0abc63bf9998911e96d324742a773e20684ecf5837a8c3c6b26548b54f5bb02c7cb3c5587939b18310716ac852742bc4b463168310b5170212e0f5ca25571a2484024340e37777927c3e8ff3a6a03c099c658ac7b151915539d210ab27458a85abb7eb7d36d6ebd600a24426590d9e,
  0x14335ea4ee5210954fcbb64d82025ca0122064f53fd383d3ec306ddcf2d4fa4ec8d9c0920ca64d663fa1da5a5b472b608bd9db2e4d75879782c675d5628c2a3d18d073bf730fe1e3a08e7d8f3a5ecd06a100be092135e28c9ef637bbf2ba925838990987b49048a5c74608a0936adc7e68c6acf621c0cfdd768c3d6485d1cf1a2634932ec7431e3d1354292bbf2c2ad2a4fa3]
private def packet10x9QuotientPage3 : Array ℕ := #[
  0x1725b0133294495e6863eb5387a169c4a64e1c2f562b313f5642c1907234a9fb59617b5d656f4c1c6fbae73839673844425f24e26d47e08526e162daf9a269b3a37bc3c6203a0ba56dd24e849278b20daf7ea9af401c93a99ed1a04b9880b0533f41c75355c1b2fec6d15641385d639fb1b7c32f02266e950702a3994cc33a9bd3445f35141df19c94341a5db274aadae02a,
  0x222ba0e9536fa0d6daf6ed0ec45e0d228dc7c162bb888cab053d4228c8a293c9fed4370d97104240f0064ac20ad28328ffe9cc12fc181a84090f845dacc4671b5a7b707e9bb860a428b4adc785722e15954653557c2958580f4ec0ec0ced642de8de6bc385e1b051d2a2d32362e35806c610cc00595a25cb681cde4def6d2a88d9f0a2625489c3f336111a5c3b4eb4d2b2db3,
  0x29e19823194bd2fa8100233994cc88e8be95c8418ad5954558d466fee602f66c90a855de9dbabcdbd28e070875b9d1d83806dda604a130ae3092b670273ddf56478e8a76a16d6374f1db8d6403f415d4f234e4816c52faa22e3484b2ffcf4a2ad126e444bcce1abd2810d4b8e023fd7da72fe084c6e4790434b1cc32a366d0133f6f9fc42f03acd810f7d301076d12b18944b,
  0xcf34113f46fbcfdade884ea08864b086e35dc0d77a2cbdbb4d559393c8911a59193eae1b5781a4812acd5f76d861e2eee47686740b05b864ec7d573aec0177bf6204d3a9a1382436e14e74b847921caac51de1a253eb1ffe384c95bea5e560b622d190d1861fde4e9b3a63c14a508f31b6969d17d2f9c083e5acda10f8caa4ed9c28636b151009706bbdd86bd500d78a0187,
  0x2282ef56b59a05d509845c85fb84f67603b523db62ce415a74abd6c3dd40a51abb4a9c40604857196d61549b2b51c66c3fbc5e4cfb8a04f9cc61f307cdea14f908d1d990219b0d3b1a741fb6292108f1cba0bece578d8830cb6668c036bf8d112862e6ab40b3103b3607692da79c02ba5c05ef249b7c4d7ccea82a4b9210bf0bd87aca5234e56d20031c6400bb46dc690dc3a,
  0x370fbe0721571e8f767f98fdda60bb85f78abcc0a21a4f7b072dec2aad43f04114646a7cdfac84036b742540f3d18206c149aa3744f86ee0fcc6ec5b0b1fe18256789231ad4bb74dd68b2a52d7179a6eb8fa00908ef390ed5748e4c2cc2bdb379d58e49c7001bf49a0486a012268d2a162eaa43b3ed3de965662dda03c0e27289508c00047d28a9fd67a0a7f119873b5d94a6,
  0x17948d75d9eb2c19906f17e68d56b2c079ace783a41df509922a9b9f20f2cd13a4652053d8cebe473bcdfddc33b4851a4116bd7b65cc1fae7ca27f90c96a45e6d7e9e530230edb7f89587058be35115816c808c77ca0e487433f5b01881e927a25e9d91898869e76e347b215b8ba8b36c2e7b2f67601f91fba8a76efba5157d6e9d108e82d162de8e08701198d28e0adae772,
  0x1709016e6e0ae1d556224a3712288b3175d6281420e8ff419d87e4034078ddb1f7211cc1ccf6085c3753156b08f4ddce1611d4ed28be901274b3be8bbce81e48730dc445ad1dc636d299944ef988582ca5d5d9734ee8f3072419476a96ec15c44174d9bce297027005920579453e50677b59928413d63ef372388cb987abdaa5b41d97824b9318ddf6db3332e022d4f60facd]
private def packet10x9QuotientPage4 : Array ℕ := #[
  0x2fc178a30f5c8447309486e6e62c01be1934b756ff9ce1db31d186e0b5bde2a535b748b1d4b489e62fd48edd4a3fade2e1833aa40ceb35b9cb58b3a121b7e5fc146fe0d6269d9ac30bd035ecf836c351addc3b036a63429abe4ab811b23f6ebad40b331842b7c58c64569d5a8d58d80945b330096ab7d02b921ab5a8d2122e73510e373eee7e953ea496e6362e90f39173c3a,
  0x1bc2ac59d005f68cd73734c5652f1fa09e969226a8a4e4a45e7e0e7f9b462beb715959156600a78771705dd900862e6e831fb71218d59174ab0e4c1d4c36b384f205e647dedbb4866da32b5108335674cf65bc1bdc66e831c494cdcb86f3cb0d3a0df6577208e4b3b6e0c3d3afa81af5256f4653a9c81133a8f897ce168f70aae39cf05afad5e9b77f6f886a2b9c25d11695f,
  0x1bae30db8c720c754a59b814e5b852a59bcc82eddf84f1a62c2e4967a975fe63ea8f403530278ab1c1c195e1c97234d38383886e2fc7c12cef0e44dde92c9b08f1bb0389cdf3b2d6a0aeecd255a4bc4ab76a748d481561feb81cc7fbf86928c12e1241d4480e14ea56ee34c4fee0170c4bed08aa27aa5d9a2c4eef001c95489e5e35af8d3d74dd3bb87dd8910ea8b0c0bdc2a,
  0x506bdb6b6aae379c577e8bf0c58a942b6f6f11c2d302ab8b8e69b6fdfbd7c56d9066b0d5e07690a787a36f7218b108b780f543ea49246a684866b8f0eb79d5e72a20671608887862de30013332b3bf262865f231cc8845d7b18a0a6f41e31a592d28e2f8775ee44475ed0e35ccdf70d637f085c95b6d003fefcb298c44fa7402adcf7675d3c1f2e14d3f6d5ca824ab0e1345,
  0x1c35ce58a662315aaa07adf19365a5b9b2980fc53a40fa9eec3b96745140b9953e54ac706e1a8703aea5120d67db496f5df12c81cc676855f48bc18d8d143eb1e93b8d882c3a28113f6589c770499344548d915179d0fdde1111bcac60113e89408ee05500b64ea5a6b98ce8231cbe6762428d65d3457e5154dfc5fd250294a1610f9d12cd2a804b0ec18398afbced47e6738,
  0x335aeb3de699a484e9d9216d50359e47a40a9bbc6c94d1023a7166b99bb0ac4e280a6e1a36f49811dbc0a3723e314b1c92a7199207e33b96dc1cbcec04ad9cad9c38b7af78df248607a6e4bea999806ae67d1ae8f05b88953a654c735d56ca5969a5251336be45a7c706d879133b01d3f91c4d3d3f46b39760bd8e83ab2c7fd7688ae42d43cec4a4206159884839ddcf9456b,
  0x1861b29af62ced66bc0a5bcc041bde1049578f38752f1c924966c61328ff05e5c8ff02986e7bd4248213a952755b4597f3b19ac3b4029a7831303766958720294ff15e0ec691751e3f369a1591989310a42a451a6463732b67ec5b9ce151f1bba2f51d47e1ea392294a24fa34b51ea19e6387b9a6a18cd313dd51cba630ca48f4b81891fdc9ed54cc6aad4d3538a7236c6fdd,
  0x2b6907548ea5434cced671e4058816f4e3af5bd0b478e92315d60df696d5ec85fc9c3b1ca7c40d0541a0097f49f1914a20d3ea1208fc913dafd77f25998f2053b29008749e460211a8bb775cdbb7d355b622124c2a66b1431f09c746d9173e903c06c253096e63cb88112e12e1cbe2634bb0db318a341147acf129ba5147dcadeebca1ce164174a51952cd5a13e4aec0be741]
private def packet10x9QuotientPage5 : Array ℕ := #[
  0xe949ed605f787fafd260f82c8158cef9b3403c1e988900e134574c2a7efed0b90645a3e8148fcd8b2568146b3a2839ba862681a87369c7c351cb3a570118d886aed70aa6c619041c4c4377f934d7ef4bc37abcdeaa7dae7390c30346fd6255d76aed93da3d01db70731b9216611339efcab1294a355aa382d0bcd4bc4974a3eedf04f95d04ebbb638155c18e2032b1a4783,
  0x2e23ae55d7e2dc9de03c0398c6d4e240803647f1acf7d61aa078083c14dd6d4534d132ce59d54a42d1a4ff01529d816c7b30d6bd305390ed1d916d674c1a5b40f9a350df2249b214accb2e3e79d031612c1dba8ed179ae5c7bda11535437ba8585f74ce217a295fffa3f292a3c4689c9c71864524805442da3f227189c8024e24af694d266d016bee0e4f57db4167e9003a47,
  0x42cadba0598c6ad2c1ddecc56330e2c01e196c5ab783eed360cb4d7da74088b8594c6e4598755c7a285a93a5d93563aeec8597871ac8fda3541845a50d4a74e9827f757a42f0d5333d39f0b2b568006ff11f54e5a38a48baf807f699ae5b4c02e977a9b5c0175fac78575cb8c0e33436c43a390a57b0838a7669b62eeeb50148995bb985705eb23d4ec443482146cc490938,
  0x23bc6ce5a8056af25b9b3e13a4998b003d669df154eea77f384381f86431a7c60a7a3bac56ae7791743f1a28f7b25fc708817a38e856f4aa029cd1f12fdb43497a28eb278365e2c93f51342b075a7936c66057aa42353c13cbf4034aeaec99a237d58f37e581785ee726e7ed16c2426ce7e11b0103e8bc2ef6e48d3329307879e57ddff0408435399134146e63f046d4f356c,
  0x295fbc13d7a82466872e532338c2a230c3574ce55e44580a2e44b66761c97c149d40fd1e53dce0ac1906ea598a84dbe283eb5f21865f06740cc39c8cbc27ee2b5ee1ce5349d44055327934b811123860f4a239cb78da44a0b0b44b88ebbad346d0d7a763c8c32d12444b0f2d0ff0557bbdb9d87be5e490f1c0137013699b2433c50b55d71ad691c4b574fa4b1c5941654d19e,
  0x311eddf0afd64d86122da32d97ac3d5764136b652dad40e051a0e252b6e1ecbb12eb3d7d24e6bff6069848fb3432ccc95c225d3e402cc6080b4cbd152e48ef166c63b76166dfec10c32dd64ae35720836600936d0c67afcb62a164b3a2f08477b9a61e18a879935148d95661a4102f63273fceba14de13307873363536032e9cbb893bca11229fe359b936c6189a2f19d27f9,
  0x1b0e1b4a81f01ce1db050281495446dd32a5af6ed0683596383239d0f0c60a693dfef12261880823417fe82d526a944f50421f578612a4fc6bdee1b9bd680ec8534c5abe0f11b8b4a5c67d4d185b449b88dea55d8259c4dd1a81340ab4eb3ea00d5e410d3cc401a41e5ccc64718aec39fc8025ec95f9fb44060c3c30974cf66a24bdfbd2a5a88326ceab53db3cdb1b711a03f,
  0x8e6a4ee9b7668749d551fc749405062b39ad4c0c83d22918a119faad458552d116cd04c188a8ff3d0b93becaf89223b1322252a0092733e2529b43ae2ba54c2fd76f132b9bd2c881a00450045b68ea41113a699c01d736bd7d8c2e85239480274920d208646724983cb7829971731ce4e48bd9d978ebd4db05825cccd0b77c28f0516be11db2b27ec50ec638bd2fd8e6c6f2]
private def packet10x9QuotientPage6 : Array ℕ := #[
  0x1d70770ee30fc4a51863be9a343a398520c5ad33092ce1810319a824c0f63893be5d59a59dc4ead1737f5edc3f517b11c98ac59837f6f1dae0f026d8e90b7908a02bc805b79241e66301929e1b38d44d59191df68c1cb57e90cc50158cc0a426f72e39cfdaa622156f1c96acc0dfcb304de65319f987a57530f23238a9512bce5bf8d22b94b67340ff9fbd9410e3ab0482173,
  0xc6a7cace85a2b1955eb68db8c74bcb2db2869d213a76f8788ad38bd28361980eb1075469236d6ef1a5409350587b8dd64ab53d17ab3864eb923e2daa5edc80bf60d3b36db559880bf1ba4491914307eb83a218f0426e4256d19bef2bf9cbeea41494176014e809be25f4ba529955c4acd5d5d77422e46d6902435b934c00bcdc62aa24a35122ed10e6a8e62599d2737d2081,
  0xc2826a69f99081350621b249dd30e1deae1913e0c427301042b91e375f7d8ef47557194d3872ef3a01f05ee209dd79d36c29caec77e3940fb85c413ce26d61c016d673a245cf3df561c771419a09b27b618b662e5b094de49cad8019b317a645773924fa075414fc08d80fadbb493552f4782ee8946ddd5794ca64dd3fbdc2bed054d641d3edcf1240de9c689d39b831dd87,
  0xfa1d78a3eecb699a1905a8c4faa08e6d9313cc65f7b494f1c68183e3064f7f88db505cad2ec1608fdc4161e8f1142c03cb1a3ba01128e938332c74aaec05f913848548b7ed11a4a5bcd3c05e57ac2a64d149965b82b0ca46d4af52222f0ab7501901da95aac66b524bf24b30b5286a60526703b5ae5695592ec71c75dca23c6050c00477df0144b1facc1a04ab0c3769fc85,
  0xc06b306eb70966c514a352279119124558d1742c4c9f422c15a099e0d54ea1f6321daf0c8e1c2fae8c928ee138893f24b0c3305c4e71eaae62dcf04db330b1283e3ffa8536193b161e9e5a9054eab8f6f000ce1847de3a2c983864ce60af9c70d65cf527bdef43587a0b6d70dbd0ca3af9b11e2d54c04ec9994392506e3b959f47c65031544d15de4acc39350a35dcbe5ced,
  0x308ed700269550cb9b9def1b31560e1260e1826c09ced19ca6202ea7a22d6284e5e3676e16aeb5dd56d9fb87534d12c2f16928a09cdb5b06cf80476f98abe168caea95495b00bb5f9580da560488574d2bd5c01f46ed82ccd7c74fdf0f1df73dea885cdc85eb83a0a4fe385ddef362c42c4f16073af3c557e0b0b7ba6fd5b7da4687c7adcea51d00ebac72997010e516baed0,
  0x2f659d91fa0cd4a2f84f833d4ed87f1218642c87a28eaaa84b8ab0af58c6ee0a310000f93e6a9705630dbc16a01e4a629b46b2f5bb08e51c1790064e3d12e50e2e893836faaf8f9ac75807621944283ebc88c057f8ab4d859542b5f2451b78b038e590f2ba7616473aa62fd2b3e33e1f7a7fe38e7e2bc02211623222638a0062be679e0acc6b905a4363435adeb55058545b1,
  0x16b31ea7c3ac0c300fa9c6e3f6752d4aabc0a7b4753bd7a68aa4d25f0bac9a24aa7a71681118fe05ec98cc5e1c554dc86cf12962a0b850b7b65f1b68985950cce397d6d4b17caff6a6956a21cbdbb17f2afd0ed8708221a364da0694d84d32bb45933fe5313e80b1e6388c9349bd05a8a21f8b721b9789ca4c88eb8937fb48d900094c740669f28564db40735c64cacf145ca]
private def packet10x9QuotientPage7 : Array ℕ := #[
  0x806efbd26a6b910d256c2ce571d3e3c722ed12c26163ed92b630182b90aa0a9eecbe10497dedacea6de240e985507f64de272e15d160b2de18beeb0bb921cbcc0fc4cdb32f5224ada8a62210b3a24b1aaebb30ac1f667bd5c02b893226966e4b781cb6b57b0a99d1866013c271a7ebbaeef85591da5bde03362c1382d5617dbc858ac27dc6b20769d52d0678502dc152e56b,
  0x21b71fd50b6530c0cf48273dbfd91dc64061da28d755e48ee9059548d3f3c5185b412d38b258f92cd4c832e8bef614a890d7ca2cad616eb2e339a33f0d83b67a1a1c5c308a818cc1d8d416b53357ef2255ca9ff5611834eea12107534f4073794091bda12024b49674f71dbc5685a25691ace06e476a0cbc57940996e3bc913b671e32fcd7a5683dd8dad8a194de579d5fb50,
  0x147449701988d5e717f00a009db7fbcec7faa6da6abca0ceb33077873cd6ee277041c47a7ada58f03867766381757beef72be22206837ab6e04f902e15b53e9af809b14c616122a9a3ef804b854c8b9455e316ecbd4ba6f54cc1671d8aa325ea9e6d0a68835681019c304ef1c1910690917b8d523167be4834c73491273419bddc08a2516d036e455243a7eba27602eddaa0a,
  0x175d1a790c147307214ad7ce909982146557d1419685a621dbd40db4369602d70c89752d88106efa8f0fe493971d6e617c9b46f5681faa64cab89b4746696b2af144dcc9c52e577a6c16f21e5f80778fb10bd0ac981265717329789508290737aecaa64273f0ae1d3903c89addef640d2eb86c61214e7f4c182615be6810211549fc9e9433313a2f1d7212f63f29cae5b154c,
  0x31b7ab988cef634932c08f2622e8ea9cbbcc87e6e87bb324358c440fdeca72cfb861c03000d1ee46b6e7f8b2af7e3f2bfb2471435182586978b3b6df8aa902c3c41b1d9c8dcc4c0df3f207dd147d4388c628a0af6097226f24e5f0dd9addb8102d707a9bf532654b362f0989eb2bb6f68c23ee31a4af4f0f34a6b60d3d15d9a1bb7bcc69322cb88838cd21730dbeee33317ca,
  0x2ec83817204a9c5ec6e6e7ab548468019051d08dcf0b75d520521bc04ac78a92cc125a39b82390776a299c31f0b52e120fd506c405f9b55aecb5063b1581740603b12e61382246e08073a04fa276c2c655f2a5b15e863811726614a2c40a903066164b7cb8683bedabbc1cf68ce598aab918233bae1244198af523915f035d9bd05d23c73bad09c3d57bd89bdc0cede3a1918,
  0x131fa0890831679a4fba36015859ebc75a0fa194f9752abc9976c910f2f3dded3e5ee5086a68017b312385ed933614ee602149d6a910357104ae8b5300117f0c3ce7367fbd22d7754161b5a4147b8751da668c6492036174351d6463fd43e0a502fc3e96acd2397df6cab5c21f27d893a7b6c6132ac370e8d426e7f847cce2e8606f8ac3797e90b22bb528d6db3025da6de2a,
  0x34a1a4f49223af184be170261f28ee83931ee58a3e97c05400a4454c22aadd59c038481a2dfe9ed40a8f8388589db7e81622ae40b1931d81582190057593e5f5f004b5294c483471dec239c356d044fb3cc4f21ec5d7876a41140dfbe178fe6b28a2ecb5aac99645e64dc6caf24b511fc2c96ca8bea2923cad9352b0773d60dce0210fa1b67087b27fc02214627a6f6c227bf]
private def packet10x9QuotientPage8 : Array ℕ := #[
  0x3a4c55dc9c723ce4aae455b56edbf42cdb4227763e8b5ad4c1ba28f568b3a89118dd0d59d02a4ac792f07ef343054575dc8b736fa781c2f962d2330a15aaccdcc92694f77b8b1b9e7b37fcdc353ffbdfd9527e01720cf68e93fb39dd960022361ae1d919a8ad7b1e14021189f723c13c1a3b66a74774339f29206b1395583e2b5691562835017f457f2f38ca96e8ca19db811,
  0x1e8c91e86dc3f0e502afd272d7f61dc7e747f04227ebcbbd9527ec8bbf2062d9c50be9126ff8d2a5b8e75956e6803db947a20d008d985f8eb92e495bd86369181842b570fa60b15f150595b7e07168625cb2d41988a54a511ac573c16cf638ee73c399931461918463d483be0240d04f44e4e80bbc719b72a2cc1f2b53935db6e2cbdc54b86e3aaaa4c1f1671daaffb7c544e,
  0x35a68e4a517062366ef885a1847835df94a3ac8f7f0326de9173cb55cf7beb36db82ddf027506cd173a95c26710cfe6afa547cda4840bbd30a21348a8eb6c3a3b6ef0fd1b368e355b41ba6dd171f8ca881d77132089c45962ae6d6e3a6e5688450adec11703e632c84afd6be44cd554ea24f8d852653ec9b04b3e9c2c2d6b95a126952172b994be9c7ac4c62a6a8fe069e99a,
  0x3b056e3ea1b3503c27db9ef689a7ef6122af494c42011759782a10987c4f016f30ca4303843237bb43714a53aa360a52619ac9d5b7765c603feff1693bd2cce6801d1762e22c654e22f4d1d3f1d19a5e677c2dc20d2dc24279cee203a383ac41df6f7bda8f36645b013cb188ba00d90c0e9ce9c923e5ece262cd3fc34374302ec4001d2913b6e330b015cd19a8ce67595c2ed,
  0x182a8e5cd2145b765b61a9a7306b9620e382bebd7403fdbad1e510ab946a2136c66f75360491459924d722ba26297e3598c0b3efd75f2cec69b5179673d682a118cb4f136c7ba362564cf9db386b92109bb114d0024df31fb3bb2f2f22d2f54946c97cfd74109da2b911415dd3c3ce3e67d9ca117f2432c308758afb72756d7cee086aac904f118b0813b8f5af3459196cbdc,
  0x33e000e9d01576197cce8d2f7185cf77b2bc0880783882faf3ea614f061b22f270996be2fb901972773d2a3bec4b232e7504b3ac00078d9099c7023dc1dc965e11eae1ef964692b609cbadabd722274ee284ebd16182e7f6e425691e186214b1dfa9004a7453f7267aef149fe647ebe56df821c9643726ef1b9bc4ca84b3043749f4c908c1d809da13ed8b0d6ed4100aa445,
  0x1b33941502cca9d0f37dc99abf1f09e088f2b28c7324085d710d58fba93a10606200a98372bebf2d1f70c5d2411ce68dce5be245cb908c32e2552ecaaf8774827c213fb7ec7eb52e3ccbb88b80b9675afd397d56266c74ec9f608baf18dd5042dcc063ed65eff17c53411a683b4a293e9cc47d5ec3adc26ece11ad4c61b317cb82eb045d591c600af487274e3043ee353a6ca,
  0x29626815edb908726fdd14505d8898e705213d5c57c7db3638bab94b58b725e3ff2ce78f45d62f90ff8df6b2705c4748ef38e0db81d3505e89a4470a0da5e0d354dcd3c596e71dc73cec903a45d43052e58a94d5b03596492af44fa2f77bdac30b52601ad5a066be60e47bf1641a70dc1575979adb167912397faf50bd426c7761861d8951b8e0013abe5191e8b738cc6b7e3]
private def packet10x9QuotientPage9 : Array ℕ := #[
  0x14953383ed71696142a2edf71d9bac0b0c94d822fe6c6c6b14eb56cecd2b21af88ca77b484132f19e770466b2d41d944c87f6374cc16f9901e6954a7180e1265fdd6b8f7d2a5e140d1bc2ebedc9b4ced24c5e26dd3593896c1cb9b55eb5e6747cb2ca7f6255a76ececf019298df616dc75f92c111ac5dccd83c493eba1740dc4b6014abf218a8adc898626da6522023461b61,
  0xf9cc6e186100641cbf63d7c42741bc67d71ae3034dac50431f5e4bc45de1a2adc51e722d4a0066401c9852c0f25262ded13029f9cdf5a784006c746369ccb922c2dd0e5768b534acfb68ea242a0464ccb554aa28c420d8f09a256a7b441b799bb899b255baf08f339d531b1e50399a305c7e110ff0555a491b244bef882ab1654b559bb822bf528214abd42d162e77bc09dd,
  0x21efbfce734f90d8da0df53f6cbc3432b833024a3bb45d2384e3a1236d3cdaafc713dda4a7ab8453115f47282c731f31be8118154507ba7e0d078177c415a492c1d2802209d08dede6360914c5d305d6bc657b0ad4a6960b53a3d67dda43206a8c4e7505786b8e85aaf413a00b11a8765191f1c11e2a2dba55744b2eb657f888bddbb4ce2be933ebca064b8b4775240eb373,
  0x3495ac2f4381c8694b4bff021452b084a129bbaed674eb04d6e556c20f8817312193597b9208b6ea987e00936c9d0269fa333012f361b650fc3d6cd2c3e7c194e77c4b2fc18965a5c36a9446b99ddb631fda1314735a46d4de048a4742fab409b25f9baac654d7b99fed1c994304c1624142ad9b94f678324a99452ddf122ea5c5da5e12da6053d86c39d4c89da34dd0a5e4,
  0x3050139433436f92ddfc8ac38468e1c2d669eac4a8d5a83710645f1e3f73dfa0e34c4de9379858987fbd551061f35c32ac4080292106d247acd4918912022514caefbba1111ab2687acdbe7cd078eb8edb22d96afd7c0a256b33d5eb912f91e96d20d54b5d3e39316759711796f2e05bf9c90d5430e07331707aca86b59d12b7ed6f168a4ff388c719a89b919b8bf8937af85,
  0x2949cca7ca6655df46db6f81c57af3d7fc5d684c20ba65d965ed98f8f5c3ed249c3267e35fd4de571740a802f83b73b68b198ad9376fa28ea2946dd2d30dd52b781009ab67c30cb26487e08fa1928f5b5275468432b357b6900a1280d988d40a81b47a501418414d44e6d1b185d1b4c8227c097855267d3ea666ef78fc3bf192129d17c67d175e3f2c2f224101a90c67f0393,
  0x2dd3aeecd515463a1c7733a371879ed45ec0cc3c34a52c51a76aa813838c8b1949b37381c28ce731d27156d24b50a0e96667a3c707e5021ce842e87b97d360bf728ab4513354ee63832cf2b5d3b042ac5ec254f2514170c1be7f51330986ea6df81979bb4e373a284b98c1caa66ac0172f124460e4a31fd4a770994d21b1d0470acff42c1664661a1066da763d4bc4cdbc24a,
  0x2e7701506882430ccab503f93af6a7d6832b924fb3f879eed9998bc873bcf6372065c54387dc54a453787edb51513cb65366f4bbced83b4849c7602540639bce4db8a943722fb5a6ce9cd35f0a7427bf0453ebaa638e4bb587ac16651408a95ace559be740f0c5f6f2a7145e35953110b20981aa4de47402b287a6cf42202dc3585e878f9ae00bd01691e053a14dfc604209d]
private def packet10x9QuotientPage10 : Array ℕ := #[
  0x2483019b3716f1266c2425bc81af8f9a15a6cb71f1bc0077cc3568bd8b4ec119ca394e75aeb232f1a1734901cdf58a033c95242c727c836c1aeef3a2820124ebf8b1bdc4d15fcb96ca71878c41e40328b77ec4d0c0ff3741939c629fd50642cd2b2a6d408db17024501f6c952cbf078e589f465a2d8e87a3910149e286d4e7a4b3c30ee223fa865a3f586fac3b01a86055902,
  0x37c44a3601a18b50c7ca06cd2083d24264021fa5cfb4aab07f3a4cc6d6f9cc59051919183e304ddc6cd56812b1d5dae7739954fcbad7b8fba70d504cc7bd5255e397fd05de94522718a8b5c04cd9b66b36aa08aa3c4fb94e1d9a41b1ee103d3223c66bcc32b3e6b5d69d77fb15d0c374203647ed033022026bd70cfe49834d5f4bbe030b6bc6908411d77186b88c355390054,
  0x1e971865dd49d2156983c4e41706d831c15d3dcfa45594a361082bf21d0cbab0f24bf54a9b867b2cc465a0fc8f3023440b01de424604b1fae73af972d531e8d9a359c28b4d61882db6af3d624f5c049f75ebd5967343f4f14076a789d2bf17c6f654fba9920b6f0577e6e18522aab7867154761023b2ff8c7ea51da578443b72a9d64a5f46ed22c04852f70cb392e0f085306,
  0xcc1ce27c9481da3b0c97016e5a09876966bace8852bc3e4b7ebc3e1b53d0724daa2e802fcee708e565704d57c065ce0660e1fe644ee1046213a6c6b0c22d7c7221c838e62f35d48ecb8fb6b21189810134ea3d6612a4ed8f9a96e2df94743475c25352c75f39edb17e6ef3252b9327728c668a10e9c578fa41934c7cabc725d67c7bc3cb441e3afc2bf85ca89f1a1685b30,
  0x206d87aa0128c1c09431dcbec3dfd2faf40d23c569e2f859a3d89f8d25ce8ddfe10f82f1413c7632e23775c2cd2d099dfeed3b6f54bb4380819d696e353e9f148f2e9597729c5181dfb71a0f33b8494baf50f26e7a657b06dc47743538bb39ec41d877a1d20d363d026097deeb5c280017426e45c2b0bfaeecc140c60c0a8d1c92c85ba25b7d5cdb5b7825ccd4001e79be12c,
  0xe5948d3f926de57617d65118bf52720e6295c5a7db9ee0395be35218143e62b1d2753d1e3bccd0747cf6aaee9bb1a111d0b6d33b833204e50154f79a0589736ee8ff60104b429046469e25a031aebc3bfee1f35e6ff8ae8833553538f6fc1e85a6c5210954e0cc338704f30b369fab3a4d7a74ee8f6c52ff0ef5392645ae86bdbcc4ffc1027bbb92b3767580398f467d1df3,
  0x29455460e5ec61e2f1deb20b69652f7c0377262ded58522ce178b17c53b81777bc6f3812b50bf811c1d540b873662424e0b1bc155fd44803659d666f9e24ca7adfee951d679edec6a3259088b5ade0956d717531baf2e5f1c2568808e54bd276bfeb7374beb6981506e6bae6bd0cb1a896de10a4c3dd0365bb47574a2a0bbe8c331531336373e87275c261368f3547e95e46c,
  0x192b9197d6250290bde3c07ebb95b5485e475d5e26d2c5310e170308222850a65ddb572ce1dcadfb3191acfbb5fc501c74534bab4b083e57b28250f3913cb28f0e9f963c10d3e8042c2f7c225ec5b7f29af16df258526189a4b4eb9cdb9eeb607467782a08afaf6f97eef7e309895c311b663bed22c750fdc996cd0f35b0f0ae3b4cb23f53462bd435a2358b362cdbeed1d4a]
private def packet10x9QuotientPage11 : Array ℕ := #[
  0x15e821745b3a193dd8cbe3c5a1733db2cd609e8b88d927e2061ec391afa0fed0397e953307ebe89192bb2dc43dd3700a285d741be9ec7a95410ea9ea3b85d5b970a6cea5b648246d9c04c029b781c312b7b204441f84d69f507331ca729eed77858d344ab3318647f752235b4a1f5e8aefc67df74f56727ab0298a89d341814c7cc2b55ddba33d3f5016e51374a15021dcb1e,
  0x2e35e196a39dc4941bfd6f7b505877260112f152715d0f796ae8e2b7cae658c3875826f3b2ba3a61465b0a7f2048db18648a490c5d38b038a435e6f1986b3bc884f2de37ae6ff5702589db1371a3e1130eb55adbc6c46a099f6c8c084c02747fc50e139b25d13d00fa5c34cdc7127782a1472ce17dfa33c78e479ad243509eb38cbd51c6ac33a6730d024831557bc6ead6c7b]
private def packet10x9QuotientPages : Array (Array ℕ) := #[packet10x9QuotientPage0,packet10x9QuotientPage1,packet10x9QuotientPage2,packet10x9QuotientPage3,packet10x9QuotientPage4,packet10x9QuotientPage5,packet10x9QuotientPage6,packet10x9QuotientPage7,packet10x9QuotientPage8,packet10x9QuotientPage9,packet10x9QuotientPage10,packet10x9QuotientPage11]
private def packet10x9Quotient (i : ℕ) : ℕ := ((packet10x9QuotientPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet10x9LeftPage0 : Array ℕ := #[
  0x2b92d467408316cd74e46b852e5fc524145c4fb4506e2b02e6f6a47cd805155e0003ad009a41a8aa0a15bc94bc381ec3f082fd0f0c5a25bbaf834af784fe8ee9abc1cc15ce054fa3006ae62a9b5b9a14f3073686ecddcfeda09da7b8482c17a4e7ab0d46f71af6baa82fbfc68208258b12f5ec70d3c7f2f83b30ce3343c533d26d8a21c4ecc14aba3f313df898a9a85b0c6af,
  0x34d787878bceb2911296a7ba93083dd8b669b67a1186fbb232864144e3e48a8dd556bd3aefb1fad5ad41ed6260fb46c1d4edcc97b9aa9deb3e1b669f6e567e425d83d2c3bc7daec0ffc33bb72cf4c1a5d4e765253319322cc5e211a65c66b590bc708483e38573e4453a46d0b64498820560985a4a6f832379904376bb77e5549eb4962f2f8dd271d86e5cb8e1f9e7c9a6278,
  0x1ef0eb1a87e3ae483b5b3cac1247d16ac1d33c69b017e2a87651ba1c1332ffc84aa91da8a09c18dda36336ed9a8e92ca621becb25bfe3906247695e0c2290ab45a4be565792fe6952677f5f0cac80c4d1e83b46a52147d4457a283596fb02676271ea7594d3d41c0f12ae426cc22564dd36f8dd99ae5c7caad14f3c32509c0af69b926fc0be357dc59ab907f344590d314064,
  0x7e6eb83da86ee6cb3c571edd35d0a6ea2b6bbeb85485608a7600ecc1ab903a29ed91515e8a516f407103ee35c670080f6c4bdd39ca5d150d7c067908113a7bf4f29efa038fd5dc83a01ba79211ef2c5b4803c183a25018d55adcee73963ac630b3169cacd38df862e85989ebda33359add34df54217e4251d1846240a86b1ab10f6c22023ecf68d1cf71902e8d202e3ee623,
  0x3bfb41c7cc801d50381e2b00025810e28e6f90333b867abc88d497a913f9899406dc358d7b349e6236761e02cb7abfe9576c37699b438be68d305ca88917ead2847688f30c7b930315d981b8a74c672f746882cc845e5b499ada57baeb9dca9da6a9ec0f3762f8a77623a0cabe8cde75192d814639e5e417abafb2506c486550358b55d22344c8f19873e98a682e6ad3867e2,
  0x25f3135820ae2a61a0a4e463c6a3007e43011b2b4d033cdbd6fba1000038548799395d4a90bde7a33e9efbaceee9f98f2fcd82320b73a285f9ee1197c524e50b1621c2260d689d051e048d9b8aeff622f79a6e0efd58ae30c75d6e76231d6e367391d5bceb06f6991c407f7ec2f5091c28df9b3701cb31c55bee9f97a6402ab1a788361d6e182b1827972c89d636d8d424afb,
  0x1a9ae1459f357b4145e0685716c9feb4b9f3d01a589655b3335b315010b678bdc7774add983ccdd61b5e9be6e11159660a9a05343478c4ec5d1b88a4ced17823b591ff346240d084e51b75daf654eae90db68cca1d0b2ff1c54171d21441416bca76b51cf1a5e789551fbb9a8f8756f37a7d7d431cf5d91a452d116fa2e2005bdcef95dcae2913816474e2e39f206e0d10b9b,
  0x18d0a85dc469ee5ff82fbd60460057a51f05c4b2db10f51815a80e656ad51d2350184aa18366bed0c1b695ac58e8536da5de05e817254a2eec95dc56db5d6d0c279eaadaa39546bf434990b30622b7e269a76eda224a42e664890829ae720eed399d5948256124a8ea3d331d3de95d17cceb34940926a489de869db8d3b11f3b436a31cab30885b8866ef6a5ad8b53affe846]
private def packet10x9LeftPage1 : Array ℕ := #[
  0x2749d1e94a0d4e98cda5ec8267c7df6f84de357e7d8c7baf26699be8b9a7f623188d0dc64971bb2758061ddd014e3edcedb67628d507739cff69d215d9dc9a916df76ba9e04962f58555482782d0a0b600845d2991ee938f24824ddd923302e5a06f5d426266b82a000e895311613362d877a8db7e975bca860812296121dccd80ea55dfc342f103a95d692e9bf368994750b,
  0x1c2a11b90eb670d2d077bfdadcb950f91a086e3b5f890cea143305d438a29cb4e621aa13ba66bcb5908619432a369ed048ec73eaca237dbdc23b02b0e5e03886b3a8e141ce40c0f3846778b86232ec04d0fec5726d6e215c02931adcc937e7c08aea08095840570a82028d01538e278c8709362dacd82b01a93b56eed7c7e91fd2652b86aa44e60ea8d488631c78579bd785f,
  0x1da465de1053bf5f33a3b30db81ac949d9335c3a04b2ec2d08e780102a19724144be684319995ee9f25a6843774626c8fec20b8b48f969f5fc491894d3356811275239500e37c29d8d601d3f6ceaaef339f1a792f63504479d1c45162727c9d79c2e67e7120659208c1a2b8dcff254991df515b09e88560b9a36302efb96062416518c202ee77cc6e860917fa0f76db6d8d1d,
  0x1e1788ca09d0cc079b939d2ec797edbb0513cff1c453018fe3463c3d63b79ea53ca225cd63e25adae06854efb1fb525db266a1cc6b291369472fae6819bdda177735946776aef4c78cca06224c02ed7cb737af65ef44f4cc3facaf2e3185adb51ddc4f0b44757e355d141b5b7417336f26fe5632b8c6d42c79ed0f3e096978244f10a7f47e713a4198d63d56c94c4c51f0356,
  0x32da63fd36667daf6fbe807aab9d89ce53129b95fb6bc48bf81810811fdc5967378237b85052cafb2c2158745b68435a853149274807a8d0d120df2a0e35b18d16020b2aa92613db5d3d8cce2d0d37863e051fe8e2f7d1094605fa3520b994beca9ac89598bc56f812a76e9ec9923da9f12f6d00bccebb06e5290e83542927ed278619e482fa801f8f21b62f62a3e429747cb,
  0x296c3605ffa4590ef3bb65876153975d5c15e8fd24d084744e93f9201edef08da33f434750a4061164b559a2589fc271bba8c0a0a6a0106080f28845c1c6b809ecd6603188c0dc03b90b1a095a79d519e0a0814ace358530e7baeae9555ff128886e23387fe2b88a0da086814f5dfac62c33dfbc5018e34ca9d9f40af0d7272b5dbcd5b37f66c8b1da5e3af428337d8c3e3f1,
  0x3502edb19aee194ce801d8be8a64033e6bd13806dd741eb1e02f24f8af537bc83e1746cbcbd4e59c36d7cb7833b0020ad71a4be136c93024d95e073b62c2d4b42ab341b1b269e25807c6d7aa0f6bdb3031579d00f4936ae9c2c77195f53fe1b05f8d9385c8b27ea5c7d7157a9540067c6da04ab6cb528560b72214b965eeb8c5e1e0a9b9abc1babf2eb8d7f37d49218bf3624,
  0x14bdbe1bc2633c5ffa0af01ecc79045d7e019f7b6b9da1cdf8049824f9a66fbec43cebca09b24fcdf2b5de5a9ec0e5cde0afa899f9758a99a143d3762048ce48e9cea3bf815ece746724385d7f631a45d77ae7c0861b160e2bd306ce7a788857a632da32e166e52eac3503ca95c43d5be3f00070beb8a7815684b5c0f522666890bb9c8e94d158ae0b697395abc15e9cf38ef]
private def packet10x9LeftPage2 : Array ℕ := #[
  0xa97cad30a26f2fc68c3ab23abf9e954125cda4981adb64044cf29bb8158b5c6533f64a31b2dadcb97989bcd22300f079e67c77d861f44092f625c8f45828bc1089a456b697630ccf3cb4b1a92c96bd96c0d27b41f61077cac6e2f5610a7b42f2655789c516bfedd98a43465a90facd0d00dc88ba731667c7584a37f9baf838105f0ce8083010586406fa66cb4d3ac4420317,
  0x210ad32af3b72ca172d1473e50f537370e8aaa8339dcace476b0f875cfc8ba45c9dbc7e370139aedaa7c67a1c09f0ba72ad1456069139a40526d18f99663be4bb73949d195fc1eb1cd0a49ec693b7a4c78dc047025d2d6174e62846de6f65374d1e15dcc37d6c350d64b719cb3f6f143810d1c28a2a77a57b7dc834446a63ae4a5bddd8ec6f45ea6ed4de430b8bc83c65b1b8,
  0x19d22b2815077380b1f1ae8342038a9c20d55b873d1da510348cce9a263766728a4e2f9990d197b46f7bac7b0f6b7b6665dcfb22e75c4f20f6ae4df31251b65484a984ba90f2c47c0dc717d52995473d1ec4834228040c6f5c51464ecd1232d6c68aebb4aa5a3cdf143a52b5f6aa9f6ad674ae259bccea6db145b6f804b1812224803575c2fcf11ae2866eda1a91f54751923,
  0x9de912ba6a2c37fc09a702efd6c215bba6f48ec370b4ae6731e8fdf4906c6beea7c368e7e0978152858ab078f15a365355496ef99a40860e32b7b01213b2229aba2b44c2aa93c2f481b9be59527da4eb39c14932977cab56b1b11fad4d60d9b6ecc05755805184a32ce3c71ed07e38a2ad5e3f946da924ff2f8071cb112c16dd0840ce0ba02174a176027b8555915ed599b8,
  0x2e328073c2718e5d0e7ee24365aea43c59f72082dc2e4c0145948b263442379c8667c28514e0fc468d6546d9b755010ca75f54946a8e2c00081dfec37d56972d3bc5d0229426e58e556766ee11486a3c3bc2c4dca1189b2a9f3608af27ccc3072850bc797dae0abd263b0367fd8012b55a5fac66294dce9d287c3104a28aa7e39ebd2a3290fb2394143c33a43c8dd46510f74,
  0x136adedd0ba43d2474864134cecc71d520fdba2ae4dcf1104846e3bda6b9239aec55388ad03698fa7fbd63e0e3cd385679edfb3a07e6f6fb1b2d91fc87662eab8ac11cd48ebaab48c728d2d7ef648b044f63c3d7199fd76264f55fcba941131c3ade7cce8bceb5d1c66c57eebb5aadaa7c4c7de26f32ed4f37a81cb7c0c782c95020f3c355074c18c295ef042b4c76b3d9e07,
  0x363afae9c1a43190c5096e7d61b7660af56e57531bea4df057340810366db532cc0cc2bce8c05fdeba2addd63cb4d2e5aee8af27976d40ca862874575de93ac1fc7bcfad6d4dde886a145f1f6462c1d187f833d5d65a643fee7cb50d66ba509003749915594b1772c1583a7bd8eefecb4f84ad9a075bb76a2def035252d2bb39484a067b4902abf365884b82d59a092c47b66,
  0x972924441688b41d36e699e1f68603e18c01d7675782682add485981b58db83bef5dd9d9156aae4de4346f003688d95073e4660d1c2fe279258d65c9c03dc26faf0dcddadcf125e6f7aafa07412de2e29c5fea8531bbe06c6d0da5b90e1e0aa60a1046459d3f46cf59ee3a1303d6f48a560ea191359369139e00c79f38c6620cbecaf72a4e1f519723a5bb37b0561701cbf0]
private def packet10x9LeftPage3 : Array ℕ := #[
  0x31764a8ec7aeee1443960153b4e8de7392fa8504c8f5d17883a7d676c7dc262d51a05da94389131ec5d680e62ae804d9235cb102217a92923e50ef4a51e38c5f8307f304c94b44c62dbd8f43a8ed2ad8329d5528cb4a1713a23cb0acbf900c97cc734f4b0ec68b63dcaa62ea3a5c8933efed91840bed3f284dd78b5e25c769076af6bc2e54387d3489a93813439033768f4d0,
  0x229ca81e95bb520df58798a15cb515d56e9d68e87ae5bac10b23d1022e3948b6db2356b5c080ac147a5080e0e580f9b2d5b8bc681aec018aa029259240b4ab4874eb1e765920ad09022c129410400626d211b8b4b1039be736463d6e37b30338f3120de249cfebb3e82b6ed9ba8bbe9b424d212e9775fa70722856b2fc1719ab498910537083142a334e433a8f9d829161e23,
  0x373f45595c36bec3d7ea14cce1b92cc45c411dbcb5f5fb8cda1ffab4b70106f4ddee05c146224b9c4623de3aa1438a5507d0f411e123876c68f7a6414fca6744242edce1d611d6518fc0e7e68be343d22a7be1cb0873370555ac01860a34dd87b8bdc13acb685d47b0476e28382dbe8677f719fb0c461a059522f5f87b58530bfa3c13d6134cb7bd5702598b69d8a7a204b03,
  0x187d7c7dc90dacd7fbe8a3ca172d045fb20e87a6dcb10e1a613ffa4f4f8b039216c8c85c3b7b1204a36020230502f1a28922f074eacd6522245162b976f6ed60181dc790a86ec0188fd6750299cc646e1b927c773ce3497367b331c7beef7c02c1531af2ce98ee61566ddadbaab2ccf503f0eb075cc1f64220daed06975da430d3198bdd248a89b9df6749a9b0137f035caa0,
  0x1901acdd709446092aa3e822ea7052e8286d695506657d58cd70c2ba9d80ff1da6d9551fcd3051971c9cd556d2f72efb9aadc358d1d8762b9f847459cdc8d5af21195b9e89e65362d092a8b8bb470f45dfb538c9734c29144a195c6e8f00d347f6357f03b76e506b37b18059f93a611acd7c1e1444b0cc9f13971f3496fb1a1de5541ad26107ebb06ee27d76835b8eeb16d7a,
  0x15a5332f95e2b07cce246ab831c4c97694d3a19836dad31db8071ac49ab0f81c9f8562084ea80aa58fbad3a36147a6ddec70a6b2935f0d9885d7267cf79dede6e74142f3d0ab0c8ffc26cb80a232bc8a4352af839a548170fc0ed89e9bb1708056e16670c5d427fc30bdab9e1d12a91b4238321896f56215699cdae6537396c26697b542078edd8ec8a67745c681f7dbd7a,
  0x140061beb7d2a33bbad8d868d4a6de9ee0f416daf2cd09503d9b5c53ac8b81bebcb39c1c96be5aae5e26b18d03666a570eaca446e0cb2f57d463b8ae4c77421da6916f33a68824278b3a5714034c09a82d0d041bdd975514453b73403835ad01bfd4812b5dd286aa07e08a651e3bf333bb764c84d3c38106f4c29bafbeb8a6abc60a0befd763bbc0a69a47416f01c19835373,
  0x188541b1304f0c24c93fbaa9489615c125fb1d909bde229f7719cab82e60706c2ed3541f2918f87a14b489e0536ded17bb611060d9a92330065ac8192dcfbbdbf56ab9d7b4e2dff90f17f50c0449cefdb7c760994cc534ee07dc10c7d2879ab2d0bc0205dc2a59f2007542e2adcbcab96c015000d7b6eaf628ed9ca01c22fcd663b9e8519c69ddd48e3a1a9f16dbc186de437]
private def packet10x9LeftPage4 : Array ℕ := #[
  0x2ece15c0e2a539e7d6f484bd1c1367346a4ae75c83a786317034eb9029f1a2c85f1382af6a3a9f0d53dacecaca534a025282c097d6829a24102d425c14069a3d2e70f78f4d2aaad5609aec7ba702870857ebbd88881130df2fa5e623d6acfe769be81b3acb4cf0a55ac45ef9d5b6c6d5a8fc483175590b7eb8595c1f9fb807ad7661eedb5e7dfc56d00c4844ed6c235e28e1b,
  0x2d4977d91a89fd950678dd3bad14b515a5182c0ede03f060abbd52fa706087542e0fd82bc90ddafb95af173639b3bd3ae0212331bac332ad43d1bdcab4ca12403138cd937af8bedee768272372cfd79858950f3180d25ce037671322cf91cb6d6575b3abd9aca479d6e703f8c7f7ea8e9a60cbaabd2f7e965540362af9d3e13eb51b519f4c79869eaac4aad9425c4e01f0a07,
  0x1c17a40c875cf75a99a2bd452381c76c378bf5519193d0cd6e1c9544b4568c0db87dc93573422a4570d2b67ad3ff32f5ed4b4263929910e7e5165255e2558beb845f029bed3fc4f20795dbc33c4161f91b68a1874e47ca506afceca0e8f81ae12dabae6f7382a99f5dd961d4d385b9446b737816da6054b848475f50c2e47f223a7d5faa7ef40881b9061c813a26bea3d68a9,
  0x1ead59f903405d1b993c8c9ba324c68f45f8d2a72f4184c51366542fa0b920b88ac02a07db49ead2f3a79c4b3179a282cb5396f26acb9fc628c464b42361c686c1b91ac46192e02d4ddbab1600cbf0206d108841b462d020d4fe0f12aea3ee55a77d52ddbd6b3be088d6000c80ccb0b53a6f2c6662285c3919833e7b1420fcd0fbbc9772daa7f7cdf8114124a90782a19b492,
  0xd10fc1b1af5ae2bebf2cfb5c296669fa1904b2cdb1a1ea0996d0fdf9847bb1ddb9e81c32a49cff0adb5c1816f3deecf489a05cc76a26cfd931c4acc18954b7f0bb9818b7cb904a061ed8d9d1cb01e4ae5cc4d9a4a9a8f6faf8d171a888829feb52f3e18f0d956614b6e5eb776b8adfc6ed20259e91b159cf5a51a722df7d073c6d6b1cd781cc11f1558c9f0ca1737663c1ae,
  0x25192550f3aea410c19758de4c31f4cfde6ef418f0f050b79c7614bf6fde2d85e6acd4be987699d596ea90214b0acf1d3bcdf84f90cede9639e04f726315770d2854a226854ef8ab3341a9ad7801d5cf5f559db247225219b440b109fc409a9885d9d4217302c6bf188b3b6c66a89c27db2f4f829d4b62eb2c4d5e6cb4d51cb556f9aeb460fa2f018bba9d6986a2b52edb37f,
  0x3bea82ecdcbaf5073c958fcbf3492b515e1fc0ff37cd1c1268152e7e7a7e9d03a5ad67cc0eb4225b01c3ad099a771687e41b1e0bddf92a3bd555fe6c4d5716c286256b11638f13bd670de77139f31a4978b966c7fca0e1a6ac61eb0ae8b34d7d78354bee0ce731a9fac493188e78089d81771ed01f93aebcc634d50dc8038c76d8dd3a455af23440f93af6a3286082a41b227,
  0x4781b6cbc1a2556e14305a8b436712e5762013132c4e5643f508fb8be5784388d13a95c7f95e4b1d303f75992f361740fbd564fc3b1cbe0e6bd5f76776b73e702083ea83a9b50ccb357f010270f6cca6921f0d3f0a2249c1cd8d85dc12a757a1e30f135e7c39b38318bab835ea0871e5d4647316bb1899a8548a37c1893a9dd380acf6cd6a4fe7266c678904f19b20a603ab]
private def packet10x9LeftPage5 : Array ℕ := #[
  0x233f925e64af818d4257d0027a4f700598b83f6c4facaf6a6702d25907719b8b29932fdd4373284f0a3df99797e450aa3e10d92486d122b1481f7143f3929d8bce83757f2bbb34f3adc3dc184a1ea0823a26aed79702ef4608c75f81d205a8bcc94ba6aa2d130e21c4f06fc23be311a208dce6b68b20248aa8b985477a79f67ae34e17e9b638765df6e01bfe7f6f2de7914a9,
  0x3b965b4e9f6118e4796f5c36e2fb46cc3309163b1f6ebf2f6e6001433d7d9f0ef317986438f6e13327b56e9d3aa21f90fe512cf96fbe803b45a6fc3e72b2b23c1302dc4c146d94be676ecf92b53993b33dcd8052cec7d84977012eea3175d51638f26d312f4de8fe8288453ef4a35b7a06564900d792f2a49d6b8f69d5d8bb113a15aeead2011a89ab3c6efae4c9c4f61e513,
  0x74bb3841136a541541518438b66b3d2374dba258f4ca6301512aa16f712f529a94cb4c8071779938a43f8a0368787d2bcd2e2a9c9419898f410e95cb519bd61b3e6dd2b6ada8e5b3f278251ce14b46ec88c13d342f5fca9977d1da1cfae43dd280262b8912c29e1e6996226c448c647ba72143d162e33273e3ae8f8d84f225e8e519c47c36e132c4b7258bd61ccab5a41a70,
  0x26d868a4a4b1acc832601b44beb8acf48b4c6733232644731068634795e881566e6101ea98692a785b66d2c2cfda294c0c866c7ad4125f7daa2c56d69057dd3c86e33e36ed3e2ece45b6a2bee29fe05b44f0c1d849353baceaee60949bca84e9eeca845d5b194a9ede0cfde7126d7498b063ac4676a88dd7ed2a62ea61f095af0e48152b1614a1e13c1878f1dbb6b5e034fdc,
  0x10967332d244c762957d122bdeb57b0da576dc7a7ce46cc1c025478e5a00a273e8b2d14a43b487b1b46c8a38bc946ad60264667c6edbb0e1030aa16d6efc4d46a9cfe2c56ba145ab6aabd1edd3a586c6db15c428f535a3bfe9185390dc29a56a598130792f2392b274dea11b65522e09014238537de2de051e8867bce623d587f887b60ceea57c46bdd486dc03b08ff20b8c5,
  0x186b3a68542e990e781171a924b0397c30ef76fe078f56c0105192e8c28a81a16848ba705efd49aaab117197875995b00d7e029d103e5daa822b009058522f30d38dbbd922c4498d5042bf5a16e3d9675a001fb0452b7de0debc62db4ca5f3b76471e5689b116d4aeaaa92d39de6bfa9395635b646f040c20d8ca209b9cb39641aa8667bc6b2e0c95a8f6cd9c642e6e710840,
  0x24d6987707b65a5da794db66e449599f1df30c538b2f99860b8c87e112b7a074a4eebc9bd6682e5c415516a9abfd0cea76c0a5df6b992aebe1d7fb6eb6ec219a34c9e4ea7c032f215d5c4b5b69be5b90590c20036b9b42ae471693ead1b654f0f1046bdd8fb97f6838c2baea3e9516f647a2925b4aaf1060c145a9444e264c06b2d1d7498a4bbf3c8c3b8080c20468c3034df,
  0x1f9fe01c56b74d16491b90a9dd5f11704da83dbae997a3d0bcc1e2e95011234481cbb58820652c2816de722621028d0e3155a0e723ff8b2342169cd8855ecacca2eca82611c60ba748b76dbba70ab764f6a1a655287f730facf06306286e5524d8d295d779e3c8b8b3c393b577be18864a860db0c6ba2dde7935c1d68d1da097c5ca0d5aa608a4ed7c02326244c227b665927]
private def packet10x9LeftPage6 : Array ℕ := #[
  0x18574b095a0753519c2ba6d6fd10aca8c2dce6c804d649798cee625a7346d88ac596130d98c8278611702c375326169e07afee916f96306147b78c0ff2c289337664d6a60950db9e8cf219109b3a0383b8c22441d20f16b80b082a51e6ce75876770ddaa3a70125d77950cc764de8f0513536003ad75e09874dc6cc2ed41f227d3f0c0f8ee9dd83ddf9aae58d9bae619ee488,
  0x8bb93b0f7b5558fbac51bd24b56bb5691176f4da0a96dd8f903f2e2ecc3805581954f52f0c0603a187d6cb1133afa6b9872a17d8fc5c2ed26b5dd2408288b774c0831c9a3ccb425d1bd130569c2165d170380c9d0bc53be039dd8f187d580f052e870dba4189bdd458288692a5184b500058a353fc0993e92af89f49562e2c3024d91312db9ed26145fef02e6dd053c1c6d7,
  0x69fb7ccfd4da0b0d4ba37dc47b1b276c55a8a50137cb1bdd973d8b9ba120e7004534915cd30016c6625cd9f96ad976241c6474131ce38de23e6e09671c707742db793746d5311a4e9a1ca3b05344cc16daec7ae59375336de36649e5040b342b7804b189a068713f88ddd808b0f5554e441f125dcee3da5f72fda90e1e9ae9c46071bde890beb3259f14cef631b9d2029924,
  0x27b58d74c594d701b992af86e1b2fc25e1733cac060ee1eb5579350cbc550e08459da5bce0d97a3b2385dafe37325bf500bf2956839b0c3bd20c5263bc865979bcdf24fd27800cb4e00a8898b889f7441216a3d16e7252f6c0ea0b40d3344d24ce9c09898d1f9858610c1ec16ba205c502588363f65ec6b5959b32ae6d677f5e6935b4322f4b13f06fb31b5f370d9ef3cd409,
  0x1307b6c78db56120e955184b2740d22261a5f4d2752b0b721d51e51f589d440e1f417afa96e9347b950b0eea9a5005678c8fbc6b63da0410276dd9bc150143de530ee99d8f0da7293de8e41a41fc217f541bf32d3c8d7c4f3db326e7f02e054936933569e5c030e687ed3a979083832f734b87b44c2c45100bb4f347807e25d713e714b01bd1a659cdfdbb362e304387c856d,
  0x34976f977d72f20283a298a3266dd081b75b39e86c25696e34165b263f591eecb75146422ba3486058738e92ba903357e9177773c8706993033ceadfdacae5e65f128a5330ba516ddb0b773f8aa3c13809c8851eb60c61a9e39dfc32632904f64d94de6487e92682e6be0de2deba22137433e379fe6a451a95981d7b8eed558a3ac81fc084abc0056a41c1d1907f441f40c12,
  0x1844ee870c3be54dfa418e1af4ebf23a66ca9b33a32b22422cfe3c37bd9d53492d4dcbcea7a8ca4ba8284428777635cb7deeb29982beb6a147c00c12c798dda4ff74f3dfe8d29060df3a2da03ab5f837bca6d8653306c5beea9664c360f43b6d16181c0f42920a3d14565b7f03396a6799846ef1bee292bcb43859e40461898008e2c7dd31070c6469ddcdc7c3f6751a92a0d,
  0xeb019c0b90e855727192a1245d7ae64a8cda5779c84010068d7897f39e1c106037be73b23b6183496215e060aff110c2b21888171015b2747b63b6a0a836f53af2d138ae42035acf2c4f154c09ffbd4f9d57b6fd834189e0c04ee677113e475d2f9929728264492d28f98758b4d3d0b0bbd0158f37bec6118d8240776f731415736948de085dc1f2450121c32b11574ce76b]
private def packet10x9LeftPage7 : Array ℕ := #[
  0x86ea01b2be51c101a28591768399086772994a8dcac667bd4250582bf75cce3806f6c593c0e914fb93f140cbd25c205a5a9f24f33de422e87d718b798963185aae0feaf8063eddf619b42b8a5016599a2e905ab9ec328619c0f4e6c6126636d5d6361d0d15d2292c0b43e27bf255f0276a3456f3268acb6f85ce2c52dce43a690362221035266e7ab5511198f064554a4b81,
  0x2b81603a86adb77b52b889eae5d82ed7a923ed454bcb5316931e3a21e03d4848e81289cfc8e3b20ed3d3daadd16e959c393d0b40e0fba5a1ebdabd36a7f49afd1e173368ac250cfc0a6957a5ef1867099765f550a4ee7d3c37a730c11956655a50b522cfdae4f3b16abeffdaaa36deae4ddf8d7aac49e5bacb570b2376d6665d6863153001886d44533617353026d88580c9e,
  0x1c796202343c19fed043580154c51c098ebf2def52f13206722e00750591104a88b2c375676b3772f7b089a3499f6888c2153e085513da804fe64541635c65a5ca06f08a1e2e84f83dc4ad6524a2f10da27af15ef108bd05a658443725a44a93a38fae93375da59d9e2f619210d0b8a913b092de85a85b5e88e1a93d606d00d140b51152f41926c542803cfccd5d31821694b,
  0x2a6a23577460b0f1da293a9b5cb76788879510336bd48faf646e7ad0ad79c2ef7c417c8b4b2364c8eaac92d2454393e0f71dc76c05e6ba44a46bee0a137e42839981b1413544871347a7480d870fdd3bc0e918e8f0757dfa8c7b0190adcf7aa0d26897ad005343180bba22cbf1c9a235f9c57469334f415d30fc56c0fc80982cd49978245dccbc01ba1e3106bf26abeac2b2d,
  0x30f47e25a8914b7fccaa38e0cc5d6348aa878708ecb54a153e6c927aab7a7c26277b0ebf3d4569057c65ab6e52ddd3eb4a7f0eeea55a165590597cee58775c310597e00d2e92a3e28dbe1872e6c81c48111e048dab0f45982956840d983e473249be6f99a90ecebeaddbd474bdf074b0ee7c5f3ee4b217ca9756946ba977068359afddeda311364f0dfa2d7023ed20eb9abe4,
  0x27fb990636f6e4a2f887da465907b2ab8b3cc4b142164ca95ccd11083a8d5a642eebe282c128af5a77d321a4c79c1c83bc7a707fb1e111648fd260cc10aa5db522a9b0edd68dbd4b600bda089284392a2f40745d3fb5c72aba3317d077bc3147195dd2aa123f5b1b304aad270100c385b84a882307448a03b3488274d5dcca22fde38542579db360f10da171c16651fa049f3,
  0x201a87060188e46a06fd5598ffb0170343663a2315d6f255397fd21f24add3cad4d9075a6b68ffc32751b23e8a8d4fc302448e9a885b3807b6b5edd74efc41f8e1ef64b29e8933ad25b2b16e2d1200293e8eb32fea57172845e1ee09586485021c1260455c63c2854259122859d1ceafa71dad24280c9e5839adc561fa6066f012aa0cf5df76c6a1dd4f297f27089eb88d81e,
  0x1d8b2c5070ca1b3d09780e6f889f652e24b19fb863aa357a59cf6f02c9519ed340645d8c8029e8858015ead46191824878566b711d296f68ee86db898ea732cd32a9226abd8ec05f9bc85e15533df027d77e9e8c5ac38fa889c3f9f5b9d9e472b280f6f42ec84e2c4ce11709cf4e96c7b7c50554bb061b186531b3ae82f195f0a733a783197db0d3f88982dc04d42860161f6]
private def packet10x9LeftPage8 : Array ℕ := #[
  0x28800a66d0a619de242dd4270fa2793ce7202896279b424ec1e11d571a81f602a0cd954a42b2f43a68569535bc700fdb24b21e952613039c0824ddc0a95add5002dbbc01bba5880db8025801ee08c3306c90eac02553d279e6bd11d3180728655a8d55ddfeb6fbaea6beaf5325d0f655b413a02f44152f45b44d5a7383dcfb1348571d0e3e6c8318d4f13ba668d0591a50e1e,
  0x28893d6c113364bf99b37d1dc155b23c251a55fba10eabd818d55924b90d5ddc72c54e766a19d5964109315a29c979cd3837046a05117396950668b1515c2b76f32b54458e7f5009292b045470e4cfdf99e5d940c2088a01a99c3de6b0f209a90ccb17b0487763715b2d9d41f64d7cd01c3e56b8986d92912e54f0a9b053d293a374ba3a4d1bb268161716ae962d840dca10b,
  0x2f5cd1228910de7e74c033f28a86976ee43c6babb56a236a2323238537cc52e932e38d79a04e8c825c3c6be44415597b7523e85e96d179003d90ec21a153e9cca633c8c61e932d2d11a7759edba6d68d5d8933dc052f650ce069f1c0319963e4020b8963ce2a6b22e2dd8140f801146f7becbdf0bf79f567506e4206ec552f979764b2294463c8001cb118bb7ee48b280d166,
  0x5d6631736b083373f7b27e476a159bb82eee7c2ae558ac2e4fc28c3d7b3f0bc240e251263c3b5b9b5af8e4453d356e203332592fe2b7f880efcc6bc6f90444f1ce77b19a0f9f9d0c60b6d4b06926150cac5ca02e6df393e4a7573a5f9432c3f1b23711cd463a456419624cac8d469de37b398450d44514874e0530cb6b4f03e537d34f18847554457853a518ed769d5e96f,
  0x52a8701658ae752143f57e3d9b0bf2b47a5ef1d5f1495ee6286c2c06f501c5a32448c445e6e1f447fd983b3144efbb9c36bf4b5d7e20abc85c9c2c1ddcf0d5d464142d3107818b5a5dd24c5fdc71af1c59090027f0fce4f937ab6c3ca908e86ac49fc4ca17d14a1a68f05b3a7300417a284cc649f2db58b51771b71a27d09e6998f005f79e6bbc736ae1305473550328f64a,
  0x2c9c8dc3340f11e497f260f599732633e4ec110d77a84b1b26468b4359622409d5b7b3c0c925e89e1082c44189175b23e507b6f09ad8bf3346734ee0b33a5c62e6781505fcf20e92453481462e3576e438f7c194ab9fec8e00b3b8eade6356ea0a296351cb8ee0997988df584c859f172d9b9bbf1e2fe0866bcf8b7731cdde0cbbb76a938b7457e8f20926868ae6cd0982e57,
  0xdbb8b6ec5491a235213c59655d5856c387fe26ba809f4288dc928393bc40ebd9a9e269aed145879e75e7362d70f5656377339e88382cc13804bfa2d8ada3f44fb6850968d94b5d91e32897c6a2a7221973d63209ae0351cafed0c890666422929e606cf71945b766b1aa1db98e380c94cfabd59ffd8e11b454e4f0519fb1ac521429f359e2446b6edaae9217c634c60262a2,
  0x28c7d04845126fa21785eb7e4cb928b68112e218509622d3df67c4171e847c40b0593d6b0a7936e7390f99b0c1c1f86698a7748049536347f78e0dfda74bee7e00b3bd397e19ecba25a720bdf0e2df12b3aecb759f4b0a3d6bc1c5aae11673ff6c3213559d64f3cb5dbc48584200209ef39fca7c839cc508a23f1810b11a8c93ee52a450d904261239450b2652330ad3e6906]
private def packet10x9LeftPage9 : Array ℕ := #[
  0x1e46506cf58a8e234adcded33e4885ecbc67001a2914c85d5dee3183b025646d50aa0cb8df0e9e11b7bcc2f9e7170f53066b3bc872c23235386f68e4e7c68f603b093d625c387accc263f43a1f43668a2fe76ce65693845eb820d875114052fc16287c8e144b84c8320cb05b230106ddc5c07a3a348eb08252762a901cb098d35a8f95ce5d2f11f8307b9c3e024b5a07365e,
  0x22142af725b55541351a7672b21accb1563f8a9881b2705fabad0fcfb0d2554dd83c39b10b10fe683d0fbb14b5b42cae4a99db95f4d73d6586c2ed2ebc2ac98ef6a3cfbd46427881270a7f6e53500bd1de52d3e28aa09d992126ff798c53627bcc357bba661a05f7c539c968441329e3d40b5c1d236fc15bf9bab7e74daed1c0a82fb27d7e7458513661d5b7ba9f1c2556cf4,
  0x138aec07b8ea62ccf81f7ef60a80ad4fb6e314aab059ef61a19a89199f3423d238aeb7b66dc4b3c1ccfb88ca6c9d4044dde622fb3c259a06726bdd2f5559e3c5b66355be3b110b2dc59437de715fc3d5396a415533b880d6619e1e86ed9588104c19780f307b82d35130af62d889f371f138c29e25f85d3a14e967d15253a916b2afcb605e7b8b9fe67a51e9e58b120460e74,
  0x14b3842d275b906f3452c92cc442eee8b96d013660ca2b992daa6ab26fe9851530fa0f0e357a5c144ca64db5a1aebde16b987374e2578d5cf31d0e39992a152a37e6710db963d54f42d4ff606941facb76eeec2ad786d0528c5cb0b01ece6e3471a3a93d6505a17c53f6f4bcdaa8c04c56ae190edccef439063323b4d4abf283b2e2e20c2aa7790d494c519706c93cd896dac,
  0x2ec59f85a6b994748e08b22b1245de0de3b46b3d3c0643b0ec6edc6380addc43f6551e193d3bc1d9dc18193d69e1df74319f7dc0415ed77dffad20d62147d9cd613a17229b8df8a82e546a02b345deb5701d0c9e2eef26bc1c3c0849af75c84b3f9a27dd40dad9b4dd305cb031192a457cf0ef4b684605053a7a34cee240b03408ef7b744ed91a2472ff846a02c28d742b714,
  0x403320ccb80cd4f8e2d40872e0cc1a481624e0853a0832b70256a9ecba3e50a7de93b101a1dc67aa70f5ea70629363c96115b6c6c0d3403009ce415ee24d1e81c32ffd68ec220c1c40ebd8da3e8b6b8f16f0c1bfb5146ba1588a86b3d9f8a49e5a219e595deab9c80e8dd3864f2f9d150265a1f02619c570289f0fca340c2b86662748c9c02daa1b0a91a3dc3c9cf85554ab,
  0x2edf9272a69d032e0620a0c206c919198b2ead9673932b10641143bee92871a292a85e01a95dfa243c2240ec65571da899a871db968c983ee2279e3c883381d2c2515e5c7c7ba83b723b62e4bd9f57b2365bb45718344ae96c00266211b75da6979544609746fb3b9eac70654b3bd0bb0976410d595e9ecd635a9fea326bb5288ac2e1ffbf89ae800ef48558930c3776f12e5,
  0x1835dbaeb4e2ab10767583f9e73a4307f117aaef822289aa915e12cf68999d6a4f180fc83ff31318cd440944ca38f55d6c294198a6815b508f1b22d944616bca33db34d033347759fcb44163bb565fc492e49273260328bf6062b5cc4af1184a63571427e0b8d131c24162f72ea98588a48de8dd29eb53a4e308e5dabb90ff17754269df2fcc1c21d61d336e1eaab3998d742]
private def packet10x9LeftPage10 : Array ℕ := #[
  0x12615cc43e21ad03d4af45d333156c718edfb3ad4ac148e04e0ae294bf3cd91150f2947ed3f160e99e677d6dab0d13425b468b383a97bc84e2e06b5f474daee0a4b42e122a6761580e06d62c9298940d51667f53f65cfdb043c546447324f9d1b3eee234f25dd1758d772be2acd1fed3045dc5f773d5fc4e166f447eb1b1bd103be8f1603e567396f4b46f1284115f8fdb228,
  0xc51d9ebff523c706ebb221e76ea74b9270950c421d5a11d68541ab0aa1db81642c8ecf37279b2262426edeccdaa00b29a72af456f7ef7dcef4c96e918dfca05039e45901cdea75a5788db8f7934d74ae30b566defa6c250322507ad1c153c8ed0f44e837c72bc1a4eb6f9a94584d688f06072665c797c3e5b9d510d0dcef0bfd3f5ddc6300072f06eec8504392a80525ca5b,
  0x356bdf1ec65abafdb188c5c436e988c67b348a38f5051b68d82370afbbc984b9f26dfc8c719e2c5655ae773c5b16740abe82460d48de6deb5f18ba3e68b17c61d4367a3cb914aa660525d7be8853757b922420648b1fb008bfab5096e65e13bda98a82428105af1d42b2345122d40f1572b95a935cc819837db8dac2be02d839d374dded3583dcd2c2226434e054d7122a5fe,
  0x288aa09bdaf5d56487f34d3863737337d78b86cd597561ef8a03b70bb13e95815837007e168edc15f06354e054fbbb71ba9bcd9ce7d522c81404a17a09821cd43fd1555291a42d715da70204a8e7a12913261c02eb160dfc7f4a2b0c2b7d196dba6f876a001c683a2dd85b2413a5f464ea472303de82f85b131551faaaa93141cc85e5226f51051b2f3ab71f2690639fb58ab,
  0x185add40162b3062930c1bbb74025e084a3aa0d09e06efe8a647b63734a192abe538f26ebf3e7a651a90c3949992c934921f296fac6c0321a339a519f8ba14eb9a70023a5b8a9d26f851dbf0f663d5a25141588c348725d4ab4f3fc0a083470b0119b9a36d3c9b98c85748becd9b4d9ee4771dc1b0e0152e98291d3c45c526363c84469383c6f6b4a7a311fb3fb0bd7075dcb,
  0x392426bb3d714615a2531264113a9437428bc4a938ed5940fd606679268c38c7f653d1fee6b75e15eb927b5a3378b1329f584b103816627a061830dfa117528721b7e8b0c845b29e467c3c8f61c85b1e3851c143262c3d70835a2cf6abb34d2894e141f8f5de449ee7c6a23bcff6d31f5866e3d4c5a84047825c6d08847aa77a64878d10571ca00e7aa998846d6b5db398189,
  0x27e8fea04b46517392521d801e223eafca6b92d96a50b65d96e182c1c59dce40939226d3c96992642ac4f771b361c4dd4118618c36692869bc76c58d48a9740ba18c14b5d5a38442d0ba3fd7fc88af8d52e732e9b1979c981ed3259aaaee556598f73fe75e62fab1072bd7928463a85782ee4bdde0ca282ddc75593589d7e30b3c90b7c9baadac229fba337356f165bbdca83,
  0x2f2478a8c0df1a5509f2a15092455190c6ea4e6f1c4cbfa944566850c33a89cd78af1184318bf3e56ceb79b3c03f54e3a6b024f9cc8321aa89456661250581f6c701bfb83430a49cde738456debeb68e0e2df867d61d12fc76ae6ea6fad542d90f56ab8c5a972a08e4337b4c181002dc0e58abc49051c8ddc681cb4d71fdeab0cc58018af7b6212f0e6d4e52587d788405cfe]
private def packet10x9LeftPage11 : Array ℕ := #[
  0x11f4af8dc54f97835172e41489d91852f83a4238923553196d16b134fd59590806ed7812700e6ad6a64434d94e3efa1d8588eb426a164543cf2afaf8f8b71506cac0cb38527c3cbb1bcfcf4cc9e84765c3d09be44ecb280fc0446c9d0a6df80782d0317bdf315a86b6344d711fd75a770855c74901012a5d81e2e905fce5c75ff14f231393324e097b8b496db1252bf6ae0d1,
  0x11924761b6a2eef218ed096c3d2aa37df0fd722d9bc54b059517c3fc2d5c8bf497b76f1d17aa8175343113a6c4690b6acf7508f5a4f2e6f29fc534024fc3c0409d3b3049f5234b8d385a3f4b6a7e6291bbe4ae5111ed336ddda3732d3645c5f5446948318633bdacdf21004b2211b80c20c698658e6fbcd695dd2986f035ab8dd3ba0bc1057b6300cbb62f6c7bd4202df4c66]
private def packet10x9LeftPages : Array (Array ℕ) := #[packet10x9LeftPage0,packet10x9LeftPage1,packet10x9LeftPage2,packet10x9LeftPage3,packet10x9LeftPage4,packet10x9LeftPage5,packet10x9LeftPage6,packet10x9LeftPage7,packet10x9LeftPage8,packet10x9LeftPage9,packet10x9LeftPage10,packet10x9LeftPage11]
private def packet10x9Left (i : ℕ) : ℕ := ((packet10x9LeftPages[i/8]?).getD #[])[i%8]?.getD 0
def packet10x9 : Packet data 10 9 where
  shareDepth := 4
  quotientDepth := 7
  phases := fun i => packPowers (ordinaryPhaseNode i) 9 (data.inversePower (440*data.colors i))
  weights := fun _ => 0x100080040020010008004002001
  rawRows := packet10x9Quotient
  quotientRows := packet10x9Quotient
  leftRows := packet10x9Left
private def packet10x9SharedAt (index : ℕ) : Prop := packet10x9.sharedWide index=encode data.radix 90 (data.scalarRow 440 index)
private theorem packet10x9SharedFrom0 : RowRange packet10x9SharedAt 0 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom24 : RowRange packet10x9SharedAt 24 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom48 : RowRange packet10x9SharedAt 48 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom72 : RowRange packet10x9SharedAt 72 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom96 : RowRange packet10x9SharedAt 96 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom120 : RowRange packet10x9SharedAt 120 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom144 : RowRange packet10x9SharedAt 144 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom168 : RowRange packet10x9SharedAt 168 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom192 : RowRange packet10x9SharedAt 192 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom216 : RowRange packet10x9SharedAt 216 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom240 : RowRange packet10x9SharedAt 240 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom264 : RowRange packet10x9SharedAt 264 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom288 : RowRange packet10x9SharedAt 288 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom312 : RowRange packet10x9SharedAt 312 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom336 : RowRange packet10x9SharedAt 336 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom360 : RowRange packet10x9SharedAt 360 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom384 : RowRange packet10x9SharedAt 384 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom408 : RowRange packet10x9SharedAt 408 24 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9SharedFrom432 : RowRange packet10x9SharedAt 432 17 := by
  unfold RowRange packet10x9SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet10x9Shared (i : Fin 449) : packet10x9.sharedWide i.val=encode data.radix 90 (data.scalarRow 440 i.val) := by
  simpa only [packet10x9SharedAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet10x9SharedFrom0 packet10x9SharedFrom24) (rowRange_append packet10x9SharedFrom48 packet10x9SharedFrom72)) (rowRange_append (rowRange_append packet10x9SharedFrom96 packet10x9SharedFrom120) (rowRange_append packet10x9SharedFrom144 packet10x9SharedFrom168))) (rowRange_append (rowRange_append (rowRange_append packet10x9SharedFrom192 packet10x9SharedFrom216) (rowRange_append packet10x9SharedFrom240 packet10x9SharedFrom264)) (rowRange_append (rowRange_append packet10x9SharedFrom288 packet10x9SharedFrom312) (rowRange_append packet10x9SharedFrom336 packet10x9SharedFrom360)))) (rowRange_append (rowRange_append packet10x9SharedFrom384 packet10x9SharedFrom408) packet10x9SharedFrom432)) i)
private def packet10x9WideAt (index : ℕ) : Prop := packet10x9.quotientWide index=encode data.radix 90 (packet10x9.quotientAt index)
private theorem packet10x9WideFrom0 : RowRange packet10x9WideAt 0 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom12 : RowRange packet10x9WideAt 12 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom24 : RowRange packet10x9WideAt 24 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom36 : RowRange packet10x9WideAt 36 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom48 : RowRange packet10x9WideAt 48 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom60 : RowRange packet10x9WideAt 60 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom72 : RowRange packet10x9WideAt 72 12 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9WideFrom84 : RowRange packet10x9WideAt 84 6 := by
  unfold RowRange packet10x9WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet10x9Wide (i : Fin 90) : packet10x9.quotientWide i.val=encode data.radix 90 (packet10x9.quotientAt i.val) := by
  simpa only [packet10x9WideAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet10x9WideFrom0 packet10x9WideFrom12) (rowRange_append packet10x9WideFrom24 packet10x9WideFrom36)) (rowRange_append (rowRange_append packet10x9WideFrom48 packet10x9WideFrom60) (rowRange_append packet10x9WideFrom72 packet10x9WideFrom84))) i)
private def packet10x9ReadAt (index : ℕ) : Prop := rowOK data.radix 7723 449 90 (Packet.scaledAt data index) packet10x9.sharedWide (data.digit (packet10x9.rawRows index))=true
private theorem packet10x9ReadFrom0 : RowRange packet10x9ReadAt 0 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom6 : RowRange packet10x9ReadAt 6 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom12 : RowRange packet10x9ReadAt 12 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom18 : RowRange packet10x9ReadAt 18 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom24 : RowRange packet10x9ReadAt 24 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom30 : RowRange packet10x9ReadAt 30 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom36 : RowRange packet10x9ReadAt 36 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom42 : RowRange packet10x9ReadAt 42 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom48 : RowRange packet10x9ReadAt 48 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom54 : RowRange packet10x9ReadAt 54 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom60 : RowRange packet10x9ReadAt 60 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom66 : RowRange packet10x9ReadAt 66 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom72 : RowRange packet10x9ReadAt 72 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom78 : RowRange packet10x9ReadAt 78 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9ReadFrom84 : RowRange packet10x9ReadAt 84 6 := by
  unfold RowRange packet10x9ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet10x9Read (i : Fin 90) : rowOK data.radix 7723 449 90 (Packet.scaledAt data i.val) packet10x9.sharedWide (data.digit (packet10x9.rawRows i.val))=true := by
  simpa only [packet10x9ReadAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet10x9ReadFrom0 packet10x9ReadFrom6) (rowRange_append packet10x9ReadFrom12 packet10x9ReadFrom18)) (rowRange_append (rowRange_append packet10x9ReadFrom24 packet10x9ReadFrom30) (rowRange_append packet10x9ReadFrom36 packet10x9ReadFrom42))) (rowRange_append (rowRange_append (rowRange_append packet10x9ReadFrom48 packet10x9ReadFrom54) (rowRange_append packet10x9ReadFrom60 packet10x9ReadFrom66)) (rowRange_append (rowRange_append packet10x9ReadFrom72 packet10x9ReadFrom78) packet10x9ReadFrom84))) i)
private def packet10x9InverseAt (index : ℕ) : Prop := rowOK data.radix 7723 90 90 (data.digit (packet10x9.leftRows index)) packet10x9.quotientWide (oneAt index)=true
private theorem packet10x9InverseFrom0 : RowRange packet10x9InverseAt 0 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom12 : RowRange packet10x9InverseAt 12 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom24 : RowRange packet10x9InverseAt 24 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom36 : RowRange packet10x9InverseAt 36 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom48 : RowRange packet10x9InverseAt 48 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom60 : RowRange packet10x9InverseAt 60 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom72 : RowRange packet10x9InverseAt 72 12 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet10x9InverseFrom84 : RowRange packet10x9InverseAt 84 6 := by
  unfold RowRange packet10x9InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet10x9Inverse (i : Fin 90) : rowOK data.radix 7723 90 90 (data.digit (packet10x9.leftRows i.val)) packet10x9.quotientWide (oneAt i.val)=true := by
  simpa only [packet10x9InverseAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet10x9InverseFrom0 packet10x9InverseFrom12) (rowRange_append packet10x9InverseFrom24 packet10x9InverseFrom36)) (rowRange_append (rowRange_append packet10x9InverseFrom48 packet10x9InverseFrom60) (rowRange_append packet10x9InverseFrom72 packet10x9InverseFrom84))) i)
theorem packet10x9Good : packet10x9.Good := ⟨by decide +kernel,packet10x9Shared,packet10x9Wide,packet10x9Read,packet10x9Inverse⟩
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
private def packet6x5QuotientPage0 : Array ℕ := #[
  0x3b8d882c3a28113f6589c770499344548d915179d0fdde1111bcac60113e89408ee05500b64ea5a6b98ce8231cbe6762428d65d3457e5154dfc5fd250294a1610f9d12cd2a804b0ec18398afbced47e6738,
  0x38b7af78df248607a6e4bea999806ae67d1ae8f05b88953a654c735d56ca5969a5251336be45a7c706d879133b01d3f91c4d3d3f46b39760bd8e83ab2c7fd7688ae42d43cec4a4206159884839ddcf9456b,
  0x315e0ec691751e3f369a1591989310a42a451a6463732b67ec5b9ce151f1bba2f51d47e1ea392294a24fa34b51ea19e6387b9a6a18cd313dd51cba630ca48f4b81891fdc9ed54cc6aad4d3538a7236c6fdd,
  0x1008749e460211a8bb775cdbb7d355b622124c2a66b1431f09c746d9173e903c06c253096e63cb88112e12e1cbe2634bb0db318a341147acf129ba5147dcadeebca1ce164174a51952cd5a13e4aec0be741,
  0x2ed70aa6c619041c4c4377f934d7ef4bc37abcdeaa7dae7390c30346fd6255d76aed93da3d01db70731b9216611339efcab1294a355aa382d0bcd4bc4974a3eedf04f95d04ebbb638155c18e2032b1a4783,
  0x2350df2249b214accb2e3e79d031612c1dba8ed179ae5c7bda11535437ba8585f74ce217a295fffa3f292a3c4689c9c71864524805442da3f227189c8024e24af694d266d016bee0e4f57db4167e9003a47,
  0x27f757a42f0d5333d39f0b2b568006ff11f54e5a38a48baf807f699ae5b4c02e977a9b5c0175fac78575cb8c0e33436c43a390a57b0838a7669b62eeeb50148995bb985705eb23d4ec443482146cc490938,
  0x28eb278365e2c93f51342b075a7936c66057aa42353c13cbf4034aeaec99a237d58f37e581785ee726e7ed16c2426ce7e11b0103e8bc2ef6e48d3329307879e57ddff0408435399134146e63f046d4f356c]
private def packet6x5QuotientPage1 : Array ℕ := #[
  0x21ce5349d44055327934b811123860f4a239cb78da44a0b0b44b88ebbad346d0d7a763c8c32d12444b0f2d0ff0557bbdb9d87be5e490f1c0137013699b2433c50b55d71ad691c4b574fa4b1c5941654d19e,
  0x23b76166dfec10c32dd64ae35720836600936d0c67afcb62a164b3a2f08477b9a61e18a879935148d95661a4102f63273fceba14de13307873363536032e9cbb893bca11229fe359b936c6189a2f19d27f9,
  0xc5abe0f11b8b4a5c67d4d185b449b88dea55d8259c4dd1a81340ab4eb3ea00d5e410d3cc401a41e5ccc64718aec39fc8025ec95f9fb44060c3c30974cf66a24bdfbd2a5a88326ceab53db3cdb1b711a03f,
  0x36f132b9bd2c881a00450045b68ea41113a699c01d736bd7d8c2e85239480274920d208646724983cb7829971731ce4e48bd9d978ebd4db05825cccd0b77c28f0516be11db2b27ec50ec638bd2fd8e6c6f2,
  0x2bc805b79241e66301929e1b38d44d59191df68c1cb57e90cc50158cc0a426f72e39cfdaa622156f1c96acc0dfcb304de65319f987a57530f23238a9512bce5bf8d22b94b67340ff9fbd9410e3ab0482173,
  0xd3b36db559880bf1ba4491914307eb83a218f0426e4256d19bef2bf9cbeea41494176014e809be25f4ba529955c4acd5d5d77422e46d6902435b934c00bcdc62aa24a35122ed10e6a8e62599d2737d2081,
  0x2d673a245cf3df561c771419a09b27b618b662e5b094de49cad8019b317a645773924fa075414fc08d80fadbb493552f4782ee8946ddd5794ca64dd3fbdc2bed054d641d3edcf1240de9c689d39b831dd87,
  0x8548b7ed11a4a5bcd3c05e57ac2a64d149965b82b0ca46d4af52222f0ab7501901da95aac66b524bf24b30b5286a60526703b5ae5695592ec71c75dca23c6050c00477df0144b1facc1a04ab0c3769fc85]
private def packet6x5QuotientPage2 : Array ℕ := #[
  0x23ffa8536193b161e9e5a9054eab8f6f000ce1847de3a2c983864ce60af9c70d65cf527bdef43587a0b6d70dbd0ca3af9b11e2d54c04ec9994392506e3b959f47c65031544d15de4acc39350a35dcbe5ced,
  0x2a95495b00bb5f9580da560488574d2bd5c01f46ed82ccd7c74fdf0f1df73dea885cdc85eb83a0a4fe385ddef362c42c4f16073af3c557e0b0b7ba6fd5b7da4687c7adcea51d00ebac72997010e516baed0,
  0x93836faaf8f9ac75807621944283ebc88c057f8ab4d859542b5f2451b78b038e590f2ba7616473aa62fd2b3e33e1f7a7fe38e7e2bc02211623222638a0062be679e0acc6b905a4363435adeb55058545b1,
  0x17d6d4b17caff6a6956a21cbdbb17f2afd0ed8708221a364da0694d84d32bb45933fe5313e80b1e6388c9349bd05a8a21f8b721b9789ca4c88eb8937fb48d900094c740669f28564db40735c64cacf145ca,
  0x3c4cdb32f5224ada8a62210b3a24b1aaebb30ac1f667bd5c02b893226966e4b781cb6b57b0a99d1866013c271a7ebbaeef85591da5bde03362c1382d5617dbc858ac27dc6b20769d52d0678502dc152e56b,
  0x1c5c308a818cc1d8d416b53357ef2255ca9ff5611834eea12107534f4073794091bda12024b49674f71dbc5685a25691ace06e476a0cbc57940996e3bc913b671e32fcd7a5683dd8dad8a194de579d5fb50,
  0x9b14c616122a9a3ef804b854c8b9455e316ecbd4ba6f54cc1671d8aa325ea9e6d0a68835681019c304ef1c1910690917b8d523167be4834c73491273419bddc08a2516d036e455243a7eba27602eddaa0a,
  0x4dcc9c52e577a6c16f21e5f80778fb10bd0ac981265717329789508290737aecaa64273f0ae1d3903c89addef640d2eb86c61214e7f4c182615be6810211549fc9e9433313a2f1d7212f63f29cae5b154c]
private def packet6x5QuotientPage3 : Array ℕ := #[
  0x1b1d9c8dcc4c0df3f207dd147d4388c628a0af6097226f24e5f0dd9addb8102d707a9bf532654b362f0989eb2bb6f68c23ee31a4af4f0f34a6b60d3d15d9a1bb7bcc69322cb88838cd21730dbeee33317ca,
  0x312e61382246e08073a04fa276c2c655f2a5b15e863811726614a2c40a903066164b7cb8683bedabbc1cf68ce598aab918233bae1244198af523915f035d9bd05d23c73bad09c3d57bd89bdc0cede3a1918,
  0x27367fbd22d7754161b5a4147b8751da668c6492036174351d6463fd43e0a502fc3e96acd2397df6cab5c21f27d893a7b6c6132ac370e8d426e7f847cce2e8606f8ac3797e90b22bb528d6db3025da6de2a,
  0x4b5294c483471dec239c356d044fb3cc4f21ec5d7876a41140dfbe178fe6b28a2ecb5aac99645e64dc6caf24b511fc2c96ca8bea2923cad9352b0773d60dce0210fa1b67087b27fc02214627a6f6c227bf,
  0x2694f77b8b1b9e7b37fcdc353ffbdfd9527e01720cf68e93fb39dd960022361ae1d919a8ad7b1e14021189f723c13c1a3b66a74774339f29206b1395583e2b5691562835017f457f2f38ca96e8ca19db811,
  0x2b570fa60b15f150595b7e07168625cb2d41988a54a511ac573c16cf638ee73c399931461918463d483be0240d04f44e4e80bbc719b72a2cc1f2b53935db6e2cbdc54b86e3aaaa4c1f1671daaffb7c544e,
  0x2f0fd1b368e355b41ba6dd171f8ca881d77132089c45962ae6d6e3a6e5688450adec11703e632c84afd6be44cd554ea24f8d852653ec9b04b3e9c2c2d6b95a126952172b994be9c7ac4c62a6a8fe069e99a,
  0x1d1762e22c654e22f4d1d3f1d19a5e677c2dc20d2dc24279cee203a383ac41df6f7bda8f36645b013cb188ba00d90c0e9ce9c923e5ece262cd3fc34374302ec4001d2913b6e330b015cd19a8ce67595c2ed]
private def packet6x5QuotientPage4 : Array ℕ := #[
  0xb4f136c7ba362564cf9db386b92109bb114d0024df31fb3bb2f2f22d2f54946c97cfd74109da2b911415dd3c3ce3e67d9ca117f2432c308758afb72756d7cee086aac904f118b0813b8f5af3459196cbdc,
  0x1eae1ef964692b609cbadabd722274ee284ebd16182e7f6e425691e186214b1dfa9004a7453f7267aef149fe647ebe56df821c9643726ef1b9bc4ca84b3043749f4c908c1d809da13ed8b0d6ed4100aa445,
  0x213fb7ec7eb52e3ccbb88b80b9675afd397d56266c74ec9f608baf18dd5042dcc063ed65eff17c53411a683b4a293e9cc47d5ec3adc26ece11ad4c61b317cb82eb045d591c600af487274e3043ee353a6ca,
  0x1cd3c596e71dc73cec903a45d43052e58a94d5b03596492af44fa2f77bdac30b52601ad5a066be60e47bf1641a70dc1575979adb167912397faf50bd426c7761861d8951b8e0013abe5191e8b738cc6b7e3,
  0x16b8f7d2a5e140d1bc2ebedc9b4ced24c5e26dd3593896c1cb9b55eb5e6747cb2ca7f6255a76ececf019298df616dc75f92c111ac5dccd83c493eba1740dc4b6014abf218a8adc898626da6522023461b61,
  0x2dd0e5768b534acfb68ea242a0464ccb554aa28c420d8f09a256a7b441b799bb899b255baf08f339d531b1e50399a305c7e110ff0555a491b244bef882ab1654b559bb822bf528214abd42d162e77bc09dd,
  0x1d2802209d08dede6360914c5d305d6bc657b0ad4a6960b53a3d67dda43206a8c4e7505786b8e85aaf413a00b11a8765191f1c11e2a2dba55744b2eb657f888bddbb4ce2be933ebca064b8b4775240eb373,
  0x37c4b2fc18965a5c36a9446b99ddb631fda1314735a46d4de048a4742fab409b25f9baac654d7b99fed1c994304c1624142ad9b94f678324a99452ddf122ea5c5da5e12da6053d86c39d4c89da34dd0a5e4]
private def packet6x5QuotientPage5 : Array ℕ := #[
  0x2fbba1111ab2687acdbe7cd078eb8edb22d96afd7c0a256b33d5eb912f91e96d20d54b5d3e39316759711796f2e05bf9c90d5430e07331707aca86b59d12b7ed6f168a4ff388c719a89b919b8bf8937af85,
  0x1009ab67c30cb26487e08fa1928f5b5275468432b357b6900a1280d988d40a81b47a501418414d44e6d1b185d1b4c8227c097855267d3ea666ef78fc3bf192129d17c67d175e3f2c2f224101a90c67f0393,
  0xab4513354ee63832cf2b5d3b042ac5ec254f2514170c1be7f51330986ea6df81979bb4e373a284b98c1caa66ac0172f124460e4a31fd4a770994d21b1d0470acff42c1664661a1066da763d4bc4cdbc24a,
  0x38a943722fb5a6ce9cd35f0a7427bf0453ebaa638e4bb587ac16651408a95ace559be740f0c5f6f2a7145e35953110b20981aa4de47402b287a6cf42202dc3585e878f9ae00bd01691e053a14dfc604209d,
  0x31bdc4d15fcb96ca71878c41e40328b77ec4d0c0ff3741939c629fd50642cd2b2a6d408db17024501f6c952cbf078e589f465a2d8e87a3910149e286d4e7a4b3c30ee223fa865a3f586fac3b01a86055902,
  0x17fd05de94522718a8b5c04cd9b66b36aa08aa3c4fb94e1d9a41b1ee103d3223c66bcc32b3e6b5d69d77fb15d0c374203647ed033022026bd70cfe49834d5f4bbe030b6bc6908411d77186b88c355390054,
  0x19c28b4d61882db6af3d624f5c049f75ebd5967343f4f14076a789d2bf17c6f654fba9920b6f0577e6e18522aab7867154761023b2ff8c7ea51da578443b72a9d64a5f46ed22c04852f70cb392e0f085306,
  0x21c838e62f35d48ecb8fb6b21189810134ea3d6612a4ed8f9a96e2df94743475c25352c75f39edb17e6ef3252b9327728c668a10e9c578fa41934c7cabc725d67c7bc3cb441e3afc2bf85ca89f1a1685b30]
private def packet6x5QuotientPage6 : Array ℕ := #[
  0x2e9597729c5181dfb71a0f33b8494baf50f26e7a657b06dc47743538bb39ec41d877a1d20d363d026097deeb5c280017426e45c2b0bfaeecc140c60c0a8d1c92c85ba25b7d5cdb5b7825ccd4001e79be12c,
  0xff60104b429046469e25a031aebc3bfee1f35e6ff8ae8833553538f6fc1e85a6c5210954e0cc338704f30b369fab3a4d7a74ee8f6c52ff0ef5392645ae86bdbcc4ffc1027bbb92b3767580398f467d1df3,
  0x2e951d679edec6a3259088b5ade0956d717531baf2e5f1c2568808e54bd276bfeb7374beb6981506e6bae6bd0cb1a896de10a4c3dd0365bb47574a2a0bbe8c331531336373e87275c261368f3547e95e46c,
  0x1f963c10d3e8042c2f7c225ec5b7f29af16df258526189a4b4eb9cdb9eeb607467782a08afaf6f97eef7e309895c311b663bed22c750fdc996cd0f35b0f0ae3b4cb23f53462bd435a2358b362cdbeed1d4a,
  0x26cea5b648246d9c04c029b781c312b7b204441f84d69f507331ca729eed77858d344ab3318647f752235b4a1f5e8aefc67df74f56727ab0298a89d341814c7cc2b55ddba33d3f5016e51374a15021dcb1e,
  0x32de37ae6ff5702589db1371a3e1130eb55adbc6c46a099f6c8c084c02747fc50e139b25d13d00fa5c34cdc7127782a1472ce17dfa33c78e479ad243509eb38cbd51c6ac33a6730d024831557bc6ead6c7b]
private def packet6x5QuotientPages : Array (Array ℕ) := #[packet6x5QuotientPage0,packet6x5QuotientPage1,packet6x5QuotientPage2,packet6x5QuotientPage3,packet6x5QuotientPage4,packet6x5QuotientPage5,packet6x5QuotientPage6]
private def packet6x5Quotient (i : ℕ) : ℕ := ((packet6x5QuotientPages[i/8]?).getD #[])[i%8]?.getD 0
private def packet6x5LeftPage0 : Array ℕ := #[
  0x28fb4d4961c2f4935df2da2710f0c61348dd5029d1b9efcb6c2cda80da5281391ed75c1fa2e023f19abc16c511f83b406c0583d7341102812989d380c8712f18bafaea470dc8bf719507d510198f0998682,
  0x10989ec496c32436b4b14191f7bbd725e0e0a3159961730ebe4db6987a2d41e476410d84d3df24b6736c8ee11ed4aa8076e7c9de3ba72b38d1f27afb6199dd6edf9639991d10552da24f0b1bbbc348c8238,
  0x3c455b507f4fdedd380dcb51dced7ec2c9a00121f02fef39eb90b0753134dcdf0d525a242f62a284191545ad322062b7972f4d5f787488586445396f4e244d61df4d3da6722281b4be6861e7fa1ba25f5a6,
  0x1c47e201450471678568448b15f0d8f269ec3ae443e93c56c033541bb065ee50ead3c73674b837592fd263c2d3d0e7d27a6a323755276f50fd433e862bb72e4c75f3964c70483f9f7b6b4b26bbeba1a07aa,
  0x27025f4eb90360d07b5ab390af7b116a13cab4ff2c216b1b7bae13ba37b03c89e285f2cfebb25ea5c481c2e3bf3996af19d609c69bde10b45e02fbb019b4293c19b963442916c2848d14fe1e547f514daf5,
  0x1ab75df4f0d69ad4e0b9d75cb355be6954946c967a0f7d7ba9409ad0919dd40303882f9426bd510b3d3b09e9da03b787565d9e64a5c827248fc4c298c6f0cf74cce3b815530b31ecfc748b9d21691f838a2,
  0xae2d85a637229410a0f4c1d84f74aa7089eec0145296b6df9cc4c4e74faa4c6453f784c0c385680038a958e32c202158679229018bf4369c4a985d591333c5e6fcc306974a05f1c27b109bbd7328c67ad7,
  0x1ecaa6147f1bd906a4a9098cdd33a9bf3907e41666db31293ea24d547810d0064dca8b143870434cc61dd56a14b01576d7313e08dbc6887b309357ad8cf1d56a3374079859ecf2a1498bfdcbd5f3e07277c]
private def packet6x5LeftPage1 : Array ℕ := #[
  0x21ed44b5c814296d287ea3751d36e0c6078743638eb5898bc1dea87616c0a5b99686fd91b1a6a33b820cb1c377826ddaf6359b69d9ec5c8eb0c114fcfb1b3f45fdd7ba56fa5a09a7a57c450afe433aa79fa,
  0xf813915e932467c1bc7eb9c546353987c92d82a492d533fc28af96bdab847db74a9561f0b13586cab060288e73094e71348f0b0a9a8a082dab295f7f6d766617889e7dbf0b9ce533170a47e42f4874d10a,
  0x22860e958cd31d3592f2c47d9dccd3ad42909e3071bc52603e7c58e917146d1cd17f23edd00c6923e0a32569d491c5b069cb3a09d3894fe74e80bacf54b96ce06ac2807405ffb1ddf2c8390aeb6227c4856,
  0xefac8c92309b89d1a6f9465c86024a0fba5704b3feab13406835e792fde2b20b801eaf36c96256a84cefdcad6834b4b1103e91130b465161402a9010b235c73319753452187bde43b1ac48ad74f4619036,
  0x12802b346906e464865d436e0f563e1773991ab3c1881e1bb2ba675db0fb5b89aa9a09ad42c35daa0569f5f2daceb809a082d97420f60af3f204bb46147502da25c1c9cee5ca48a69ed38e733edeae37554,
  0x31f65935fa992685c90d4ac6d347d3b6de3ddc2861ceed9b1c45d3012758b519d22acf2b2f0055d4395f435c0558dcc134908636f8e17c23a659ccc1364363a72536259d7ba0762ae18b58ae9dff9260406,
  0x2f133164aead70d67dd513884f9cc5b28737c623b92258b2240e4844caed4cdd7b2ec69f83bf6b072388006c91d619c47d65acb7de96c3b4318c2de67cc95ddd785e78f417d10b64edd6b3d6776277bec28,
  0x2af15780cf36cc01caaf77b166a19639896b51db430bc9017f598f9da27637d1211e0719a915234dc327971128d043a2a7727ae7a48d51903bd13311bd714e7a19e950e656e71292630ad838aafa44ac933]
private def packet6x5LeftPage2 : Array ℕ := #[
  0x105b8e43ebb1d18e47a811e01bc32b926822f7558c3b3b568117252ec6ced0600b74b3590cdbe464582d7d77e029bc3d03c07d29f4d663bbcac3a2f198ef181f7c4710971cb2755b95d76aefb1f26111623,
  0xb81d9114056e62cd94add78d14805b0c555c59f05abee90572eb4c876677ac1709902b631017090018e65eb90d3784cf15f1dfe08bb9cd50976b7a319e3c2253fb32aa892f45f60f7b8cd3744e9a078bd7,
  0x446c63bcc979f394722863eb6dbbaef9cb5f6b11a91ab88e2c2717980c3ada96ee1b2cee602b4b65b08573a7692cdfdd61f4b5fa8a7a72f05b80c734f5e9bfcc7fbd60ab58816a870512dd19734c796434,
  0x1e3cf25f53265f0781516a634ca63b75815cca4083046096bb8a39e4c9d996429af955a78de10a60a1025097828cd7b7a1b925a6d73c7a8c98b060f8b8160c610d379d6657c503de5aaa1ec780ffa479e6,
  0xc9144aaae18e44b7a6c62c4a27180ac5429392f050661562785cff9c9a52633cbc2c90930437f5aae46d3d340e3a14a52a2ef7921192c76e2deb005781b4838d0d23155766561fc65d265498e7aa26998b,
  0xf7db15c3c9e0745eef891ceff339f280c14e8991e1a29edae003a5110324868f6cb933013b18254f4ec70d9d3feac5125357360e89e633638e47734d77fcdb8c04eb5c1596e6f5fb05706b97ce3f8ec070,
  0x1f22a1d0e25023a4e5e473dcc9f15fd87ab259f13cf494c38040a29e5229576dcb408a277354709880101cec0002a2c44ac9e4453231dd73196ace4f4d3961587a71d86998e5977470f2976d85563c29d80,
  0x1c5e468785d0bb2eb96823cdac2dbbdd605fabc8f3bafa37735eb9e48b968f5f71578c3b4d58d723668886f7d1c3254bf38c21fe216d77aef992f926b01091bef539b9095b30b6f5362c9b9085ad7900790]
private def packet6x5LeftPage3 : Array ℕ := #[
  0xb14929aba5d5d5e41be2666676c7577220fd68859fc4d2086d941120571188636411b56bbd76384e7b2cc8d553c572d002cba828d76882d22a077452320eefb867b4e14016d2df499d732307f7da1a7d2d,
  0x25b04352f03d90e5d1cc7a897a4ecce320a564848f7b53aee28e2705b2a55bf0b1b395f349997097535f552db35c218da767acf8901601f05ae9caa4b1e019f085cb274df4bfba3ded0a1366a62b92cfca7,
  0x3196d0153a0ac850440f47da27e1fcec03871d3e21d119da5ec47114f9d37eae02ea7c4d648b94a71ab35d0ac812e212a76b3e5befcb77da7fde8d4f8a16ce6a7573585b49ce1e81d63a7daffc719292f3c,
  0x1165c4b3ca7563a68e92a458ff38fea59b96d744ca35bd779942e2bb76fc1eeba9fbdb392fabdad5b5550907d600034476dfbbee2a743d582826f0f6b22bc799b6c7c942838f53d2e793a9c8352759cf6b9,
  0x345f2293066e78709d0ee69f3f84997ea516e78d83161d42ef72a0e17bc5a92147353a747c847651aecc5540668dea1a990a724abadaa60defaa5050ea98d6ece2535f84e3d84aac4ec42b31caadad91a85,
  0x357ad9cc2633e9bc83d0d599976faad5e18d0d6d94178f6dd53b85b580139552a14e460113791653de641e2408adc7a6571e4cab66220f39c72c8bc443abb4e0cba1877f2580beb59738892f5280060f00b,
  0xb5a012356a7cdc3f7752b433deb17e29e002c88ba7b35c7fb1d04508c4acb44f2f780534b5be2cdef8bf575072674298de04921d58fbeca43110a2c19119ad41e061186677c539f2af9ab526036cecbd00,
  0x34df14822365c1f7c3e90e792dfbe7635b041384fa63aec4fc15ab70221c794c584cb577c2358eb9faa12752840c8a61da2a3d91db563ab2ef28a64f4455ad9d1249624750c2dbfa687576b0c45cc3342b2]
private def packet6x5LeftPage4 : Array ℕ := #[
  0x22e880536e12f862d9efda3b864b9627eafc73675d55ec4bde98efa37edabad308625631d892d1a2859c65f25e0432123d71ca3837fe8c5a6abf15e102a6d9673fc6915adb0bb87d0192ad83c986442e4a6,
  0x369775c1ef20f2dc6c5489dc393961098ee7b65c83318ae3133387058c11fc1292ea020729be116c9a5d906dbd6c88644278353743142141ab6acf4c837dc903362bda33f7e2280fc177d83009862ff33ae,
  0x3b5ad48180e25908c37ddf4e397080255cb97144ded153d62ba1796bc8a4bb9c9094b26051561ee30ab2742211c906a7a8bffc3d19a6b63597a0e8d0c09bc24b737a9d72fbd556b1579b2d9e725f9155b10,
  0x2ed9be5c5f0ac0da4d77ac5522891a8d55e8bdb42c90d886224e76f9a592aa5be9c75cdb6580ee810927835540247fba4d26f9de928480ce20229e5a87c8a1754af6081849658573138673b17c331fc6268,
  0x853bd988a169dd1064abb83e65e036907a2767912c40a9db97758996db9d1c790fc580cbade2ab4f9d721a808c9e132846940890f7b9afddb57a1300007f04f091d0a97e7a202a6016b62c18f1acb70665,
  0x4a69e744f43fda45a62c36b39cbe8e78e6560016b187e7d6152ac659b1b66944ab4902cc893346d86fda7492d1e272b1097c1d18e1ad23911cdd21bc7d5940b9af44291b655b6d5d27912790c159e289f1,
  0x1fd3162ea273fa976c13360c7bf69e16d379c4f72ec6dd9bc2e44ae55cc45c6194d3e2a6b923d3f0b01232c069ce82f0d3e98a731758d509cbec449869d6701dc2c7a5213eef8f244732d464870699e73e3,
  0x21a9d1a3e4bcc921ccb731487d8cc0b1bc0c50aed3a2ac21ee6d6bd4b93bbc81c3489ba0e6d43a93a1a5a928ee5d196076c0b837761f6a059e4b1af6c0fe09eaaba38fd9590dea2bc1c711648541f0b542e]
private def packet6x5LeftPage5 : Array ℕ := #[
  0x212942624f4837818e42208acf6ca05b8d868d33bdd7d21c54eda8694f7ba5be88e991cd59e01f19bcebc070da25678b31b1d2a0deab30b32a8acb09a0b891999b852d53d27cd5ee6ae67baf6bf031322e5,
  0x2f856d963e0e7767f7761885c5a6e3a320db51b6296059c0a73feb2ae0de0737d99988ef2245aec26b7c92b4945a50751e8faedf8a851a61abc5243c2ea56891ca11a28f270d0034e9fbf107c1c3358f98a,
  0x1be7487ad21492ca1468399662f1ca17f5a911d90a8f819226375c923505572a82c451043e633d9e337b7bc754c6a740933edf4ff91242756bb990314dbc3d0b412bac7f78a6668b41b4eb0c1856d2ae439,
  0x2f4716e53db0dfc05550816913cef87822dcd5c75ea46092ee30147c5846a941d150041a48e92828e9a73c9753b8a3e56820f593a9f01335c1d93de5019e0a23a40ba2119c3713e03740b03b408f3a0b8b2,
  0x241cf9e3ce4cb351b3f1e24db463402f2118ca24f905d42588a3a676cda399c1ecb09a05285d72c0d28cddb8ab2bc4d66d6798d31ad69c9a36f3690c5522eac74d5cb255d2875e05b471b81666b71d16031,
  0x267956f3646c511c0c8582e336a25a5435c9b4bd117cf3cd40565a4e0b4c629e2b9647735b02966db5c1057d135d21f48e66d6b3abf27394f1239d6d548d7144c14e55d719aebc59d238ee77f9e0a4e45c6,
  0x3aecf7e447cfe215c81f0480fc8f71c93d3703bccf5327ea9f4d8edb11717d3cdd0e614dc6e8bf9e231a606b6d67b1880e78d3818ac3d3b6c7479ba59c7e0200cf650692fe61bfd12bf2ded6db9078a9cb6,
  0x2d7cad25809eb444853045b16b21a4da06ed01bfc2720ca758b087470770a8a13f98e6f5b4ad8dae03e0fe0c2778b9f813485a194a07ccabba743b6af2b7319505103ba3e74e053087dbcd107f55dd1e66d]
private def packet6x5LeftPage6 : Array ℕ := #[
  0x13f62859223aace2c64a07472fbb5537d095af820a9b47082ae9b6160fc53ad356baaf8b03a632caa1cac39735175a458640277ea99f021d1e1550452152da5dda8cc03f0d0e071f342ecb0c503da3ae039,
  0x1906a066c53ec66090714c674a0e1802c241963b0899edfff165b0189bd126b24c4d98f6f49f62822d10c20f5387df2d85776be11a4a74b90c4b4ef51227d27795d60743b5d4e36336129995de59d2f466]
private def packet6x5LeftPages : Array (Array ℕ) := #[packet6x5LeftPage0,packet6x5LeftPage1,packet6x5LeftPage2,packet6x5LeftPage3,packet6x5LeftPage4,packet6x5LeftPage5,packet6x5LeftPage6]
private def packet6x5Left (i : ℕ) : ℕ := ((packet6x5LeftPages[i/8]?).getD #[])[i%8]?.getD 0
def packet6x5 : Packet data 6 5 where
  shareDepth := 3
  quotientDepth := 6
  phases := fun i => packPowers (ordinaryPhaseNode i) 5 (data.inversePower (264*data.colors i))
  weights := fun _ => 0x10008004002001
  rawRows := packet6x5Quotient
  quotientRows := packet6x5Quotient
  leftRows := packet6x5Left
private def packet6x5SharedAt (index : ℕ) : Prop := packet6x5.sharedWide index=encode data.radix 50 (data.scalarRow 264 index)
private theorem packet6x5SharedFrom0 : RowRange packet6x5SharedAt 0 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom24 : RowRange packet6x5SharedAt 24 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom48 : RowRange packet6x5SharedAt 48 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom72 : RowRange packet6x5SharedAt 72 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom96 : RowRange packet6x5SharedAt 96 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom120 : RowRange packet6x5SharedAt 120 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom144 : RowRange packet6x5SharedAt 144 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom168 : RowRange packet6x5SharedAt 168 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom192 : RowRange packet6x5SharedAt 192 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom216 : RowRange packet6x5SharedAt 216 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom240 : RowRange packet6x5SharedAt 240 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom264 : RowRange packet6x5SharedAt 264 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom288 : RowRange packet6x5SharedAt 288 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom312 : RowRange packet6x5SharedAt 312 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom336 : RowRange packet6x5SharedAt 336 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom360 : RowRange packet6x5SharedAt 360 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom384 : RowRange packet6x5SharedAt 384 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom408 : RowRange packet6x5SharedAt 408 24 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5SharedFrom432 : RowRange packet6x5SharedAt 432 17 := by
  unfold RowRange packet6x5SharedAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet6x5Shared (i : Fin 449) : packet6x5.sharedWide i.val=encode data.radix 50 (data.scalarRow 264 i.val) := by
  simpa only [packet6x5SharedAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append (rowRange_append packet6x5SharedFrom0 packet6x5SharedFrom24) (rowRange_append packet6x5SharedFrom48 packet6x5SharedFrom72)) (rowRange_append (rowRange_append packet6x5SharedFrom96 packet6x5SharedFrom120) (rowRange_append packet6x5SharedFrom144 packet6x5SharedFrom168))) (rowRange_append (rowRange_append (rowRange_append packet6x5SharedFrom192 packet6x5SharedFrom216) (rowRange_append packet6x5SharedFrom240 packet6x5SharedFrom264)) (rowRange_append (rowRange_append packet6x5SharedFrom288 packet6x5SharedFrom312) (rowRange_append packet6x5SharedFrom336 packet6x5SharedFrom360)))) (rowRange_append (rowRange_append packet6x5SharedFrom384 packet6x5SharedFrom408) packet6x5SharedFrom432)) i)
private def packet6x5WideAt (index : ℕ) : Prop := packet6x5.quotientWide index=encode data.radix 50 (packet6x5.quotientAt index)
private theorem packet6x5WideFrom0 : RowRange packet6x5WideAt 0 12 := by
  unfold RowRange packet6x5WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5WideFrom12 : RowRange packet6x5WideAt 12 12 := by
  unfold RowRange packet6x5WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5WideFrom24 : RowRange packet6x5WideAt 24 12 := by
  unfold RowRange packet6x5WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5WideFrom36 : RowRange packet6x5WideAt 36 12 := by
  unfold RowRange packet6x5WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5WideFrom48 : RowRange packet6x5WideAt 48 6 := by
  unfold RowRange packet6x5WideAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet6x5Wide (i : Fin 54) : packet6x5.quotientWide i.val=encode data.radix 50 (packet6x5.quotientAt i.val) := by
  simpa only [packet6x5WideAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet6x5WideFrom0 packet6x5WideFrom12) (rowRange_append packet6x5WideFrom24 packet6x5WideFrom36)) packet6x5WideFrom48) i)
private def packet6x5ReadAt (index : ℕ) : Prop := rowOK data.radix 7723 449 50 (Packet.scaledAt data index) packet6x5.sharedWide (data.digit (packet6x5.rawRows index))=true
private theorem packet6x5ReadFrom0 : RowRange packet6x5ReadAt 0 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom6 : RowRange packet6x5ReadAt 6 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom12 : RowRange packet6x5ReadAt 12 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom18 : RowRange packet6x5ReadAt 18 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom24 : RowRange packet6x5ReadAt 24 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom30 : RowRange packet6x5ReadAt 30 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom36 : RowRange packet6x5ReadAt 36 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom42 : RowRange packet6x5ReadAt 42 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5ReadFrom48 : RowRange packet6x5ReadAt 48 6 := by
  unfold RowRange packet6x5ReadAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet6x5Read (i : Fin 54) : rowOK data.radix 7723 449 50 (Packet.scaledAt data i.val) packet6x5.sharedWide (data.digit (packet6x5.rawRows i.val))=true := by
  simpa only [packet6x5ReadAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append (rowRange_append packet6x5ReadFrom0 packet6x5ReadFrom6) (rowRange_append packet6x5ReadFrom12 packet6x5ReadFrom18)) (rowRange_append (rowRange_append packet6x5ReadFrom24 packet6x5ReadFrom30) (rowRange_append packet6x5ReadFrom36 packet6x5ReadFrom42))) packet6x5ReadFrom48) i)
private def packet6x5InverseAt (index : ℕ) : Prop := rowOK data.radix 7723 54 50 (data.digit (packet6x5.leftRows index)) packet6x5.quotientWide (oneAt index)=true
private theorem packet6x5InverseFrom0 : RowRange packet6x5InverseAt 0 12 := by
  unfold RowRange packet6x5InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5InverseFrom12 : RowRange packet6x5InverseAt 12 12 := by
  unfold RowRange packet6x5InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5InverseFrom24 : RowRange packet6x5InverseAt 24 12 := by
  unfold RowRange packet6x5InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5InverseFrom36 : RowRange packet6x5InverseAt 36 12 := by
  unfold RowRange packet6x5InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
private theorem packet6x5InverseFrom48 : RowRange packet6x5InverseAt 48 2 := by
  unfold RowRange packet6x5InverseAt
  set_option maxRecDepth 48000 in
  set_option maxHeartbeats 36000000 in
  decide +kernel
theorem packet6x5Inverse (i : Fin 50) : rowOK data.radix 7723 54 50 (data.digit (packet6x5.leftRows i.val)) packet6x5.quotientWide (oneAt i.val)=true := by
  simpa only [packet6x5InverseAt,Nat.zero_add] using ((rowRange_append (rowRange_append (rowRange_append packet6x5InverseFrom0 packet6x5InverseFrom12) (rowRange_append packet6x5InverseFrom24 packet6x5InverseFrom36)) packet6x5InverseFrom48) i)
theorem packet6x5Good : packet6x5.Good := ⟨by decide +kernel,packet6x5Shared,packet6x5Wide,packet6x5Read,packet6x5Inverse⟩
end B431Numbers

end

section

namespace B431Numbers
open CriticalOrbitVerifier CriticalOrbitRadix CriticalCyclicQuotient
open CriticalCyclicPacked.OrbitWords (flat flat_lt oneAt)
local instance : Fact (Nat.Prime 7723) := ⟨by norm_num⟩
theorem rank_from_chart (chart : Chart 7723 10 431 3861 10 449)
    (colors : ∀ d,data.color d=(colour (r:=3861) chart.α chart.β (chart.pos (.inr d))).val)
    (normals : ∀ d l,data.normal d l=chart.norm d l) :
    Arxiv.«0805.3777».IsGenericRank [10,431,3775] 3861 := by
  have big := chart.marked_light data packet10x9 colors normals (9 : ZMod 7723) primitive lookup basisLight ordinaryInjective packet10x9Good (by decide)
  have last := chart.marked_light data packet6x5 colors normals (9 : ZMod 7723) primitive lookup basisLight ordinaryInjective packet6x5Good (by decide)
  let mark (i : Fin 9) := if i.val<8 then 449 else 269
  let width (i : Fin 9) := if i.val<8 then 439 else 263
  apply rank_of_packets width mark (by decide) (by decide) (by decide) (by decide)
  intro i
  by_cases lt : i.val<8
  · simpa only [mark,width,if_pos lt] using big
  · simpa only [mark,width,if_neg lt] using last
end B431Numbers

end

section

namespace B431Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private instance primeField : Fact (Nat.Prime 7723) := ⟨by norm_num⟩
private def alphaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 10 0xf980801c060140400c0200400
private def betaCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xf0cf03efaef1ee8edfed6ecdec4ebbeb2ea9ea0e97e8ee85e7ce73e6ae61e58e4fe46e3de34e2be22e19e10e08dffdf6dedde4ddbdd2dc9dc0db7daeda5d9cd93d8ad81d78d6fd66d5dd54d4bd42d39d30d27d1ed15d0cd03cfacf1ce8cdfcd6ccdcc4cbbcb2ca9ca0c97c8ec85c7cc73c6ac61c58c4fc46c3dc34c2bc22c1ac11c08bffbf6bedbe4bdbbd2bc9bc0bb7baeba5b9cb93b8ab81b78b6fb66b5db54b4bb42b39b30b27b1eb15b0cb03afaaf1ae8adfad6acdac4abbab2aa9aa0a97a8ea85a7da74a6ba62a59a50a48a3fa36a2da24a1ba12a09a009f79ee9e59de9d59cc9c49bb9b29a99a099798e98597c97396a96195894f94693d93492b9229199109078fe8f58ec8e38da8d18c88bf8b68ad8a489b89288988087786e86585c85384a84183882f82681d81480b8027fa7f17e87df7d67cd7c47bb7b27a97a079778e78577c77376a76175874f74673d73472b7227197107076fe6f56ec6e36da6d16c96c16b86af6a669d69568c68367a67166865f65664d64463b63362a6226196106075fe5f55ec5e35da5d15c85bf5b65ad5a459b59258958057756e56555c55354a54253953052751e51550c5034fa4f14e84df4d64cd4c44bb4b24a94a049748e48547c47346a46145844f44643d43442b4224194104073fe3f53ec3e33da3d13c93c03b73ae3a539c39338a38137836f36635d35434b34233933032731e31530d3042fb2f22e92e02d72ce2c52bc2b32aa2a129828f28627d27426b26225925024723e23522d22421b2122092001f71ee1e51dc1d31ca1c11b81b01a719e19518c18317a17116815f15614d14413b13212912011710e1050fc0f30ea0e10d80cf0c60bd0b40ab0a209909008707e07506c06305a05104803f03602d02401b012009000
private def pivotCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0xf26d77bc8a1986a6bb50c35d1aef25d76bc7a188696ba50b35c1adf24d75bc6a178686b950a35b1acf23d74bc5a168676b850935a1abf22d73bc4a158666b75083591aaf21d72bc3a148656b65073581a9f20d71bc2a138646b55063571a8f1fd70bc1a128636b45053561a7f1ed6fbc0a118626b35043551a6f1dd6ebbfa108616b25033541a5f1cd6dbbea0f8606b15023531a4f1bd6cbbda0e85f6b05013521a3f1ad6bbbca0d85e6af5003511a2f19d6abbba0c85d6ae4ff3501a1f18d69bbaa0b85c6ad4fe34f1a0f17d68bb9a0a85b6ac4fd34e19ff16d67bb8a0985a6ab4fc34d19ef15d66bb7a088596aa4fb34c19df14d65bb6a078586a94fa34b19cf13d64bb5a068576a84f934a19bf12d63bb4a058566a74f834919af11d62bb3a048556a64f7348199f10d61bb2a038546a54f6347198f0fd60bb1a028536a44f5346197f0ed5fbb0a018526a34f4345196f0dd5ebafa008516a24f3344195f0cd5dbae9ff8506a14f2343194f0bd5cbad9fe84f6a04f1342193f0ad5bbac9fd84e69f4f0341192d5abab9fc84d69e4ef340191f08d59baa9fb84c69d4ee33f190f07d58ba99fa84b69c4ed33e18ff06d57ba89f984a69b4ec33d18ef05d56ba79f884969a4eb33c18df04d55ba69f78486994ea33b18cf03d54ba59f68476984e933a18bf02d53ba49f58466974e833918af01d52ba39f48456964e7338189f00d51ba29f38446954e6337188effd50ba19f28436944e5336187efed4fba09f18426934e4335186efdd4eb9f9f08416924e3334185efcd4db9e9ef8406914e2333184efbd4cb9d9ee83f6904e1332183efad4bb9c9ed83e68f4e0331182ef9d4ab9b9ec83d68e4df330181ef8d49b9a9eb83c68d4de32f180ef7d48b999ea83b68c4dd32e17fef6d47b989e983a68b4dc32d17eef5d46b979e883968a4db32c17def4d45b969e78386894da32b17cef3d44b959e68376884d932a17bef2d43b949e58366874d832917aef1d42b939e48356864d7328179ef0d41b929e38346854d6327178eefd40b919e28336844d5326177eeed3fb909e18326834d4325176eedd3eb8f9e08316824d3324175eecd3db8e9df8306814d2323174eebd3cb8d9de82f6804d1322173eead3bb8c9dd82e67f4d0321172ee9d3ab8b9dc82d67e4cf320171ee8d39b8a9db82c67d4ce31f170ee7d38b899da82b67c4cd31e16fee6d37b889d982a67b4cc31d16eee5d36b879d882967a4cb31c16dee4d35b869d78286794ca31b16cee3d34b859d68276784c931a16bee2d33b849d58266774c831916aee1d32b839d48256764c7318169ee0d31b829d38246754c6317168edfd30b819d28236744c5316167eded2fb809d18226734c4315166eddd2eb7f9d08216724c3314165edcd2db7e9cf8206714c2313164edbd2cb7d9ce81f6704c1312163edad2bb7c9cd81e66f4c0311162ed9d2ab7b9cc81d66e4bf310161ed8d29b7a9cb81c66d4be30f160ed7d28b799ca81b66c4bd30e15fed6d27b789c981a66b4bc30d15eed5d26b779c881966a4bb30c15ded4d25b769c78186694ba30b15ced3d24b759c68176684b930a15bd23b749c58166674b830915aed1d22b739c48156664b7308159ed0d21b729c38146654b6307158ecfd20b719c28136644b5306157eced1fb709c18126634b4305156ecdd1eb6f9c08116624b3304155eccd1db6e9bf8106614b2303154ecbd1cb6d9be80f6604b1302153ecad1bb6c9bd80e65f4b0301152ec9d1ab6b9bc80d65e4af300151ec8d19b6a9bb80c65d4ae2ff150ec7d18b699ba80b65c4ad2fe14fec6d17b689b980a65b4ac2fd14eec5d16b679b880965a4ab2fc14dec4d15b669b78086594aa2fb14cec3d14b659b68076584a92fa14bec2d13b649b58066574a82f914aec1d12b639b48056564a72f8149ec0d11b629b38046554a62f7148ebfd10b619b28036544a52f6147ebed0fb609b18026534a42f5146ebdd0eb5f9b08016524a32f4145ebcd0db5e9af8006514a22f3144ebbd0cb5d9ae7ff6504a12f2143ebad0bb5c9ad7fe64f4a02f1142eb9d0ab5b9ac7fd64e49f2f0141eb8d09b5a9ab7fc64d49e2ef140eb7d08b599aa7fb64c49d2ee13feb6d07b589a97fa64b49c2ed13eeb5d06b579a87f964a49b2ec13deb4d05b569a77f864949a2eb13ceb3d04b559a67f76484992ea13beb2d03b549a57f66474982e913aeb1d02b539a47f56464972e8139eb0d01b529a37f46454962e7138eafd00b519a27f36444952e6137eaecffb509a17f26434942e5136eadcfeb4f9a07f16424932e4135eaccfdb4e99f7f06414922e3134eabcfcb4d99e7ef6404912e2133eaacfbb4c99d7ee63f4902e1132ea9cfab4b99c7ed63e48f2e0131ea8cf9b4a99b7ec63d48e2df130ea7cf8b4999a7eb63c48d2de12fea6cf7b489997ea63b48c2dd12eea5cf6b479987e963a48b2dc12dcf5b469977e863948a2db12cea3cf4b459967e76384892da12bea2cf3b449957e66374882d912aea1cf2b439947e56364872d8129ea0cf1b429937e46354862d7128e9fcf0b419927e36344852d6127cefb409917e26334842d5126e9dceeb3f9907e16324832d4125e9ccedb3e98f7e06314822d3124e9bcecb3d98e7df6304812d2123e9acebb3c98d7de62f4802d1122e99ceab3b98c7dd62e47f2d0121e98ce9b3a98b7dc62d47e2cf120e97ce8b3998a7db62c47d2ce11fe96ce7b389897da62b47c2cd11ee95ce6b379887d962a47b2cc11de94ce5b369877d862947a2cb11ce93ce4b359867d76284792ca11bb349857d66274782c911ae91ce2b339847d56264772c8119e90ce1b329837d46254762c7118ce0b319827d36244752c6117e8ecdfb309817d26234742c5116e8dcdeb2f9807d16224732c4115e8ccddb2e97f7d06214722c3114e8bcdcb2d97e7cf6204712c2113e8acdbb2c97d7ce61f4702c1112e89cdab2b97c7cd61e46f2c0111e88cd9b2a97b7cc61d46e2bf110e87cd8b2997a7cb61c46d2be10fe86cd7b289797ca61b46c2bd10ee85cd6b279787c961a46b2bc10de84cd5b269777c861946a2bb10ce83cd4b259767c76184692ba10be82cd3b249757c66174682b910ae81cd2b239747c56164672b8109e80cd1b229737c46154662b7108e7fcd0b219727c36144652b6107e7eccfb209717c26134642b5106e7dcceb1f9707c16124632b4105e7cccdb1e96f7c06114622b3104e7bcccb1d96e7bf6104612b2103e7accbb1c96d7be60f4602b1102e79ccab1b96c7bd60e45f2b0101e78cc9b1a96b7bc60d45e2af100e77cc8b1996a7bb60c45d2ae0ffe76cc7b189697ba60b45c2ad0fee75cc6b179687b960a45b2ac0fde74cc5b169677b860945a2ab0fce73cc4b159667b76084592aa0fbe72cc3b149657b66074582a90fae71cc2b139647b56064572a80f9e70cc1b129637b46054562a70f8e6fcc0b119627b36044552a60f7e6ecbfb109617b26034542a50f6e6dcbeb0f9607b16024532a40f5e6ccbdb0e95f7b06014522a30f4e6bcbcb0d95e7af6004512a20f3e6acbbb0c95d7ae5ff4502a10f2e69cbab0b95c7ad5fe44f2a00f1e68cb9b0a95b7ac5fd44e29f0f0e67cb8b0995a7ab5fc44d29e0efe66cb7b089597aa5fb44c29d0eee65cb6b079587a95fa44b29c0ede64cb5b069577a85f944a29b0ece63cb4b059567a75f844929a0ebe62cb3b049557a65f74482990eae61cb2b039547a55f64472980e9e60cb1b029537a45f54462970e8e5fcb0b019527a35f44452960e7e5ecafb009517a25f34442950e6e5dcaeaff9507a15f24432940e5cadafe94f7a05f14422930e4e5bcacafd94e79f5f04412920e3e5acabafc94d79e5ef4402910e2e59caaafb94c79d5ee43f2900e1e58ca9afa94b79c5ed43e28f0e0e57ca8af994a79b5ec43d28e0dfe56ca7af894979a5eb43c28d0dee55ca6af79487995ea43b28c0dde54ca5af69477985e943a28b0dce53ca4af59467975e843928a0dbe52ca3af49457965e74382890dae51ca2af39447955e64372880d9e50ca1af29437945e54362870d8e4fca0af19427935e44352860d7e4ec9faf09417925e34342850d6e4dc9eaef9407915e24332840d5e4cc9daee93f7905e14322830d4e4bc9caed93e78f5e04312820d3e4ac9baec93d78e5df4302810d2e49c9aaeb93c78d5de42f2800d1e48c99aea93b78c5dd42e27f0d0e47c98ae993a78b5dc42d27e0cfe46c97ae893978a5db42c27d0cee45c96ae79387895da42b27c0cde44c95ae69377885d942a27b0cce43c94ae59367875d842927a0cbe42c93ae49357865d74282790cae41c92ae39347855d64272780c9e40c91ae29337845d54262770c8e3fc90ae19327835d44252760c7e3ec8fae09317825d34242750c6e3dc8eadf9307815d24232740c5e3cc8dade92f7805d14222730c4e3bc8cadd92e77f5d04212720c3c8badc92d77e5cf4202710c2c8aadb92c77d5ce41f2700c1e38c89ada92b77c5cd41e26f0c0e37c88ad992a77b5cc41d26e0bfe36c87ad892977a5cb41c26d0bee35c86ad79287795ca41b26c0bdc85ad69277785c941a26b0bce33c84ad59267775c841926a0bbe32c83ad49257765c74182690bae31c82ad39247755c64172680b9e30c81ad29237745c54162670b8e2fc80ad19227735c44152660b7e2ec7fad09217725c34142650b6e2dc7eacf9207715c24132640b5e2cc7dace91f7705c14122630b4e2bc7cacd91e76f5c04112620b3e2ac7bacc91d76e5bf4102610b2c7aacb91c76d5be40f2600b1e28c79aca91b76c5bd40e25f0b0c78ac991a76b5bc40d25e0afe26c77ac891976a5bb40c25d0aee25c76ac79187695ba40b25c0ade24c75ac69177685b940a25b0ace23c74ac59167675b840925a0abe22c73ac49157665b74082590aae21c72ac39147655b64072580a9e20c71ac29137645b54062570a8e1fc70ac19127635b44052560a7e1ec6fac09117625b34042550a6e1dc6eabf9107615b24032540a5e1cc6dabe90f7605b14022530a4e1bc6cabd90e75f5b04012520a3e1ac6babc90d75e5af4002510a2e19c6aabb90c75d5ae3ff2500a1e18c69aba90b75c5ad3fe24f0a0e17c68ab990a75b5ac3fd24e09fe16c67ab890975a5ab3fc24d09ee15c66ab79087595aa3fb24c09de14c65ab69077585a93fa24b09ce13c64ab59067575a83f924a09be12c63ab49057565a73f824909ae11c62ab39047555a63f7248099e10c61ab29037545a53f6247098e0fc60ab19027535a43f5246097c5fab09017525a33f4245096e0dc5eaaf9007515a23f3244095e0cc5daae8ff7505a13f2243094e0bc5caad8fe74f5a03f1242093e0ac5baac8fd74e59f3f0241092e09c5aaab8fc74d59e3ef240091e08c59aaa8fb74c59d3ee23f090e07c58aa98fa74b59c3ed23e08fe06c57aa88f974a59b3ec23d08ee05c56aa78f874959a3eb23c08de04c55aa68f77485993ea23b08ce03c54aa58f67475983e923a08be02c53aa48f57465973e823908ae01c52aa38f47455963e7238089e00c51aa28f37445953e6237088dffc50aa18f27435943e5236087dfec4faa08f17425933e4235086dfdc4ea9f8f07415923e3234085dfcc4da9e8ef7405913e2233084dfbc4ca9d8ee73f5903e1232083dfac4ba9c8ed73e58f3e0231082df9c4aa9b8ec73d58e3df230081df8c49a9a8eb73c58d3de22f080df7c48a998ea73b58c3dd22e07fdf6c47a988e973a58b3dc22d07edf5c46a978e873958a3db22c07ddf4c45a968e77385893da22b07cdf3c44a958e67375883d922a07bdf2c43a948e57365873d822907adf1c42a938e47355863d7228079df0c41a928e37345853d6227078defc40a918e27335843d5226077deec3fa908e17325833d4225076dedc3ea8f8e07315823d3224075decc3da8e8df7305813d2223074debc3ca8d8de72f5803d1222073deac3ba8c8dd72e57f3d0221072de9c3aa8b8dc72d57e3cf220071de8c39a8a8db72c57d3ce21f070de7c38a898da72b57c3cd21e06fde6c37a888d972a57b3cc21d06ede5c36a878d872957a3cb21c06dc35a868d77285793ca21b06cde3c34a858d67275783c921a06bde2c33a848d57265773c821906ade1c32a838d47255763c7218069de0c31a828d37245753c6217068ddfc30a818d27235743c5216067ddec2fa808d17225733c4215066dddc2ea7f8d07215723c3214065ddcc2da7e8cf7205713c2213064ddbc2ca7d8ce71f5703c1212063ddac2ba7c8cd71e56f3c0211062dd9c2aa7b8cc71d56e3bf210061dd8c29a7a8cb71c56d3be20f060dd7c28a798ca71b56c3bd20e05fdd6c27a788c971a56b3bc20d05edd5c26a778c871956a3bb20c05ddd4c25a768c77185693ba20b05cdd3c24a758c67175683b920a05bdd2c23a748c57165673b820905add1c22a738c47155663b7208059dd0c21a728c37145653b6207058c20a718c27135643b5206057dcec1fa708c17125633b4205056dcdc1ea6f8c07115623b3204055dccc1da6e8bf7105613b2203054dcbc1ca6d8be70f5603b1202053dcac1ba6c8bd70e55f3b0201052dc9c1aa6b8bc70d55e3af200051dc8c19a6a8bb70c55d3ae1ff050dc7c18a698ba70b55c3ad1fe04fdc6c17a688b970a55b3ac1fd04edc5c16a678b870955a3ab1fc04ddc4c15a668b77085593aa1fb04cdc3c14a658b67075583a91fa04bdc2c13a648b57065573a81f904adc1c12a638b47055563a71f8049dc0c11a628b37045553a61f7048dbfc10a618b27035543a51f6047dbec0fa608b17025533a41f5046dbdc0ea5f8b07015523a31f4045dbcc0da5e8af7005513a21f3044dbbc0ca5d8ae6ff5503a11f2043dbac0ba5c8ad6fe54f3a01f1042db9c0aa5b8ac6fd54e39f1f0041db8c09a5a8ab6fc54d39e1ef040db7c08a598aa6fb54c39d1ee03fc07a588a96fa54b39c1ed03edb5c06a578a86f954a39b1ec03ddb4c05a568a76f854939a1eb03cdb3c04a558a66f75483991ea03bdb2c03a548a56f65473981e903adb1c02a538a46f55463971e8039db0c01a528a36f45453961e7038dafc00a518a26f35443951e6037daebffa508a16f25433941e5036dadbfea4f8a06f15423931e4035dacbfda4e89f6f05413921e3034dabbfca4d89e6ef5403911e2033daabfba4c89d6ee53f3901e1032da9bfaa4b89c6ed53e38f1e0031bf9a4a89b6ec53d38e1df030da7bf8a4989a6eb53c38d1de02fda6bf7a488996ea53b38c1dd02eda5bf6a478986e953a38b1dc02dda4bf5a468976e853938a1db02cda3bf4a458966e75383891da02bda2bf3a448956e65373881d902ada1bf2a438946e55363871d8029da0bf1a428936e45353861d7028d9fbf0a418926e35343851d6027d9ebefa408916e25333841d5026d9dbeea3f8906e15323831d4025d9cbeda3e88f6e05313821d3024d9bbeca3d88e6df5303811d2023d9abeba3c88d6de52f3801d1022d99beaa3b88c6dd52e37f1d0021d98be9a3a88b6dc52d37e1cf020d97be8a3988a6db52c37d1ce01fd96be7a388896da52b37c1cd01ed95be6a378886d952a37b1cc01dd94be5a368876d852937a1cb01cd93be4a358866d75283791ca01bd92be3a348856d65273781c901ad91be2a338846d55263771c8019d90be1a328836d45253761c7018d8fbe0a318826d35243751c6017d8ebdfa308816d25233741c5016d8dbdea2f8806d15223731c4015d8cbdda2e87f6d05213721c3014d8bbdca2d87e6cf5203711c2013d8abdba2c87d6ce51f3701c1012d89bdaa2b87c6cd51e36f1c0011d88bd9a2a87b6cc51d36e1bf010d87bd8a2987a6cb51c36d1be00fd86bd7a288796ca51b36c1bd00ed85bd6a278786c951a36b1bc00dd84bd5a268776c851936a1bb00cd83bd4a258766c75183691ba00bd82bd3a248756c65173681b900ad81bd2a238746c55163671b8009d80bd1a228736c45153661b7008d7fbd0a218726c35143651b6007d7ebcfa208716c25133641b5006d7dbcea1f8706c15123631b4005d7cbcda1e86f6c05113621b3004d7bbcca1d86e6bf5103611b2003d7abcba1c86d6be50f3601b1002d79bcaa1b86c6bd50e35f1b0001d78bc9a1a86b6bc50d35e1af000
private def freeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x10d586a434e1a50d1868433e19d0cd866432e1950c9864431e18d0c5862430e1850c186042fe17d0bd85e42ee1750b985c42de16d0b585a42ce1650b185842be15d0ad85642ae1550a9854429e14d0a5852428e1450a1850427e13d09d84e426e13509984c425e12d09584a424e125091848423e11d08d846422e115089844421e10d085842420e10508184041fe0fd07d83e41ee0f507983c41de0ed07583a41ce0e507183841be0dd06d83641ae0d5069834419e0cd065832418e0c5061830417e0bd05d82e416e0b505982c415e0ad05582a414e0a5051828413e09d04d826412e095049824411e08d045822410e08504182040fe07d03d81e40ee07503981c40de06d03581a40ce06503181840be05d02d81640ae055029814409e04d025812408e045021810407e03d01d80e406e03501980c405e02d01580a404e025011808403e01d00d806402e015009804401e00d005802400e0050018003ffdffcffd7fe3fedff4ff97fc3fddfecff57fa3fcdfe4ff17f83fbdfdcfed7f63fadfd4fe97f43f9dfccfe57f23f8dfc4fe17f03f7dfbcfdd7ee3f6dfb4fd97ec3f5dfacfd57ea3f4dfa4fd17e83f3df9cfcd7e63f2df94fc97e43f1df8cfc57e23f0df84fc17e03efdf7cfbd7de3eedf74fb97dc3eddf6cfb57da3ecdf64fb17d83ebdf5cfad7d63eadf54fa97d43e9df4cfa57d23e8df44fa17d03e7df3cf9d7ce3e6df34f997cc3e5df2cf957ca3e4df24f917c83e3df1cf8d7c63e2df14f897c43e1df0cf857c23e0df04f817c03dfdefcf7d7be3dedef4f797bc3dddeecf757ba3dcdee4f717b83dbdedcf6d7b63daded4f697b43d9deccf657b23d8dec4f617b03d7debcf5d7ae3d6deb4f597ac3d5deacf557aa3d4dea4f517a83d3de9cf4d7a63d2de94f497a43d1de8cf457a23d0de84f417a03cfde7cf3d79e3cede74f3979c3cdde6cf3579a3ccde64f317983cbde5cf2d7963cade54f297943c9de12ed27523a79d24e8f72e38e9c72e34714b89dc1cde46e7b6d9b50ce3
private def inverseCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0x21ab0d4869c34a1a30d0867c33a19b0cc865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c2ca1630b0857c2ba15b0ac855c2aa1530a8853c29a14b0a4851c28a1430a084fc27a13b09c84dc26a13309884bc25a12b094849c24a123090847c23a11b08c845c22a113088843c21a10b084841c20a10308083fc1fa0fb07c83dc1ea0f307883bc1da0eb074839c1ca0e3070837c1ba0db06c835c1aa0d3068833c19a0cb064831c18a0c306082fc17a0bb05c82dc16a0b305882bc15a0ab054829c14a0a3050827c13a09b04c825c12a093048823c11a08b044821c10a08304081fc0fa07b03c81dc0ea07303881bc0da06b034819c0ca063030817c0ba05b02c815c0aa053028813c09a04b024811c08a04302080fc07a03b01c80dc06a03301880bc05a02b014809c04a023010807c03a01b00c805c02a013008803c01a00b004801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfd9feaff47f9bfc9fe2ff07f7bfb9fdafec7f5bfa9fd2fe87f3bf99fcafe47f1bf89fc2fe07efbf79fbafdc7edbf69fb2fd87ebbf59faafd47e9bf49fa2fd07e7bf39f9afcc7e5bf29f92fc87e3bf19f8afc47e1bf09f82fc07dfbef9f7afbc7ddbee9f72fb87dbbed9f6afb47d9bec9f62fb07d7beb9f5afac7d5bea9f52fa87d3be99f4afa47d1be89f42fa07cfbe79f3af9c7cdbe69f32f987cbbe59f2af947c9be49f22f907c7be39f1af8c7c5be29f12f887c3be19f0af847c1be09f02f807bfbdf9efaf7c7bdbde9ef2f787bbbdd9eeaf747b9bdc9ee2f707b7bdb9edaf6c7b5bda9ed2f687b3bd99ecaf647b1bd89ec2f607afbd79ebaf5c7adbd69eb2f587abbd59eaaf547a9bd49ea2f507a7bd39e9af4c7a5bd29e92f487a3bd19e8af447a1bd09e82f4079fbcf9e7af3c79dbce9e72f3879bbcd9e6af34799bcc9e62f30797bcb9e5af2c795bca9e52f28793bc51e16f0277cbbc1dceede76abb31d86eba758baa1d3ee96746ba11cf6e72734b981caee4e722b8f1c66e2a710b861e4ce076ff37d5bd8de36ed3745b90dbf6db36b5b48d9b6c93625b00d776b73595ab8d536a53505a70d2f6933475a28d0b68133e59e0ce766f3355998cc365d32c5950c9f64b3235908c7b63931a58c0c576273115878c336153c95832c10603aff97eabec5f1af697a2bc85dfaed975aba45cdae49712b805bbadb96cab5c5a9ad29682b38597ac9963ab14585ac095f2af0573ab795aaacc561aae9562aa854faa5951af2453e29cd4d4a6152c3c8d48ea3e51aa8b1446a1a508a8213fe9f64f6bc893ba9d4790a70d3749b14d4267d32c98d4c225ed2e49694b0255d29c94549e24cd25492148c243d20c8fd47a23ad1c48d9468231d17c8b5456228d13489144421fd0ec86d432216d0a484942020dd05c82540e204d014f203fc9fc0fce7de3ea9f30f867ba3d89ea0f3e7963c69e10ef67723b49d80eae74e3a29cf0e6672a3909c60e1e70637e9bd0dd66e236cbc7de3c6c035b9ab8d4af1d34a1a2cd04679338199ccbc655326190de3863278d9884c3060f30317f4be85eb2f11764ba05c72df16d4b585a32cd1644b1057f2bb15b4ac855b2a93c68a825382979498a3a51428594089f24f027393789aa4cc26192e89624a824f925891a48423d91c88d246022b913888a43c21990a884241820790187fa3f41f58f887b2f191e40efc76c3ad1d20e6c7243891c00ddc6dc3651ae0d4c69434119c0cbc64c31d78c0c306062fa1788ba05be2d61668b105762b21548a8052e28e14289f04e626a130896049e24611ebc5c45822310d08444101ff0fb07b43c81db0e90724380f160d7869833a1940c586082f21700b385782aa14c0a184e826212808f845821a10407d83c81d20e006b833818a0bc05982a814209804782180fa07403581880b205002380f806a02c0118068022008789bc29e02ef8777bb99dbaed4765bb09d72eb0753ba79d2ae8c741b9e9ce2e6872fb959c9ae4471db8c9c52e2070bb83dc0cdfd6fa37adbc4dd96e8371db7cdb56d6368db34d916c435fdaecd6d6b2356daa4d496a034dda5cd2568e344da14d0167c33bd9cccdd66a332d984cb9658329d93cc95646320d8f4c71634317d8acc4d62230ed864c29610b06181ec065feafd17d6be25ecaf4178ebbe5daaeb1746b9a5c8ae216feb765b6ad916b6b525a4ad0166eb2e592ac71626b0a580abe15deae656eab51596ac255caac154ea9e54aaa31508a7b53929a54c0a57527a91947aa34515a889432a10503a7f93ea9ec78aa7713a69cb4e126e53609a74cf26553189834bd25c52d095f4ab253528893b49924a524091748724151f88f347523851b08cf46322f51688ab451226512088743f21d50d886342d214509083f41b20b504881b40920250027f83f79f98fba7d43e59f08f727b03d39e78f2a78c3c19de8ee27683af9d58e9a74439d9cc8e5272038b9c38e0a6fc3799ba8dc26d83681b20d7e6b63569a90d386933451a04cf066f3331974ca864b32118e8c62629310185cc1c6052fe17ccbd45e12ec173cb8c5bd2da16acb445992c8161cafc5752b6158cab45512a49500a6e52e2929470a2650a28093e09de4e626e93509964c225c92c094e49e24a923090647a23891a08be4562269110876432214908082e40e2028ff07e63ea1f08f607a03c71df0ed47583a31cd0e4471037f1bb0db46c835b1a90d246803371970c946383141858c085f22f01738b785aa2cc1618ae85622a814f8a5851a28413d89c84d226012b893848a23c11a08ac444219108081c3fc1f50f6078c3b41d10e406fc36e1ae0d2867032618a0c085e02de1660ae855029614209c84c024e11e08a84302060fa07883a01be0d606683101760b2054828012e08e04281f00e606a030816009e04601e80d005602200c804000ef12784bc01deeeee772bb71da6eca760bae1d5eea674eba51d16e8273cb9c1ccee5e72ab931c86e3a718b8a1c3ee167073815bf8df36f53785bb0dcf6e336f5b68dab6d13665b20d876bf35d5ad8d636ad3545a90d3f69b34b5a48d1b6893425a00cf767733959b8cd36653305970caf6533275928c8b64131e58e0c6762f3155898c4361d30c5850c2060bb03980abfc5f9afa97c2bd85e7af1977abb45d5ae89732b905c3adf96eab6c5b1ad696a2b4859facd965ab2458dac49612b0057babb95caadc569ab29582ab8557aa9953aa94545aa0d4f4a71534297d4aca4e522a8f1466a2a510a86141ea064fea7d13d69e44eda7493949c14dc26bd34c99d4ca262d3049794b8259d2bc9554a6250d274931494247d22c90d48223ed1e48e9470235d19c8c545e22cd1548a144c223d10c87d43a21ad0c4859428211d07c835416208d0348114042000fee7ee3f29f70fa67ca3e09ee0f5e7a63ce9e50f167823bc9dc0ece75e3aa9d30e8673a3989ca0e3e7163869c10df66f23749b80dae6cf3639af8d6a6ac3519a6cd2468934019dccdc66532e194cc9464131c98c0c5061f30b1834c085fb2f917a4bc05d72e71714b785b32d51684b3058f2c315f4ae856b2b11564aa054829f94d8a5a52428d9448a1250027b93b89ca4dc26993289824b8257929893a49424592088f247023391788aa44c22190e886242820f905881a4041fd8fc87d23e01eb8f3c78c3bd1da0eac7443991c80e1c6fc3751b60d8c6b43511a40cfc66c32d1920c6c62630a1808be05de2e616e8b505962c215c8ac054e29e14a8a3050627a13889a04be2561268910476233115088443020f10307f43e81eb0f107643a01c70df06d835a1a40cd86483121800bb85b82ca15c0a98528282138097849823a11408584081f20f007383781aa0cc06182e81620a804f825811a08403d81c80d206002b813808a03c01980a80420180078019e22f0877fbbd9ddaee476dbb49d92ec075bbab9d4ae9c749ba29d02e78737b999cbae54725b909c72e30713b879c2ae0d70237edbe4de96f0375db9cdc56de36cdb54da16cc363db0cd7d6ba35adac4d596a8351da7cd35696348da34d1168433fd9ecced672336d9a4cc966032dd95cca564e324d914c8163c31bd8ccc5d62a312d884c39618309d83ec16606b0117f6bf25f4af817aebce5e2aef1766baa5d0ae6171eb865beadd16d6b625acad4168eb3e59aacb1646b1a588ac215feaf6576ab915b6ad2564ab0156eaae552aa71526a8a54129e54e0a6752f295549aa4451da8c9452a2050ba83940a9fc4f9a7a93c69da4e8a7253809b74d726953389934c526052f096f4b325752a894b4a124e526092748f245521890347d23c51d08df46b23351888bb45922a514089744722150f887343521850b084f42320f506882b41120650208073ff9fd8fda7e43ed9f48f927c03db9eb8f4a79c3c99e28f027783b79d98eba7543a59d08e727303939c78e2a70c3819be8de26e836f9b58d9c6c635e9ad0d566a234d1a44d1067f33b19b4cc865b3291924c80638317989cc3c615306180cbf45f12f4177cbac5cd2e216ecb645a92d0165cb1c5852be15ccad45612ac153ca8e53e29a94b0a4651a28894209fe4f627693909b64d2264930096e4ae252927092648a24091e08de46622e915089644221c90c084e41e20a90308063fa1f88fa07be3d61e70f147783b31d50e8473038f1c30df46e836b1b10d646a034719f0cd465832318d0c4861230017b8bb85ca2dc1698b285822b81578a9853a2941458a084f227013389784aa24c12188e8464229110085c41c2050fe07cc3d41e10ec073c38c1bd0da86b034619a0c886202fe1760b685902b61520a4850026e12e092847022610a08083e01de0e606e83501960c205c82c014e09e04a823010607a03881a00be0560268110076032014808002e00e002bc41e0eefe77abbb1dc6eda768bb21d7eeb6756ba91d36e92744ba01ceee6e732b971ca6e4a720b8e1c5ee2670eb851c18e036fd37c5bd0ddf6eb3735b88dbb6d936a5b40d976c73615af8d736b53585ab0d4f6a334f5a68d2b6913465a20d0767f33d59d8ce366d3345990cbf65b32b5948c9b6493225900c7763731958b8c536253105870c2f613307982ac0c601afe97e2be85efaf5979abc45ddaec9752ba05cbae3970ab7c5b9ada96c2b585a7ad1967ab34595ac89632b10583abf95eaaec571ab695a2ac855faad955aaa454daa49512a8153c29bd4cca5d52a2931486a3a518a8a143ea16506a8113f69f24f4a7893b29d04e426fd36c9ad4d2266d3249894c025dd2dc9654ae254d29494149c24bd24c91d48a242d2048f9478239d1bc8d5466230d1748b1454227d12c88d44221ed0e4869430215d09c84541e20cd05482140c203d00c7fe3fa9fb0fc67da3e89f20f7e7b63d69e90f367923c49e00eee76e3b29d70ea674a3a09ce0e5e72638e9c50e1670237c9bc0dce6de36a9b34d8a6bc3599aa8d426993481a1ccfc675336198ccb465132418fcc6e62e3131874c2860b30117e4be05e72ef1754b985c32dd16c4b5059f2cb1634b0857b2b915a4ac05572a71518a7a5342959488a3251028393f89ea4ec27193689a24c825f92d895a4a424d924891248023b91b88ca45c2299128882438217909883a41420590087f23f01f38f787aa3cd1e20eec7643a91d00e5c71c3851be0dcc6d43611ac0d3c68c33d19a0cac6443191888c205fe2f61768b905b62d21648b0056e2ae1528a7052628a14089e04de26612e895049624211c88c445021f10b08344081fb0f907a43c01d70e707143781b40d586883321900c385f82ea16c0b185682a214809f84d825a12408d844821210007b83b81ca0dc06983281820b8057829813a09404582080f207003381780aa04c02180e806202800f805801a004787bc19dfaef4775bb89db2ed0763baf9d6aeac751ba69d22e8873fb9d9cdae6472db949c92e4071bb8b9c4ae1c709b82dc04df96f8379dbbcdd56e6370db74db16d4367db2cd8d6c235edae4d696b0355da9cd4569e34cda54d2168c343da0ccfd67a33ad9c4cd9668331d97ccb5656328d934c9164431fd8ecc6d632316d8a4c4962030dd85cc2560eb051816c025fcafc17cebde5eaaf31786bba5d8aea173eb965c6ae116f6b725b4ad816aeb4e5a2acf1666b2a590ac6161eb0657eabd15d6ae256cab4158eabe55aaab1546a9a548aa21500a7753729954b8a53525a909472a30513a87942aa0c501a7e93e29e84f0a76139e9c74df26d53589a34cd264531097f4bb25b52c895b4a92525280937497249523891348524051f08ef47323751a88cb46122e51608a744f225511888343d21c50d085f42b213508883b41920a50408174072014ffa7f43f59f88fb27d03e39ef8f6a7ac3d19e68f227883bf9dd8eda7643ad9d48e9274039b9cb8e4a71c3899c28e026f83779b98dba6d43661b10d766b23549a80d3068f34319f4ce866b3311964ca064731f18d8c5a62530e184cc146012fc17bcbcc5dd2ea172cb845b92d8169cb3c5952c6160caf45712b4157caac54d2a294f0a6652a2909460a1e50627e93d09d64e226c934098e4be25a92b094649a24892208fe47623691908b6452224910086e42e212907082640a2008fe07de3e61ee8f507983c31dd0ec475039f1cb0e3470837b1b90da46c03571a70d146783331950c846303101838bf85ea2ec1718b685a22c815f8ad855a2a414d8a4851228013b89b84ca25c1298928482238118089c43c215106080c3f41f10f4077c3ac1cd0e206ec3661aa0d0866031e1860be85d02d61620ac854028e13e09a84b024611a08884201fe0f607683901b60d2064830016e0ae052827012608a04081e00de06602e815009604201c80c004e01e00a8030006f0e782bbf1de6eea770bb61d9eec675ebad1d56ea274cba41d0ee7e73ab9b1cc6e5a728b921c7ee36716b891c36e127053805bf0def6f33775ba8dcb6e136e5b60da76cf3655b18d836bd35c5ad0d5f6ab3535a88d3b69934a5a40d1768734159f8cf367533859b0ccf66332f5968cab6513265920c8763f31d58d8c6362d3145890c3f61b30b5848c1c609b029802bf85f7af997babd45e5af09772bb05d3ae7972ab8c5c1ade96e2b685afad5969ab4459dacc9652b2058bac3960aafc579aba95c2ad8567ab1957aab4555aa89532a90543a9fd4eca6d532296d4a4a4a520a8e145ea2650ea851416a024fca7c13ce9e04eba73938c9bd4da26ad3449994c8261d2fc9754b6258d2b49514a424fd26c92d492246d22490948023dd1dc8e546e234d1948c145c22bd14c89d44a222d104879438219d0bc855426210d074831414207d02c80d4021ff0fe67ea3f09f60f9e7c63de9ed0f567a23cc9e40f0e77e3ba9db0ec675a3a89d20e7e7363969c90e367123849c00dee6ee3729b70da66cb3619ae8d626a834f9a5cd1c68533e19cccd466132c193cc8c63d31a98b0c4861b3091824c005f72f71794bb85d32e51704b705af2d31674b2858b2c115e4ae05672af1554a9854429d94c8a5252028b9438a0a4fc27993a89c24d8267931897a4b4255928893249024391f88ea46c23191688a244821f90d885a42420d90488124001fb8fb87ca3dc1e98f2c7843b91d80e9c73c3951c60e0c6f43711b40d7c6ac34d1a20cec6643291900c5c61e30617e8bd05d62e216c8b4058e2be15a8ab054629a1488a204fe27613689904b6252124890046e22f113087442820b10107e43e01e70ef07543981c30dd06c83521a00cb863830a17c0b985a82c21580a7851827a134095848823211008383f81ea0ec07183681a20c805f82d815a0a404d824811208003b81b80ca05c0298128082038017809803a0140058009e1af0477dbbc9dd2ee076bbb39d8aebc759baa9d42e98747ba19cfae74735b989cb2e50723b8f9c6ae2c711b869c22e0970037ddbdcde56ee374db94dc16dc36bdb4cd9d6ca362db04d796b8359dabcd556a6350da74d31694347da2cd0d68233ed9e4ce9670335d99ccc565e32cd954ca164c323d90cc7d63a31ad8c4c59628311d87cc35616308d836c12604b0017eebee5f2af717a6bca5e0aee175eba65ceae51716b825bcadc16ceb5e5aaad31686b3a598aca163eb16586ac115f6af2574ab815aeace562aaf1566aaa550aa6151ea8653f29d54d8a6352d2945492a4051ba8b944aa1c509a8294029f84f7a7993be9d64e6a7153789b34d5268533098f4c325f52e896b4b125652a094749f24d525892348d24452108ff47b23b51c88db46923251808b7457229513889344522050f086f43321750a884b42120e506082740f20550188033fd9fc8fd27e03eb9f38f8a7bc3d99ea8f427983c79e18efa7743b59d88eb27503a39cf8e6a72c3919c68e2270837f9bd8dda6e436d9b48d946c235c9ac0d4e69e34b1a34d0867b33919a4cc06573271914c78634315988cc3461130417fcbec5ed2f2176cba45c92e016dcb5c5a52ce164cb145812bc15bcacc55d2aa152ca8653a29894a0a3e51628694109f64f227493809ae4ce26292f09664aa250926091e48623e91d08d646222c914088e43e21a90b084641a20890207fe3f61f68f907b63d21e50f047703af1d30e7472838b1c10de46e03671af0d5469834319d0cc465031f18b0c3860a2fc1798ba85c22d81678b1857a2b41558a8853229014389f84ea26c13189684a224811f88d845c22510e084c4142010fc07bc3cc1dd0ea072c3841b90d886a033e1960c686102f61720b485802ae14e0a284f026612a090846021e10607e83d01d60e206c834018e0be05a82b014609a04882200fe07603681900b6052024810006e02e012807002600a000bc31e06efa778bba1dbeed6766bb11d76eb2754ba81d2ee8e742b9f1ce6e6a730b961c9ee4671eb8d1c56e2270cb841c10dff6fb37b5bc8ddb6e93725b80db76d73695b38d936c53605af0d6f6b33575aa8d4b6a134e5a60d2768f3455a18d0367d33c59d0cdf66b3335988cbb65932a5940c9764732158f8c7363531858b0c4f62330f5868c2b6113069822c085ffafd97dabe45edaf49792bc05dbaeb974ab9c5c9ae29702b785b7ad996bab545a5ad09672b30593ac7962ab0c581abe95e2ae856fab5959aac455daac9552aa054baa3950aa7d53a29ad4c4a59528292147ea36516a891436a12504a8013ee9ee4f2a7793aa9cc4e226ed3649a94d0265d31c9854be25cd2d49614ac253d28c93d49a24ad244919488241d1fc8f5476238d1b48d146422fd16c8ad452226d12488944021dd0dc86542e214d09484141c20bd04c81d40a202d0047fa3f89fa0fbe7d63e69f10f767b23d49e80f2e78e3c29df0ee676a3b09d60e9e74639e9cd0e5672238c9c40e0e6fe37a9bb0dc66da3689b24d826b83579a98d3a6953461a0ccf4671334197ccac64d32218ecc6662a3111864c206072ff17d4bd85e32ed1744b905bf2db16b4b4859b2c91624b005772b71594ab85532a51508a725302939478a2a50c28193e89e24e826f935899a4c425d92c89524a024b923890a47c23991a88c2458227911887a43421590888324102038ff87ea3ec1f18f687a23c91e00edc75c3a51ce0e4c7143811bc0dbc6cc35d1aa0d2c6843391980c9c63c3151868c105f62f21748b805ae2ce1628af05662aa1508a6051e28613e89d04d626212c894048e23e11a88b444821b10908244001f70f707943b81d30e507043701b00d3867832a18c0c185e82e21680af855829a14409d84c825212008b843820a0fc07983a81c20d8067831817a0b4055828813209004381f80ea06c03181680a204801f80d805a02400d8048012000
private def probeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 7 0xf09e26cd193058a50
private def treeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x369b3d96c761afd76b759abd4ea34fa5d268f459fcf677399bcd6673197cb6572993c96431f8ec6e33178ac4e230f86c2e130782c0e02ff7ebedf2f779bc5deed75ba5cee571b85bedd6db65aed569b459ecd65b258ec561b057ebd5dae56eb559ac55ead55aa54ea551a853e9d4da652e9549a451e8d45a250e8541a04fe7d3d9e4ee75399c4de6d359a4ce6531984be5d2d964ae55299449e4d259248e45219047e3d1d8e46e35198c45e2d158a44e25118843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562ad54a95429d4ca55228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c854220d0481401fcfc7d3e1ecf4793c1dcec753a1cce471381bcdc6d361acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0c058281208038180a04018080200
private def chordCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x7037fbedeef377badcee36fb6daeab4da1d0646f40d
private def forestInverse : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1c0dfefb7bbcddeeb73b8dbedb6badd66af55a9d469f4da5d26d347a2d0ecf419fcf67765b1ce66f3599cc65f2d95ca64f2591c863f618ec6e33178ac4e230f86c2e130782c0e02ff7ebedf2f77abcebef177bb5d6e973b95c6e16fb75b6d96bb55a6d167b3596c963b1586c15faf576b95bad566b157ab556a953a9546a14fa7536994ba55269147a35168943a1506813f9f4f6793b9d4e671379b4d66933994c6612f974b6592b954a6512793496492391486411f8f476391b8d46631178b456291389446210f87436190b8542611078341609038140600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab552a550a75329548a351285409f4f275389b4d26530974b255289349245208f47235188b45225108743215088341205007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f070375c0c058281208038180a04018080200
private def label : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x67b4996bb124ee7c412a9d8ef84a2335a0c95c88a733c1f94cb173c1519a9a754ea84125a10d4a256b8d230cd2d2af55814890a25669a752cf2884c26f7eae0b4404d2d33d64d47b452593bc158062160d17996b66c3ea31289fe1ac8350401cc4c75d371fd1c9250f15681c830066661af9c102d64868f8eb60f42085cee8f2b75241d8f68154baddd0844e673f91b8910e06f3ea9560e647237514dbbd54804a419a542ac49a4a1b339a5eeb22a11940aed24e25de71197ce2ff5d1707c985b672cdaaf78acae7983b08c82a192fb296ed97dc664f40c3d946c090318d8cbb6ebfe3b1ea262ed23a06808cec25fb8607ad915231f6d1f0450d9cd1652e8473a9e900a8753b60e8acbd42a370219c4da6c522bdca8f8569e9978ab09c4c532a28156947843a6535be568562227961a29b4c3d2252e9ce02bc2f0e870b8cd5a359f116954f7096219850306064ae1b4fc8d49a8388b30dc14053231578de806aa3f45c65a8760e009a182c0714135d23a4e42dc3f0921f37a1c9dcc8c743c9fd4ee9744191798a7d4ade42391b8d6a357391210bd352ef35714094a4554fa792af187cc66d7dad8b0424e2cb4134997ac4e5b3ac0d7c601e0d97598b56bbe62f299f616c6340985cc2c85cb6dfb1b92d0b13671c02c0865622f5bf01d5c828d8db58f01e00
private def dfsCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x1a5b147039db29255b11f0fad9f33cc1a098eba7ed030e86645461eb27ace2fe7e60666ad10087371544228077d783c8d7e5ac569a84de070a78b6148ab491eae78cd2f67a5ec028995a943019c9c350081fddd5d0ea31f76a1526611771ba9a2b84222ce4591c914982c229e4e48b523618ced6a2814e8e3a904902f0af87d1cfdb60b1370abc8e551178c2a4757a85a705b6d7f23c416078a0827533435e8c063ab91cb540a20de56110a41ff6e17276197b1daaa3388242df47346295b2c6a6cd201077735542a8479d884491805bc5e9e86df078abd24d58da59b31cb057cbca1724ac51adb549049e1cf560b215e96311a4a0370bfc414232b940d2825b2bd90e18ac3a4f40ba5b70da6c6dd2814797455c2e867ad904893815c731295d12f171c56e9a6ec82ce6654bb266323aae1f8fafd0f500c4609f875f47aac8dc6b12495c49e4d952ab1267a231346818e8fe9e70c92d66a57a89cb28b79bd4ce9965cce13d7d2d961397abc26e363c6e6ed30187b7556432887bd984c95825cc66a288e0080af581070312518d2e905c7c83553b661773b2e5f94321213234e840238b829e0f3f3b6b81c45bead2294c41eec3652c530643592c4858289a906b75830a12e9613d9df0890d5a1f28a0d98da541009c1bf4e071f5d95bad3acf80da6b78de00
private def finish : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x67f4b97bb928f07d41aaddaf0856bf3fa5cbddc94783ea0d56b27842b5faad2e46ee4a2621506ab593c20bafd5697236f201310a696a2c9c705d7eaa9591b7900988534b51a8e382ebf554ac8dbc8017429a5a8d471c175faaa5646de400ba14d2d46a38e0bafd552b236f2004d0a696a351c705d7c929591b790027afcfe972f77251e0fa8355bb5e10ad7e7f4b97bb928f07d41aad64f0856bf55a5c8dbc944c42a0d56b2784175faad2e46de4026214d2d45938e0bafd552b236f201310a696a351c705d7eaa9591b79002e8534b51a8e382ebf554ac8dbc8013429a5a8d471c175faaa5646de4009a14d2d46a38e0baf9252b236f2004f5f9fd2e5eee4a3c1f506ab76bc215afcfe972f77251ccfa8355ac9e105d7eab4b91b7928988541aad64e382ebf554ac8dbc804c429a5a8b271c175faaa5646de4026214d2d46a38e0bafd552b236f2005d0a696a351c705d7eaa9591b7900268534b51a8e382ebe494ac8dbc8013429a5a8d471c175f24a5646de4009ebf3fa5cbddc94783ea0d56ed7842b5f99d2e46ee4a399bd06ab593c20bafd5697236f201310a6955ac9c705d7eaa9591b7900988534b51a8e382ebf554ac8dbc801f429a5a8d471c175faaa5646de400ba14d2d46a38e0bafd552b236f2004d0a696a351c705d7c929591b790027af
private def parentCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x4fe7d3d9e4ee75399c4de6d359a18a6531984be5d2d964ae55299449cab259214b25219047e3d1d8e46c92488c45c8a4421c4e24408843c7a3c1dc2c72381b8da0d0519c0c6230178b9fc2c158a852f97c099ec241188842f10f8783a1cad3ac32e90b8582a1472048221007839bc0c6e0281208038180a040180802006833d9ccd6632d94c96431d8cc5d130d84c1602fe58bd5e2ed74b9936556cb5c964564b1582bd5cad8d62710a98c61709835228f00a1505f6f97b4e5e6f177bb25d2d734a5c6e16fb723ed96bb55a51489b321ec963b1585055faf576b95b3e564f557ab556a8e5a9546a14fa71be986da55269147a35168943a150680613017cbc5d2e16cb4592c15cad336114d8451284b5784d2612c95279311c8d23912c48441580fc7d1b8d46475178b45628351a444643187436182d8542611074b09e08258140600ff103f5f8fb7d06c34f70c3d5e8f37904de0ef773b5d80d7502dd0e773395c8e371385c0df00374d8db6d365b0d76b355a8d36934743a0cfe7b3b9ccde6b3257cbe5988c3c9b0723905f2f71b8cc5e2970b7c3e1968b35960b02af1f5f958ab555e950a753296eb74515c8609f4f276da9b4d2653097b3a56ca9349245216047235188badd691158432150883a9a05007f3f1f69a7ba59e4f0773b1d4e873391c4e000
private def prevCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x4fe7d3d9e4ee75399c4de6d359a18a6531984be5c4fd4cae5529941a8ab259214b25219047e3d1d8e1ac9248d699c8a4421c4e24408843c7a3c1dc2c72381b8da0d0519c0f317f178b9fc2c158a852f97c099ec241188842f10f8783a1cad3ac32e90b8582a1434048221007839bc0c6e0281208038180a0401808038e6833d9ccd6632d94c96431d8cc5d11535c66602fe584ed42ed74b9936556cb5d5e44c9aad39b95cad8d62710a98c61709835228f00a1505f6f97b4e5e6f177bb0a31f734a5c6e16fb723ed96bb55a51489b321ec963b1585055faf576b95b3e564f557ab556a8e5a9546a14fa71be986da55269147a35168943a150680613017cbc5d2e16cb4592c694ad33d614d8451284b5784d2612c9527d191c8d23912c48441580ff4d1bd246475178b45628351a444643187436182d8542611074b09e08258140600ff103f5f8fb7d06c34f70c3d5e8f37904de0ef773b5d80d7502dd0e773651c8e371385c0df00374d8db6d365b0d76b355a8d36934743a0cfe7b3b9ccde6b3257cbe5988c3c9b04cb905f2f71b8cc5e2970b7c3e1968b35960b02af1f5f958ab555e950a753296eb74515c8609f4f276da9b4d2653097b3a56ca9349245216047235188b31da11158432150883a9a05007f3f1f69a7ba59e4f0773b1d4e873391c4e000
private def jumpCode : ℕ → ℕ := CriticalFifthIdentity.atBit 6 0x21800000190000000000000000150003950000000000000000000000000000002e30000000000000000000000000000000000000000001400000000000000000000000000170000000000000000000011dc0000011c000000000024060b2d40000000000000000000000000000000000012c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001c0000000000000000180000000000000300280000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000000000000000000000000000000000000000285000000000000000000000000000000000000000
private def childCode : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x344613017cbc5d2e16cb4592b95b2a53c9144a04d2612c9589c411c8d85c260c8441c00fafb7cbd8eaf378bbdd86a34b98cae370b7db85b6cb5daad227b3096c963b1584415faf576b81b0d5643157ab556a813a9546a14fa7036980ba55269147a35168943a150681aed6eb357aad4ea34fa6d2e934733d0e833f9ecee73379acce632f96936532723916431f8ec6e33178a8d4670f868b4562982c0c46ff7e87436197a854261107badd209728140600ffb6bf5f8fb7d5a2cef7b2bd5e8f379581e0ef773b5d95a75561d0e773396a6e371385c0dfa6b7696db6d365b0d76b355a8d3693467f3e9ecf2773a9cce26f369acd1893298cc25f2e5f4b2572a94ca170b792c9168b390c823f1e8ec7158ab5546150a7532962712514421e9f4f276169b4d265310682a5606934924520fe47235188b7cbe110f643215088378a05007f3f1f5d67b749e4f0773b1d4e873391c4e0de37370d86b351a4d06733194c863313419ece66b3196ca64b218ec662954a8c2293017e4f272f176ba5c92490b65a914884358ac080ae568f4783b548e470371b291463350a80602f17270582b150a45096132504823110851e1f0f074388a448650e170b054288209044200f071f0187a05024100703014080301004df91adcb64f177230d82bd592bd2e6d2c0fc631b
private def childInv : ℕ → ℕ := CriticalFifthIdentity.atBit 9 0x5429f4ea6d32974aa4d228f46a2eb68742a0d027f3e9ecf2773a9cce343369ae7c213298cc25f2e96cb3319794ca32993c9492478f90c831b8cc5c731388c3e1a2f16c1c530380bfdfa1f7cbddeaf30a84dde0f75ba5cee502b85bedd6d07bf2d4fab459ecd657ad8ec561b057ddf5d76d6eb559ac55ead55aa54ea55170b81bede6eb71b6da6cb61aed6a2351a6d268b401cce66b3196ca06cdd8ec69a4cd86c260b017ebe004ae54ba0649e4d255aad244b258c7e3d1d56c6e35198c2a14f1552c4e2511882821d0d8642d369a842620d058240d2701803fdfcfd46bed16f97c3ddec0b7a3cde4f178201dc7e763add4e97439dcce57238dc472389c0de6e369b0d66a349a0ced505190126230b3c105e2e970b6c964160aec56201ca652031409ebd5e2ec96b95c2dd6c4622acc8642582bd5c3e562ad54a9028e14c365228d44a118a7d3c9d4e0b0569914a5d2c954a09124914823d1c1e4607114894421d0c854220d0481089fc087d3e1ecf4793c1dcec753a1cf59abd56a751a7d36974803d1e88cc65d018f3d9d3017f399bcd664b459cb654ac552a6472051016389c4d2662894492411f0b84226080241200fefa3d1e0ec7439bc0deec351a0cc6571180bc5c2db65ac55691409c4c25b208c44211007ebc1dae06c34190c05c2c150a04c2400
private def downCode : ℕ → ℕ := CriticalFifthIdentity.atBit 1 0x2002819cbbcbdebde5efaffe001000980ce4ef2f797bebdf5ffc002083303bc9de5ef2f7d7febff8006986727793bebde5efaffd1a40
private def cycleCode : ℕ → ℕ := CriticalFifthIdentity.atBit 2 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000201542800040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000001000000014800000000400080550a00000000004005500a02000080140000010000000001000000000000004000000000400015000a0000010000000000040000000520001540a80002a85540000000000100154028080000004000000000400000000040000010020100801500080100000000000000000400001010201500808000010000000aa15500001540a80000000100000000010000000001000000000100000040080402005400200400000000000000001014000000800400000000040000002a855400005502a0000000040000000004000000000400000000040000000000004805508002100000000000000000405000000200100000000010000000aa15500001540a80000000100000000010000000001000000000100000000000012015420008400000000000000001014000000800400000000040000002a855400005502a000000004000000000400000000040000000004000000000400080550a000100000000000000000405000000200100000000010000000001000000000100000000010000000001000000000100000000010000000001000201542800040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400080550a00010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000000400000005200000000100020154280000000001001540280800000040000000004000000400000000000001000000000100005400280000040000000000100000001480005502a0000aa155000000000004005500a0200000010000000001000000000100000040080402005400200400000000000000001000004040805402020000040000002a855400005502a0000000040000000004000000000400000000040000010020100801500080100000000000000000405000000200100000000010000000aa15500001540a80000000100000000010000000001000000000100000000000012015420008400000000000000001014000000800400000000040000002a855400005502a000000004000000000400000000040000000004000000000400080550a000100000000000000000405000000200100000000010000000aa15500001540a8000000010000000001000000000100000000010000000001000201542800040000000000000000101400000080040000000004000000000400000000040000000004000000000400000000040000000004000000000400080550a00010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100020154280004000000000400000000040000000004000000000400000000000001000014000800000400000000040000000000100000001480005502a0000aa155000000000004005500a02000000100000000010000001000000000000004000000000400015000a0000010000000000040005402020000040000002a855400005502a0000000040000000004000000000400000000040000010020100801500080100000000000000000400001010201500808000010000000aa15500001540a80000000100000000010000000001000000000100000040080402005400200400000000000000001014000000800400000000040000002a855400005502a0000000040000000004000000000400000000040000000000004805508002100000000000000000405000000200100000000010000000aa15500001540a8000000010000000001000000000100000000010000000001000201542800040000000000000000101400000080040000000004000000000400000000040000000004000000000400000000040000000004000000000400080550a000100000000000000000405000000200100000000010000000001000000000100000000010000000001000000000100000000010000000001000201542800040000000004000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000400080550a00000000004005500a02000080140000010000000001000000000000004000000000400015000a0000010000000000040000000520001540a80002a85540000000000100154028080000004000000000400000000040000010020100801500080100000000000004000000000010001500808000010000000aa15500001540a80000000100000000010000000001000000000100000040080402005400200400000000000000001000004040805402020000040000002a855400005502a0000000040000000004000000000400000000040000000000004805508002100000000000000000405000000200100000000010000000aa15500001540a80000000100000000010000000001000000000100000000000012015420008400000000000000001014000000800400000000040000002a855400005502a000000004000000000400000000040000000004000000000400080550a000100000000000000000405000000200100000000010000000001000000000100000000010000000001000000000100000000010000000001000201542800002001000000000080040010000800aa01540000000000006a80540400aa055000010000008000a00500000005000280004008000100a800140004008042080000001000001080000001000202800404000a80150002
private def armCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0xf8abc52002000f8a8000000011f897c53e24f11f8a7c4be29f120014047e25f147897c47e29f1378a3c48005011f897c51e25f11f8a7c4de27f130010084001f147887c37e26f107893c41e270210003c55e1ff0ef897c41e24f10789c084000f157883c39e25f10788fc43e270210003c53e22f0df897c41e23f10f89c03e006000f89fc45e29f13f897c4fe2200f8018003e27f1178a3c51e26f137888001e2a0008003c54000001f8a4003e2a0000000000000f150004003e2a00000000000000000000000001f1578a80020000000003c54001000f8a80000000000000000001f14800bc5200100000000000000000007c54000f15000400000000000000000000000007c5400000078a8002000000000000000000078a8002000000f8a8000001f1500000000000000003c54001
private def recCode : ℕ → ℕ := CriticalFifthIdentity.atBit 13 0xa50e706302941080630210084000769c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e83f10790fccde89f567b3fde5000011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f8eeb6f733c57e8af74fd23f400068dc000000000000000000000000000000000fa3322fc44d27f6ec1cfed3100002c6a85f68177d9dd7c336937869e1c0016a5ba8571254ef8b6382550c6e31b0006c3a18ca966b140ba5f55c6c496d780002cc2b50c60decad47594a42cdfa4d0000f7b12678f78cda8c00478c78bda8400078b
private def negativeCode : ℕ → ℕ := CriticalFifthIdentity.atBit 12 0x57b57a3ca3c93c83c73c63c53c43c33c23c13c03bf3be3bd3bc3bb3ba3b93b83b73b62062052042032022013af3ae3ad3ac3ab3aa3a93a83a73a63a53a43a33a23a13a039f39e39d1ed1ec1eb1ea1e91e81e71e61e51e41e31e21e11e003002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b1c91c81c71c61c51c41c31c21c11c01bf1be1bd1bc1bb1ba1b91b81b71b61b51b41b31b21b11b01af35d35c35b35a35935835735635535435335235135034f34e34d34c34b4f94f84f74f64f54f46a26a16a069f4ef4ee4ed4ec4eb4ea4e94e88458448439f19f09ef9ee9ed9ec9eb9ea9e99e89e79e69e59e49e39e29e19e09df9de9dd9dc9db9da9d99d89d79d69d59d49d39d29d19d09cf9ce9cd9cc9cb9ca9c99c89c79c68168158148138128118109be9bd9bc9bb9ba9b99b89b79b69b59b49b39b29b19b09af9ae9ad9ac9ab9aa9a99a89a79a69a59a49a39a29a19a099f99e99db4bcf9cf8cf7cf6b46cf4cf3cf2cf1cf0b40b3fb3eb3db3cb3bce9ce8e96e95e94e93b34b33b3298298198097f97e97d97c97b97a979978977976975974973972971b1fb1eb1db1cb1bb1ab19b18b17b16b15b14b13b12b11b10b0fb0eb0db0cb0bb0ab09b08b07b06b05b04b03b02b01b00aff94f94e94d94c94b94a949948947af5af4af3af2af1af0aefaeeaedaecaebaeaae9ae8ae7ae6ae5ae4ae3ae2ae1c8fc8ec8dc8cadc92c92b92a92992877877777677577477377277177076f76e5be5bd40d40c5ba5b95b85b75b65b55b45b35b25b15b05af5ae5ad75b75a7597587577567557547535a35a25a15a059f59e59d59c59b59a59959859759659559459359259159058f58e58d58c58b58a58958858758658558458358258158057f57e57d57c19215b12d1272ca1180e50c30c20bd0b20b009706d05803f03111b
def alpha (i : Fin 10) : ℕ := alphaCode i.val
def beta (j : Fin 431) : ℕ := betaCode j.val
def colour (e : Fin 10 × Fin 431) : Fin 3861 := Fin.ofNat 3861 (alpha e.1+beta e.2)
def pivotCell (g : Fin 3861) : Fin 10 × Fin 431 := finProdFinEquiv.symm (Fin.ofNat 4310 (pivotCode g.val))
def freeCell (d : Fin 449) : Fin 10 × Fin 431 := finProdFinEquiv.symm (Fin.ofNat 4310 (freeCode d.val))
private def opposite (d : Fin 449) : Fin 10 × Fin 431 := finProdFinEquiv.symm (Fin.ofNat 4310 (negativeCode d.val))
private def forward : Fin 3861 ⊕ Fin 449 → Fin 10 × Fin 431 := Sum.elim pivotCell freeCell
private def backward (e : Fin 10 × Fin 431) : Fin 3861 ⊕ Fin 449 :=
  let i := inverseCode (finProdFinEquiv e).val
  if i<3861 then .inl (Fin.ofNat 3861 i) else .inr (Fin.ofNat 449 (i-3861))
private abbrev pivotInversePred (i : Fin 3861) : Prop :=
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
private def pivotInverseUntil3861 : CriticalFifthIdentity.Read pivotInversePred 3861 :=
  CriticalFifthIdentity.extend pivotInversePred (pivotInverseUntil3850) 11 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotInverse (i : Fin 3861) : pivotInversePred i := pivotInverseUntil3861.holds i i.isLt
private abbrev freeInversePred (i : Fin 449) : Prop :=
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
private def freeInverseUntil449 : CriticalFifthIdentity.Read freeInversePred 449 :=
  CriticalFifthIdentity.extend freeInversePred (freeInverseUntil448) 1 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem freeInverse (i : Fin 449) : freeInversePred i := freeInverseUntil449.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem left : Function.LeftInverse backward forward := by
  rintro (g|d)
  · exact pivotInverse g
  · exact freeInverse d
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pos : (Fin 3861 ⊕ Fin 449) ≃ (Fin 10 × Fin 431) where
  toFun := forward
  invFun := backward
  left_inv := left
  right_inv := CriticalFifthIdentity.right_of_left forward backward left (by simp)
private abbrev pivotColourPred (i : Fin 3861) : Prop :=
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
private def pivotColourUntil3861 : CriticalFifthIdentity.Read pivotColourPred 3861 :=
  CriticalFifthIdentity.extend pivotColourPred (pivotColourUntil3825) 36 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pivotColour (i : Fin 3861) : pivotColourPred i := pivotColourUntil3861.holds i i.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pivot (g : Fin 3861) : colour (pos (.inl g))=g := pivotColour g
def norm (d : Fin 449) (l : Fin 10) : ZMod 7723 := B431Numbers.data.normal d l
def probe (l : Fin 10) : Fin 449 := Fin.ofNat 449 (probeCode l.val)
def ch (c : Fin 19) : Fin 449 := Fin.ofNat 449 (chordCode c.val)
def cycles (d : Fin 449) (c : Fin 19) : ZMod 7723 :=
  let v := cycleCode (d.val*19+c.val)
  if v=2 then -1 else (v : ZMod 7723)
def arm (i : Fin 10) (c : Fin 19) : ZMod 7723 := (armCode (c.val*10+i.val) : ZMod 7723)
def recov (c : Fin 19) (i : Fin 10) : ZMod 7723 := (recCode (c.val*10+i.val) : ZMod 7723)
private def tree (t : Fin 430) : Fin 449 := Fin.ofNat 449 (treeCode t.val)
private def forestForward : Fin 430 ⊕ Fin 19 → Fin 449 := Sum.elim tree ch
private def forestBack (e : Fin 449) : Fin 430 ⊕ Fin 19 :=
  let j := forestInverse e.val
  if j<430 then .inl (Fin.ofNat 430 j) else .inr (Fin.ofNat 19 (j-430))
private abbrev treeInversePred (i : Fin 430) : Prop :=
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
private def treeInverseUntil430 : CriticalFifthIdentity.Read treeInversePred 430 :=
  CriticalFifthIdentity.extend treeInversePred (treeInverseUntil375) 55 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeInverse (i : Fin 430) : treeInversePred i := treeInverseUntil430.holds i i.isLt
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
private def forest : (Fin 430 ⊕ Fin 19) ≃ Fin 449 where
  toFun := forestForward
  invFun := forestBack
  left_inv := forestLeft
  right_inv := CriticalFifthIdentity.right_of_left forestForward forestBack forestLeft (by simp)
private def height (v : Fin 431) : ℕ := label v.val
private def stop (v : Fin 431) : ℕ := finish v.val
private def parent (v : Fin 431) : Fin 431 := Fin.ofNat 431 (parentCode v.val)
private def prev (v : Fin 431) : Fin 431 := Fin.ofNat 431 (prevCode v.val)
private def jumps (v : Fin 431) : ℕ := jumpCode v.val
private def child (t : Fin 430) : Fin 431 := Fin.ofNat 431 (childCode t.val)
private def down (t : Fin 430) : Bool := downCode t.val==1
private def head (d : Fin 449) : Fin 431 := (freeCell d).2
private def tail (d : Fin 449) : Fin 431 := (opposite d).2
private abbrev heightInvPred (v : Fin 431) : Prop :=
  Fin.ofNat 431 (dfsCode (height v))=v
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
private def heightInvUntil431 : CriticalFifthIdentity.Read heightInvPred 431 :=
  CriticalFifthIdentity.extend heightInvPred (heightInvUntil375) 56 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem heightInv (v : Fin 431) : heightInvPred v := heightInvUntil431.holds v v.isLt
private abbrev childInvOkPred (t : Fin 430) : Prop :=
  Fin.ofNat 430 (childInv (child t).val)=t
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
private def childInvOkUntil430 : CriticalFifthIdentity.Read childInvOkPred 430 :=
  CriticalFifthIdentity.extend childInvOkPred (childInvOkUntil375) 55 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem childInvOk (t : Fin 430) : childInvOkPred t := childInvOkUntil430.holds t t.isLt
private abbrev verticesPred (v : Fin 431) : Prop :=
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
private def verticesUntil431 : CriticalFifthIdentity.Read verticesPred 431 :=
  CriticalFifthIdentity.extend verticesPred (verticesUntil416) 15 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem vertices (v : Fin 431) : verticesPred v := verticesUntil431.holds v v.isLt
private abbrev edgesPred (t : Fin 430) : Prop :=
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
private def edgesUntil430 : CriticalFifthIdentity.Read edgesPred 430 :=
  CriticalFifthIdentity.extend edgesPred (edgesUntil400) 30 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem edges (t : Fin 430) : edgesPred t := edgesUntil430.holds t t.isLt
private abbrev treeRowsPred (t : Fin 430) : Prop :=
  ∀ c : Fin 19, cycles (tree t) c=
    -(CriticalForestChart.intervalPotential (K:=ZMod 7723) height stop child down t (head (ch c))-
      CriticalForestChart.intervalPotential (K:=ZMod 7723) height stop child down t (tail (ch c)))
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
private def treeRowsUntil430 : CriticalFifthIdentity.Read treeRowsPred 430 :=
  CriticalFifthIdentity.extend treeRowsPred (treeRowsUntil424) 6 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem treeRows (t : Fin 430) : treeRowsPred t := treeRowsUntil430.holds t t.isLt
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
private abbrev oppositeOkPred (d : Fin 449) : Prop :=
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
private def oppositeOkUntil449 : CriticalFifthIdentity.Read oppositeOkPred 449 :=
  CriticalFifthIdentity.extend oppositeOkPred (oppositeOkUntil420) 29 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem oppositeOk (d : Fin 449) : oppositeOkPred d := oppositeOkUntil449.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readCells (v : Fin 449 → ZMod 7723)
    (balanced : ∀ j,(∑ d,CriticalForestChart.incidence (K:=ZMod 7723)
      (fun e => (pos (.inl (colour (pos (.inr e))))).2)
      (fun e => (pos (.inr e)).2) j d*v d)=0) (d : Fin 449) :
    v d=∑ c,cycles d c*v (ch c) := by
  have labels : Function.Injective height :=
    (show Function.LeftInverse (fun k : ℕ => Fin.ofNat 431 (dfsCode k)) height from heightInv).injective
  have children : Function.Injective child :=
    (show Function.LeftInverse (fun x : Fin 431 => Fin.ofNat 430 (childInv x.val)) child from childInvOk).injective
  refine CriticalForestChart.interval_cell_recover forest tail head height stop parent prev jumps child down
    cycles labels children (fun t => (edges t).1) (fun j => (vertices j).1) (fun j => (vertices j).2.1)
    (fun j => (vertices j).2.2.1) (fun j => (vertices j).2.2.2.1) (fun j => (vertices j).2.2.2.2)
    (fun t => (edges t).2) treeRows chordRows v ?_ d
  have tailEq : tail=fun e => (pos (.inl (colour (pos (.inr e))))).2 :=
    funext fun e => congrArg Prod.snd (oppositeOk e)
  have headEq : head=fun e => (pos (.inr e)).2 := rfl
  simpa only [tailEq,headEq] using balanced
private abbrev armNumeralsPred (i : Fin 10) : Prop :=
  ∀ c : Fin 19, arm i c=CriticalFifthIdentity.fold 449 (fun k =>
    let d := Fin.ofNat 449 k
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
private abbrev chordNumeralsPred (c : Fin 19) : Prop :=
  ∀ j : Fin 19, (if c=j then (1:ZMod 7723) else 0)=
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
theorem chordEq (c j : Fin 19) : (if c=j then (1:ZMod 7723) else 0)=
    (∑ i,recov c i*arm i j)+∑ l,norm (ch c) l*cycles (probe l) j := by
  simp only [CriticalFifthIdentity.sum_as_fold]
  exact chordNumerals c j
private abbrev normNumeralsPred (d : Fin 449) : Prop :=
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
private def normNumeralsUntil449 : CriticalFifthIdentity.Read normNumeralsPred 449 :=
  CriticalFifthIdentity.extend normNumeralsPred (normNumeralsUntil444) 5 (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normNumerals (d : Fin 449) : normNumeralsPred d := normNumeralsUntil449.holds d d.isLt
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem readNormal (d : Fin 449) (l : Fin 10) : norm d l=∑ c,cycles d c*norm (ch c) l := by
  rw [CriticalFifthIdentity.sum_as_fold]
  exact normNumerals d l
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem common (f : Fin 10 × Fin 431 → ZMod 7723)
    (zero : ∀ g : Fin 3861,(∑ e,if colour e=g then f e else 0)=0) (e : Fin 10 × Fin 431) :
    f e=∑ d,CriticalOrbitChart.entry (K:=ZMod 7723) pos colour d e*f (pos (.inr d)) :=
  CriticalOrbitChart.recover pos colour pivot f zero e
end B431Physical
namespace B431Physical
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem identity (f : Fin 10 × Fin 431 → ZMod 7723)
    (zero : ∀ g : Fin 3861,(∑ e,if colour e=g then f e else 0)=0)
    (row : ∀ i,(∑ j,f (i,j))=0) (col : ∀ j,(∑ i,f (i,j))=0) :
    ∃ c : Fin 10 → ZMod 7723,∀ d : Fin 449,f (pos (.inr d))=∑ l,norm d l*c l := by
  let : Fact (Nat.Prime 7723) := ⟨by norm_num⟩
  exact CriticalForestOrbit.orbit_forest_identity pos colour pivot norm probe ch cycles arm recov
    readCells readArms chordEq readNormal f zero row col
end B431Physical

end

section

namespace B431Physical
open CriticalOrbitVerifier
def chart : Chart 7723 10 431 3861 10 449 where
  α := alpha
  β := beta
  pos := pos
  norm := norm
  pivot := pivot
  identity := identity
end B431Physical
namespace Friedland431
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
local instance : Fact (Nat.Prime 7723) := ⟨by norm_num⟩
private abbrev chartColorsPred (d : Fin 449) : Prop := B431Numbers.data.color d = (CriticalOrbitVerifier.colour (r:=3861) B431Physical.chart.α B431Physical.chart.β (B431Physical.chart.pos (.inr d))).val
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough24 : CriticalFifthIdentity.Read chartColorsPred 24 :=
  CriticalFifthIdentity.extend chartColorsPred (CriticalFifthIdentity.start chartColorsPred) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough48 : CriticalFifthIdentity.Read chartColorsPred 48 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough24) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough72 : CriticalFifthIdentity.Read chartColorsPred 72 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough48) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough96 : CriticalFifthIdentity.Read chartColorsPred 96 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough72) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough120 : CriticalFifthIdentity.Read chartColorsPred 120 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough96) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough144 : CriticalFifthIdentity.Read chartColorsPred 144 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough120) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough168 : CriticalFifthIdentity.Read chartColorsPred 168 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough144) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough192 : CriticalFifthIdentity.Read chartColorsPred 192 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough168) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough216 : CriticalFifthIdentity.Read chartColorsPred 216 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough192) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough240 : CriticalFifthIdentity.Read chartColorsPred 240 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough216) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough264 : CriticalFifthIdentity.Read chartColorsPred 264 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough240) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough288 : CriticalFifthIdentity.Read chartColorsPred 288 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough264) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough312 : CriticalFifthIdentity.Read chartColorsPred 312 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough288) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough336 : CriticalFifthIdentity.Read chartColorsPred 336 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough312) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough360 : CriticalFifthIdentity.Read chartColorsPred 360 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough336) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough384 : CriticalFifthIdentity.Read chartColorsPred 384 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough360) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough408 : CriticalFifthIdentity.Read chartColorsPred 408 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough384) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough432 : CriticalFifthIdentity.Read chartColorsPred 432 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough408) 24 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private def chartColorsThrough449 : CriticalFifthIdentity.Read chartColorsPred 449 :=
  CriticalFifthIdentity.extend chartColorsPred (chartColorsThrough432) 17 (by decide +kernel)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
private theorem chartColors (d : Fin 449) : chartColorsPred d := chartColorsThrough449.holds d d.isLt
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 22000 in
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,431,3775] 3861 :=
  B431Numbers.rank_from_chart B431Physical.chart chartColors (fun _ _ => rfl)
end Friedland431

end
