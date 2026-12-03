import FriedlandTwoFifthsPropagation

/-! Passage from a generic CP rank to the spanning tangent used for gluing.
The Jacobian proof was checked against the original Friedland definitions. -/

namespace FriedlandSeventyConverse
open FriedlandPeriodCore

namespace CriticalHigher.Jacobian

open Polynomial

/-- Among the nonzero polynomial relations of an algebraic element in
characteristic zero, a least-degree relation has nonvanishing derivative
at that element. The coefficient domain need not be a field. -/
theorem separable_relation {R A : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [Algebra R A] (faithful : Function.Injective (algebraMap R A))
    (x : A) (hx : IsAlgebraic R x) :
    ∃ p : R[X], aeval x p=0 ∧ aeval x p.derivative≠0 := by
  classical
  let relation (n : ℕ) := ∃ p : R[X], p.natDegree=n ∧ p≠0 ∧ aeval x p=0
  obtain ⟨p,nonzero,vanishes⟩ := hx
  have exists_rel : ∃ n, relation n := ⟨p.natDegree,p,rfl,nonzero,vanishes⟩
  obtain ⟨q,degree,nz,zero⟩ := Nat.find_spec exists_rel
  have pos : q.natDegree≠0 := by
    intro const
    have eq := Polynomial.eq_C_of_natDegree_eq_zero const
    have atC : algebraMap R A (q.coeff 0)=0 := by
      calc
        _ = aeval x (C (q.coeff 0)) := (Polynomial.aeval_C _ _).symm
        _ = 0 := eq ▸ zero
    have c0 : q.coeff 0=0 := faithful (atC.trans (map_zero _).symm)
    exact nz (eq.trans (by rw [c0,map_zero]))
  refine ⟨q,zero,?_⟩
  intro repeated
  have least := Nat.find_min' exists_rel (show relation q.derivative.natDegree from
    ⟨q.derivative,rfl,Polynomial.derivative_ne_zero.mpr pos,repeated⟩)
  have strict := Polynomial.natDegree_derivative_lt pos
  omega

/-- A derivation on an integral domain vanishes on elements algebraic
over a subalgebra on which it vanishes. -/
theorem derivation_zero_of_algebraic {k A : Type*} [Field k] [CommRing A] [IsDomain A] [CharZero A]
    [Algebra k A] (D : Derivation k A A) (S : Subalgebra k A)
    (kill : ∀ c : S, D (c:A)=0) (x : A) (hx : IsAlgebraic S x) : D x=0 := by
  let d : Derivation S A A := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a b
      change D ((a:A)*b) = (a:A)*D b
      rw [D.leibniz,kill,smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have embedding : Function.Injective (algebraMap S A) := Subtype.val_injective
  obtain ⟨p,zero,nz⟩ := separable_relation embedding x hx
  have eq := d.map_aeval p x
  rw [zero,map_zero,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left nz

end CriticalHigher.Jacobian

namespace CriticalHigher.Jacobian

open MvPolynomial

/-- The ordinary square Jacobian of any polynomial transcendence basis
has nonzero determinant already in the polynomial ring. -/
theorem basis_jacobian_det_ne_zero {k J : Type*} [Field k] [CharZero k]
    [Fintype J] [DecidableEq J] (y : J → MvPolynomial J k) (basis : IsTranscendenceBasis k y) :
    (Matrix.of (fun i j : J => MvPolynomial.pderiv j (y i))).det ≠ 0 := by
  classical
  let A := MvPolynomial J k
  let M : Matrix J J A := Matrix.of fun i j => MvPolynomial.pderiv j (y i)
  intro singular
  obtain ⟨v,nz,kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=M)).mpr singular
  let D : Derivation k A A := ∑ j, v j • MvPolynomial.pderiv j
  have action (p : A) : D p = ∑ j, v j * MvPolynomial.pderiv j p := by
    have by_finset (s : Finset J) : (∑ j ∈ s, v j • MvPolynomial.pderiv j : Derivation k A A) p =
        ∑ j ∈ s, v j * MvPolynomial.pderiv j p := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj ih => simp [hj,ih,smul_eq_mul]
    exact by_finset _
  let S := Algebra.adjoin k (Set.range y)
  have vanish (i : J) : D (y i)=0 := by
    rw [action]
    have he := congrFun kernel i
    simpa only [M,Matrix.mulVec, dotProduct,Matrix.of_apply,mul_comm,Pi.zero_apply] using he
  have killed : Set.EqOn D (0 : Derivation k A A) (Set.range y) := by
    rintro _ ⟨j,rfl⟩
    exact vanish j
  have kill (c : S) : D (c:A)=0 := Derivation.eqOn_adjoin killed c.property
  apply nz
  funext j
  have dx := derivation_zero_of_algebraic D S kill (MvPolynomial.X j) (basis.isAlgebraic.1 _)
  change v j = 0
  simpa [action,MvPolynomial.pderiv_X,Pi.single_apply,mul_ite] using dx

/-- Complete the specified output rows to the Jacobian of a polynomial
transcendence basis. The completion has a nonzero polynomial determinant. -/
theorem jacobian_completion {k I J : Type} [Field k] [CharZero k] [Fintype J] [DecidableEq J]
    (f : I → MvPolynomial J k) (hf : AlgebraicIndependent k f) :
    ∃ M : Matrix J J (MvPolynomial J k), M.det≠0 ∧ ∃ e : I ↪ J,
      ∀ i j, M (e i) j=MvPolynomial.pderiv j (f i) := by
  classical
  obtain ⟨s,incl,basis⟩ := exists_isTranscendenceBasis_superset hf.coe_range
  let q := Classical.choice (Cardinal.eq.mp (basis.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial J k)))
  let y (j : J) : MvPolynomial J k := (q.symm j).val
  have hy : IsTranscendenceBasis k y := basis.comp_equiv q.symm
  let e : I ↪ J := ⟨fun i => q ⟨f i,incl (Set.mem_range_self i)⟩,by
    intro i j eq
    exact hf.injective (congrArg Subtype.val (q.injective eq))⟩
  have emb (i : I) : y (e i)=f i := by
    change (q.symm (q ⟨f i,incl (Set.mem_range_self i)⟩)).val = _
    rw [Equiv.symm_apply_apply]
  exact ⟨Matrix.of (fun i j : J => MvPolynomial.pderiv j (y i)),basis_jacobian_det_ne_zero y hy,
    e,fun i j => congrArg (MvPolynomial.pderiv j) (emb i)⟩

end CriticalHigher.Jacobian

namespace CriticalHigher.Jacobian

open MvPolynomial

/-- An injective map on the polynomial coefficients preserves the full row
rank of the Jacobian of algebraically independent outputs. -/
theorem jacobian_rows_independent_over {k I J L : Type} [Field k] [CharZero k] [Fintype J] [Field L]
    (f : I → MvPolynomial J k) (hf : AlgebraicIndependent k f)
    (φ : MvPolynomial J k →+* L) (injective : Function.Injective φ) :
    LinearIndependent L (M := J → L) (fun (i : I) (j : J) => φ (MvPolynomial.pderiv j (f i))) := by
  classical
  obtain ⟨M,hd,e,rows⟩ := jacobian_completion f hf
  have mapped : (M.map φ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact fun eq => hd (injective (eq.trans φ.map_zero.symm))
  have lin : LinearIndependent L (fun i : J => M.map φ i) := Matrix.linearIndependent_rows_of_det_ne_zero mapped
  have smaller := lin.comp e e.injective
  have eq : (fun i : J => M.map φ i) ∘ e = (fun (i : I) (j : J) => φ (MvPolynomial.pderiv j (f i))) := by
    funext i j
    exact congrArg φ (rows i j)
  exact eq ▸ smaller

/-- The rows in particular are independent over the field of rational functions. -/
theorem jacobian_rows_independent {k I J : Type} [Field k] [CharZero k] [Fintype J]
    (f : I → MvPolynomial J k) (hf : AlgebraicIndependent k f) :
    let A := MvPolynomial J k
    let L := FractionRing A
    LinearIndependent L (M := J → L) (fun (i : I) (j : J) => algebraMap A L (MvPolynomial.pderiv j (f i))) := by
  intro A L
  exact jacobian_rows_independent_over f hf (algebraMap A L) (IsFractionRing.injective A L)

/-- Some actual scalar specialization has a surjective Jacobian. -/
theorem exists_surjective_jacobian {k I J : Type} [Field k] [CharZero k] [Fintype J]
    (f : I → MvPolynomial J k) (hf : AlgebraicIndependent k f) :
    ∃ x : J → k, Function.Surjective
      (Matrix.of (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i)))).mulVec := by
  classical
  obtain ⟨M,hd,e,rows⟩ := jacobian_completion f hf
  obtain ⟨x,hx⟩ : ∃ x : J → k, MvPolynomial.eval x M.det ≠ 0 := by
    by_contra! vanishes
    exact hd (MvPolynomial.funext fun x => by rw [vanishes x,map_zero])
  have good : (M.map (MvPolynomial.eval x)).det ≠ 0 := by
    rwa [← RingHom.mapMatrix_apply,← RingHom.map_det]
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr good))
  refine ⟨x,?_⟩
  intro b
  let values : J → k := Function.extend e b (fun _ => 0)
  obtain ⟨v,hv⟩ := surj values
  refine ⟨v,funext fun i => ?_⟩
  have row := congrFun hv (e i)
  simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.map_apply,rows,values,
    e.injective.extend_apply] using row

end CriticalHigher.Jacobian

namespace CriticalHigher.GenericTangent

open MvPolynomial Set Arxiv.«0805.3777»
open scoped Topology

/-- A polynomial relation among the coordinates vanishes on the whole image.
If the image contains an open set, the only such relation is zero. -/
private lemma independent_of_image_interior {I J : Type} (F : J → MvPolynomial I ℂ)
    (h : (interior (Set.range (fun x : I → ℂ => fun j => eval x (F j)))).Nonempty) :
    AlgebraicIndependent ℂ F := by
  apply algebraicIndependent_iff.mpr
  intro Q hQ
  by_contra hne
  have sub : Set.range (fun x : I → ℂ => fun j => eval x (F j)) ⊆
      {y : J → ℂ | eval y Q=0} := by
    rintro _ ⟨x,rfl⟩
    change eval (fun j => eval x (F j)) Q=0
    rw [← CriticalReduction.eval_substitution F x Q,hQ,map_zero]
  obtain ⟨y,hy⟩ := h
  have bad := interior_mono sub hy
  rw [CriticalReduction.interior_polynomial_zero_locus Q hne] at bad
  exact bad

/-- Contracting one Jacobian row with a variation differentiates each summand
in each of its three factors. The indices may repeat. -/
private lemma trilinear_jacobian_action {I J S : Type} [Fintype I] [Fintype S]
    (a b c : S → J → I) (base v : I → ℂ) (j : J) :
    let F (q : J) : MvPolynomial I ℂ := ∑ t, X (a t q) * (X (b t q) * X (c t q))
    (Matrix.of (fun q i => eval base (pderiv i (F q)))).mulVec v j =
      ∑ t : S, (v (a t j)*(base (b t j)*base (c t j)) +
        base (a t j)*(v (b t j)*base (c t j)) + base (a t j)*(base (b t j)*v (c t j))) := by
  classical
  intro F
  let D (p : MvPolynomial I ℂ) := ∑ i : I, eval base (pderiv i p) * v i
  have var (i : I) : D (X i) = v i := by
    have term (k : I) : eval base (pderiv k (X i : MvPolynomial I ℂ)) * v k =
        if k=i then v i else 0 := by
      by_cases eq : k=i
      · subst k
        simp
      · rw [pderiv_X_of_ne (Ne.symm eq),map_zero,zero_mul,if_neg eq]
    simp only [D,term]
    simp
  have prod (p q : MvPolynomial I ℂ) : D (p*q) = D p * eval base q + eval base p * D q := by
    dsimp only [D]
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pderiv_mul,map_add,map_mul]
    ring
  have sum (f : S → MvPolynomial I ℂ) : D (∑ t, f t) = ∑ t, D (f t) := by
    simp only [D,map_sum,Finset.sum_mul]
    exact Finset.sum_comm
  change D (F j) = _
  dsimp only [F]
  rw [sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [prod,var,map_mul,eval_X]
  ring

/-- A generic complex CP rank gives a spanning tangent at the same number of
summands. The parametrization uses all three vectors of every summand. -/
lemma of_generic {a b n r : ℕ} (h : IsGenericRank [a,b,n] r) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
      ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  classical
  obtain ⟨U,hopen,hdense,hrank⟩ := h
  obtain ⟨E,hE⟩ := CriticalReduction.rectangular_indices a b n
  let P := Fin r × (Fin a ⊕ (Fin b ⊕ Fin n))
  let first (t : Fin r) (q : HolorIndex [a,b,n]) : P := (t,.inl (E q).1)
  let second (t : Fin r) (q : HolorIndex [a,b,n]) : P := (t,.inr (.inl (E q).2.1))
  let third (t : Fin r) (q : HolorIndex [a,b,n]) : P := (t,.inr (.inr (E q).2.2))
  let F (q : HolorIndex [a,b,n]) : MvPolynomial P ℂ :=
    ∑ t : Fin r, X (first t q) * (X (second t q) * X (third t q))
  have covered : U ⊆ Set.range (fun x : P → ℂ => fun q => eval x (F q)) := by
    intro T hT
    obtain ⟨x,y,z,decomp⟩ := CriticalReduction.sum_coordinates E hE T r (hrank T hT).le
    let pack (p : P) := p.2.elim (x p.1) (Sum.elim (y p.1) (z p.1))
    refine ⟨pack,funext fun q => ?_⟩
    simpa only [F,map_sum,map_mul,eval_X,pack,first,second,third,Sum.elim_inl,Sum.elim_inr,mul_assoc] using decomp q
  have independent := independent_of_image_interior F (hdense.nonempty.mono (interior_maximal covered hopen))
  obtain ⟨base,onto⟩ := CriticalHigher.Jacobian.exists_surjective_jacobian F independent
  refine ⟨fun t i => base (t,.inl i), fun t j => base (t,.inr (.inl j)),
    fun t k => base (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨v,hv⟩ := onto (fun q => T (E q).1 (E q).2.1 (E q).2.2)
  refine ⟨fun t i => v (t,.inl i), fun t j => v (t,.inr (.inl j)),
    fun t k => v (t,.inr (.inr k)), ?_⟩
  intro i j k
  let q := E.symm (i,j,k)
  have eq := (congrFun hv q).symm.trans (trilinear_jacobian_action first second third base v q)
  simpa only [first,second,third,q,Equiv.apply_symm_apply] using eq

end CriticalHigher.GenericTangent

end FriedlandSeventyConverse

#print axioms FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic
