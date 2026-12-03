import FriedlandCompleteLine
import FriedlandMultiwayCofinite
import OffRayGluing
import Batteries.Tactic.OpenPrivate

/-! # Donor proofs above the two-fifths line

Let T(b) be floor(43(b+8)/5). FriedlandRaisedDonors.cofinite_114 proves the
parameter-count generic complex rank at [10,b,T(b)+1] for every b≥6293
outside the six residues 25, 26, 27, 50, 98, 99 modulo 120.
FriedlandRaisedDonors.favorable holds at all critical b≥195 on 56 classes.
FriedlandRaisedDonors.arbitrary_raised_band gives an explicit infinite
family for every fixed positive offset d, including seven third widths
T(b)+d−6 through T(b)+d. The switched-incidence square, positive cross,
neutral cone, list gluing, and two bounds on their scope are included. -/

/- Exact arithmetic for the first raised parallel of the ten-dimensional two-fifths line. -/

namespace FriedlandRaised

open FriedlandTwoFifths (third price)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq
  from FriedlandTwoFifthsPropagation

/-- Dimension-count prediction at an arbitrary nonnegative displacement above the rounded line. -/
abbrev predicted (b d : ℕ) := 10*b*(third b+d) ⌈/⌉ (10+b+(third b+d)-2)

abbrev highCharge (s : ℕ) : Prop :=
  s=0 ∨ s=1 ∨ s=2 ∨ s=24 ∨ s=48 ∨ s=49 ∨ s=72 ∨ s=73 ∨ s=74 ∨ s=96 ∨ s=97

abbrev jump (s : ℕ) : Prop := highCharge s ∨ FriedlandPeriod120.lowCharge s
abbrev bonus (s : ℕ) := if highCharge s then 1 else 0
abbrev baseline (b : ℕ) := 9*b-b/24
abbrev affine (b : ℕ) := baseline b+bonus (b%120)
abbrev chargeException (b : ℕ) : Prop := b=0 ∨ b=1 ∨ b=2 ∨ b=73 ∨ b=74 ∨ b=193 ∨ b=194
abbrev jumpException (b : ℕ) : Prop := chargeException b ∨ b=70 ∨ b=71

/-- The full critical test for every vertical shift. In particular the first
critical middle width for one added slice is 195. -/
theorem critical_iff (b d : ℕ) (ordered : 10 ≤ b) :
    third b + d ≤ 9*(b-1) ↔ 384+5*d < 2*b := by
  unfold third
  omega

theorem critical_one (b : ℕ) (ordered : 10 ≤ b) : third b+1 ≤ 9*(b-1) ↔ 195 ≤ b := by
  rw [critical_iff b 1 ordered];omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem balances : ∀ i : Fin 120, FriedlandPeriod120.Balanced i.val (FriedlandPeriod120.rise i.val+1)
    (baseline i.val+bonus i.val) := by decide

/-- Affine count on every residue, starting at the second full 120-period. -/
theorem price_in_periods (m s : ℕ) (early : 2 ≤ m) (size : s < 120) :
    predicted (120*m+s) 1 = 1075*m+baseline s+bonus s := by
  have formula:=FriedlandPeriod120.price_exact m s (FriedlandPeriod120.rise s+1) (baseline s+bonus s)
    early (balances ⟨s,size⟩)
  unfold predicted
  rw [FriedlandPeriod120.rise_eq m s]
  simpa only [Nat.add_assoc] using formula

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem finite_prefix :
    ∀ i : Fin 240, predicted i.val 1=affine i.val-(if chargeException i.val then 1 else 0) := by decide

/-- Exactly seven finite widths in the full natural domain miss the residue formula.
They all lie to the left of the first critical width. -/
theorem all_counts (b : ℕ) :
    predicted b 1=affine b-(if chargeException b then 1 else 0) := by
  by_cases pre : b < 240
  · exact finite_prefix ⟨b,pre⟩
  let m:=b/120
  let s:=b%120
  have size : s < 120 := Nat.mod_lt _ (by decide)
  have bs : 120*m+s=b := Nat.div_add_mod b 120
  have main:=price_in_periods m s (by dsimp only [m];omega) size
  rw [bs] at main
  have no : ¬chargeException b := by unfold chargeException;omega
  simp only [if_neg no,Nat.sub_zero,affine]
  change predicted b 1=baseline b+bonus s
  rw [main]
  dsimp only [baseline];omega

theorem critical_count (b : ℕ) (critical : 195 ≤ b) : predicted b 1=affine b := by
  rw [all_counts,if_neg (show ¬chargeException b by unfold chargeException;omega),Nat.sub_zero]

private theorem disjoint_charges (s : ℕ) :
    ¬(highCharge s ∧ FriedlandPeriod120.lowCharge s) := by
  unfold highCharge FriedlandPeriod120.lowCharge;omega

/-- A raised slice increases the old count precisely on the 15 distinct jump residues
in the critical range. -/
theorem price_one (b : ℕ) (critical : 195 ≤ b) :
    predicted b 1=price b + (if jump (b%120) then 1 else 0) := by
  rw [critical_count b critical,FriedlandCompleteLine.count_eq b (by omega)]
  unfold affine baseline FriedlandCompleteLine.closedRank jump bonus
  have excl:=disjoint_charges (b%120)
  by_cases h : highCharge (b%120) <;> by_cases l : FriedlandPeriod120.lowCharge (b%120) <;> 
    simp [h,l] at *
  all_goals omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem jump_prefix : ∀ i : Fin 195, predicted i.val 1=price i.val+
      (if jump (i.val%120) ∧ ¬jumpException i.val then 1 else 0) := by decide

/-- Complete old-to-new comparison, including the two additional finite
exceptions at b=70 and b=71 caused by the old ray's own initial behavior. -/
theorem all_jumps (b : ℕ) : predicted b 1=price b+
    (if jump (b%120) ∧ ¬jumpException b then 1 else 0) := by
  by_cases critical : 195 ≤ b
  · have no : ¬jumpException b := by unfold jumpException chargeException;omega
    simpa only [no,not_false_eq_true,and_true] using price_one b critical
  · exact jump_prefix ⟨b,by omega⟩

theorem period (b : ℕ) (critical : 195 ≤ b) : predicted (b+120) 1=predicted b 1+1075 := by
  rw [critical_count b critical,critical_count (b+120) (by omega)]
  unfold affine baseline
  rw [show (b+120)%120=b%120 by omega]
  omega

abbrev normalHeight (b : ℕ) := 9*(b-1)+1-predicted b 1
abbrev seedWidth (s : ℕ) := 192+s%24+24*bonus s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem heights_table : ∀ s : Fin 120, 193 ≤ seedWidth s.val ∧ seedWidth s.val ≤ 218 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem seed_widths_attained : ∀ i : Fin 26, ∃ s : Fin 120, seedWidth s.val=193+i.val := by decide

/-- The finite arithmetic interface for normal-height inductions, including
every critical width in the initial incomplete period. -/
theorem coordinates (b : ℕ) (critical : 195 ≤ b) :
    let s:=b%120
    let K:=seedWidth s
    let H:=normalHeight b
    193 ≤ K ∧ K ≤ 218 ∧ b=24*H+K ∧ H=b/24-8-bonus s ∧
      predicted b 1=215*H+9*K-8 ∧ third b+1=43*(b+8)/5+1 := by
  intro s K H
  have size : s < 120 := Nat.mod_lt _ (by decide)
  have bound:=heights_table ⟨s,size⟩
  have cnt:=critical_count b critical
  have qr:=Nat.div_add_mod b 24
  have modEq : s%24=b%24 := by dsimp only [s];omega
  have room : 8+bonus s ≤ b/24 := by
    by_cases later : 216 ≤ b
    · unfold bonus;split <;> omega
    · dsimp only [s,bonus,highCharge];split <;> omega
  change predicted b 1=9*b-b/24+bonus s at cnt
  have width : b=24*H+K := by
    dsimp only [H,normalHeight,K,seedWidth]
    rw [modEq];omega
  have ht : H=b/24-8-bonus s := by dsimp only [H,normalHeight];omega
  refine ⟨bound.1,bound.2,width,ht,?_,rfl⟩
  dsimp only [H,normalHeight]; omega

end FriedlandRaised

/- Passage from a generic CP rank to the spanning tangent used for gluing.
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

/- Integral rectangular certificates for positive-mass source blocks. -/

namespace FriedlandRaisedDonors

/-- Source (i,c,r), target third dimension C and target budget R. The pure cross
has i=24f+u, C-c=24k+v, with a balanced positive-surplus tiling. -/
abbrev CrossFits (i c r C R : ℕ) : Prop :=
  ∃ f u k v : ℕ, 0<u ∧ u≤f ∧ 0<v ∧ v*(f ⌈/⌉ u)≤k ∧
    i=24*f+u ∧ r=215*f+9*u ∧ C-c=24*k+v ∧ R-r=25*k+v

end FriedlandRaisedDonors

/- Alternating elimination of low-rank row and column constraints. -/

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented FriedlandShiftedSquare
private def atom {I : Type} [DecidableEq I] (i j : I) : ℂ := if j=i then 1 else 0

private theorem pick {I : Type} [Fintype I] [DecidableEq I] (i : I) (f : I→ℂ) :
    ∑ j,atom i j*f j=f i := by simp [atom,ite_mul,Finset.sum_ite_eq']


set_option maxHeartbeats 650000 in
/-- Local rank-one fibres reduce the tensor to Eᵢⱼzᵢⱼ+Dᵢⱼgᵢⱼ=0. Independent
Cauchy tests clear each z column with sufficiently small support and each
g row with sufficiently small support, in any order. -/
theorem switched_span {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (n f k : ℕ) (fb : f≤Fintype.card I) (rowZ rowG : I→Fin n→ℂ)
    (col : J→Fin n→ℂ) (zOff gOff : J→ℂ)
    (kill : ∀ z g : I→J→ℂ,
      (∀ i j, (zOff j+∑ h, col j h*rowZ i h)*z i j+(gOff j+∑ h, col j h*rowG i h)*g i j=0) →
      (∀ (j:J) (S:Finset I), S.card≤Fintype.card I-f → (∀ i, i∉S → z i j=0) → ∀ i, z i j=0) →
      (∀ (i:I) (S:Finset J), S.card≤k → (∀ j, j∉S → g i j=0) → ∀ j, g i j=0) →
      (∀ i j, z i j=0) ∧ (∀ i j, g i j=0)) :
    Aug (n+2) (Fintype.card I) (Fintype.card J) 0 0 (Fintype.card J+k) ((n+1)*Fintype.card I-f) := by
  classical
  let b:=Fintype.card I
  let c:=Fintype.card J
  let A := Fin 2 ⊕ Fin n
  let V := J ⊕ Fin k
  let W := (I×Fin n) ⊕ Fin (b-f)
  let node (j : ℕ) : ℂ := (j:ℂ)+1
  let pole (j : ℕ) : ℂ := -((j:ℂ)+1)
  have nodes {m : ℕ} : Function.Injective (fun j : Fin m=>node j.val) := by
    intro i j eq;apply Fin.ext;dsimp only [node] at eq;exact_mod_cast add_right_cancel eq
  have poles {m : ℕ} : Function.Injective (fun j : Fin m=>pole j.val) := by
    intro i j eq;apply Fin.ext;dsimp only [pole] at eq;exact_mod_cast add_right_cancel (neg_inj.mp eq)
  have apart (i j : ℕ) : node i≠pole j := by
    intro eq
    dsimp only [node,pole] at eq
    have z : (i:ℂ)+j+2=0 := by linear_combination eq
    exact (show i+j+2≠0 by omega) (by exact_mod_cast z)
  let ix : I ≃ Fin b := Fintype.equivFin I
  let jx : J ≃ Fin c := Fintype.equivFin J
  let s (j : J) := node (jx j).val
  have si : Function.Injective s := nodes.comp jx.injective
  have ri : Function.Injective (fun i : I => node (ix i).val) := nodes.comp ix.injective
  let bx : V→A→ℂ := fun v a => v.elim (fun j => a.elim ![zOff j,gOff j] (col j))
    (fun _ => a.elim ![0,1] (fun _=>0))
  let bz : V→J→ℂ := fun v => v.elim atom (fun h j=>(pole h.val-s j)⁻¹)
  let cx : W→A→ℂ := fun w a => w.elim (fun q => a.elim ![-rowZ q.1 q.2,-rowG q.1 q.2] (atom q.2))
    (fun _ => a.elim ![1,0] (fun _=>0))
  let cy : W→I→ℂ := fun w => w.elim (fun q=>atom q.1) (fun l i=>(pole l.val-node (ix i).val)⁻¹)
  have detects (H : A→I→J→ℂ)
      (left : ∀ t i,(∑ a,∑ j,bx t a*bz t j*H a i j)=0)
      (right : ∀ t j,(∑ a,∑ i,cx t a*cy t i*H a i j)=0) : H=0 := by
    let z (i : I) (j : J) := H (.inl 0) i j
    let g (i : I) (j : J) := H (.inl 1) i j
    have linear (i : I) (h : Fin n) (j : J) : H (.inr h) i j=rowZ i h*z i j+rowG i h*g i j := by
      have eq := right (.inl (i,h)) j
      simp only [cx,cy,Sum.elim_inl,mul_assoc,←Finset.mul_sum,pick] at eq
      dsimp only [A] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simp [pick] at eq
      dsimp only [z,g]
      linear_combination eq
    have plane (i : I) (j : J) : (zOff j+∑ h, col j h*rowZ i h)*z i j+(gOff j+∑ h, col j h*rowG i h)*g i j=0 := by
      have eq := left (.inl j) i
      simp only [bx,bz,Sum.elim_inl,mul_assoc,←Finset.mul_sum,pick] at eq
      dsimp only [A] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simp at eq
      dsimp only [z,g]
      simp_rw [linear i _ j] at eq
      dsimp only [z,g] at eq
      simp only [mul_add,Finset.sum_add_distrib,add_mul,Finset.sum_mul,mul_assoc] at eq ⊢
      linear_combination eq
    have rows (l : Fin (b-f)) (j : J) : (∑ i,z i j/(pole l.val-node (ix i).val))=0 := by
      have eq := right (.inr l) j
      dsimp only [A,cx,cy,Sum.elim_inr] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simpa [z,div_eq_mul_inv,mul_comm] using eq
    have cols (h : Fin k) (i : I) : (∑ j,g i j/(pole h.val-s j))=0 := by
      have eq := left (.inr h) i
      dsimp only [A,bx,bz,Sum.elim_inr] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simpa [g,div_eq_mul_inv,mul_comm] using eq
    have clearZ (j : J) (S : Finset I) (bound : S.card≤Fintype.card I-f)
        (away : ∀ i, i∉S → z i j=0) : ∀ i, z i j=0 := by
      have vanish := FriedlandCyclicSquare.supported_cauchy S (fun l : Fin (b-f) => pole l.val)
        (fun i : I => node (ix i).val) poles ri (fun i l => apart (ix i).val l.val)
        (by simpa only [Fintype.card_fin] using bound) (fun i => z i j) away (fun l => rows l j)
      exact fun i => congrFun vanish i
    have clearG (i : I) (S : Finset J) (bound : S.card≤k)
        (away : ∀ j, j∉S → g i j=0) : ∀ j, g i j=0 := by
      have vanish := FriedlandCyclicSquare.supported_cauchy S (fun l : Fin k => pole l.val) s
        poles si (fun j l => apart (jx j).val l.val)
        (by simpa only [Fintype.card_fin] using bound) (g i) away (fun l => cols l i)
      exact fun j => congrFun vanish j
    obtain ⟨goneZ,goneG⟩ := kill z g plane clearZ clearG
    funext a i j
    cases a with
    | inl v => fin_cases v
               · exact goneZ i j
               · exact goneG i j
    | inr v => simpa only [goneZ i j,goneG i j,mul_zero,zero_add,Pi.zero_apply] using linear i v j
  have out := relabel bx bz cx cy detects
  have count : b*n+(b-f)=(n+1)*b-f := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n b];omega
  change Fintype.card I*n+(b-f)=(n+1)*b-f at count
  simpa only [A,V,W,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_comm 2 n,count] using out

end FriedlandRaisedDonors

/- Positive-surplus perfect squares at fixed first dimension. -/

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented

private abbrev Cell (l f : ℕ) := (Fin l × Fin f) ⊕ (Fin (f+1) ⊕ Fin f)

private def ordinary {l f : ℕ} (g : Fin l) : Fin f ↪ Cell l f :=
  ⟨fun j => .inl (g,j),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩
private def single {l f : ℕ} : Fin (f+1) ↪ Cell l f :=
  ⟨fun i => .inr (.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
private def bulk {l f : ℕ} : Fin f ↪ Cell l f :=
  ⟨fun i => .inr (.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩

@[simp] private theorem ordinary_apply {l f : ℕ} (g : Fin l) (j : Fin f) :
    ordinary g j = (Sum.inl (g,j) : Cell l f) := rfl
@[simp] private theorem single_apply {l f : ℕ} (i : Fin (f+1)) :
    single i = (Sum.inr (.inl i) : Cell l f) := rfl
@[simp] private theorem bulk_apply {l f : ℕ} (i : Fin f) :
    bulk i = (Sum.inr (.inr i) : Cell l f) := rfl

private def groupSet {l f : ℕ} (g : Fin l) : Finset (Cell l f) := Finset.univ.map (ordinary g)
private def others {l f : ℕ} (i : Fin (f+1)) : Finset (Cell l f) := (Finset.univ.erase i).map single
private def bulkSet (l f : ℕ) : Finset (Cell l f) := Finset.univ.map bulk

private def groupId {l f : ℕ} : Cell l f → ℂ
  | .inl (i,_) => (i.val:ℂ)+1
  | .inr _ => 0
private def spec {l f : ℕ} : Cell l f → ℂ
  | .inl _ => 0
  | .inr _ => 1
private def headFlag {l f : ℕ} : Cell l f → ℂ
  | .inr (.inl _) => 1
  | _ => 0
private def tailFlag {l f : ℕ} : Cell l f → ℂ
  | .inr (.inr _) => 1
  | _ => 0
private def ix {l f : ℕ} : Cell l f → ℂ
  | .inr (.inl i) => (i.val:ℂ)
  | _ => 0

private def rowZ {l f : ℕ} (i : Cell l f) : Fin 8 → ℂ :=
  ![0,-spec i,tailFlag i,ix i,-headFlag i,0,0,0]
private def rowG {l f : ℕ} (i : Cell l f) : Fin 8 → ℂ :=
  ![groupId i,spec i,0,0,0,0,0,0]
private def col {l f : ℕ} (j : Cell l f) : Fin 8 → ℂ :=
  ![1,spec j,tailFlag j,headFlag j,ix j,0,0,0]

/-- A square of any side (l+2)f+1 attains the perfect pure budget at
saving f. The f+1 distinguished and f repeated vertices in its special
block reverse the order in which the two scalar coordinates are eliminated. -/
theorem positive_square (l f : ℕ) :
    let K:=(l+2)*f+1
    Aug 10 K K 0 0 (K+f) (9*K-f) := by
  intro K
  classical
  have size : Fintype.card (Cell l f)=K := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [K];ring
  have fits : f≤Fintype.card (Cell l f) := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega
  have countGroup (o : Fin l) : (groupSet (f:=f) o).card=f := by simp [groupSet]
  have countOther (i : Fin (f+1)) : (others (l:=l) i).card=f := by simp [others]
  have countBulk : (bulkSet l f).card=f := by simp [bulkSet]
  have pos (o : Fin l) : (o.val:ℂ)+1≠0 := by exact_mod_cast (show o.val+1≠0 by omega)
  have kill (z g : Cell l f→Cell l f→ℂ)
      (plane : ∀ i j, (1+∑ h, col j h*rowZ i h)*z i j+(-groupId j+∑ h, col j h*rowG i h)*g i j=0)
      (clearZ : ∀ (j : Cell l f) (S : Finset (Cell l f)), S.card≤Fintype.card (Cell l f)-f →
          (∀ i,i∉S → z i j=0) → ∀ i,z i j=0)
      (clearG : ∀ (i : Cell l f) (S : Finset (Cell l f)), S.card≤f →
          (∀ j,j∉S → g i j=0) → ∀ j,g i j=0) :
      (∀ i j,z i j=0) ∧ (∀ i j,g i j=0) := by
    have rule (i j : Cell l f) :
        (1-spec i*spec j+tailFlag i*tailFlag j+ix i*headFlag j-headFlag i*ix j)*z i j+
        (groupId i-groupId j+spec i*spec j)*g i j=0 := by
      have v:=plane i j
      simp [col,rowZ,rowG,Fin.sum_univ_succ] at v
      linear_combination v
    have ordinaryZ (o : Fin l) (t : Fin f) (i : Cell l f) : z i (.inl (o,t))=0 := by
      apply clearZ (.inl (o,t)) (groupSet o)ᶜ (by rw [Finset.card_compl,countGroup]) _ i
      intro v h
      have inside : v∈groupSet o := by simpa only [Finset.mem_compl,not_not] using h
      obtain ⟨q,_,rfl⟩:=Finset.mem_map.mp inside
      simpa [spec,groupId,headFlag,tailFlag,ix] using rule (.inl (o,q)) (.inl (o,t))
    have specialOrdinary (i : Fin (f+1) ⊕ Fin f) (o : Fin l) (t : Fin f) : g (.inr i) (.inl (o,t))=0 := by
      have v:=rule (.inr i) (.inl (o,t))
      rw [ordinaryZ] at v
      simp only [groupId,spec,mul_zero,add_zero,zero_sub,zero_add] at v
      exact (mul_eq_zero.mp v).resolve_left (neg_ne_zero.mpr (pos o))
    have singleG (i : Fin (f+1)) (j : Cell l f) : g (.inr (.inl i)) j=0 := by
      apply clearG (.inr (.inl i)) (others i) (countOther i).le _ j
      intro u outside
      rcases u with ⟨o,t⟩| (u|u)
      · exact specialOrdinary (.inl i) o t
      · have same : u=i := by
          by_contra diff
          exact outside (Finset.mem_map.mpr ⟨u,by simp [diff],rfl⟩)
        subst u
        simpa [groupId,spec,headFlag,tailFlag,ix] using rule (.inr (.inl i)) (.inr (.inl i))
      · simpa [groupId,spec,headFlag,tailFlag,ix] using rule (.inr (.inl i)) (.inr (.inr u))
    have bulkG (i : Fin f) (j : Cell l f) : g (.inr (.inr i)) j=0 := by
      apply clearG (.inr (.inr i)) (bulkSet l f) countBulk.le _ j
      intro u outside
      rcases u with ⟨o,t⟩| (u|u)
      · exact specialOrdinary (.inr i) o t
      · simpa [groupId,spec,headFlag,tailFlag,ix] using rule (.inr (.inr i)) (.inr (.inl u))
      · exact False.elim (outside (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩))
    have allZ (i j : Cell l f) : z i j=0 := by
      rcases j with ⟨o,t⟩| (j|j)
      · exact ordinaryZ o t i
      · apply clearZ (.inr (.inl j)) (others j)ᶜ (by rw [Finset.card_compl,countOther]) _ i
        intro a outside
        have inside : a∈others j := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,mem,rfl⟩:=Finset.mem_map.mp inside
        have diff : u≠j := (Finset.mem_erase.mp mem).1
        have nz : (u.val:ℂ)-(j.val:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (fun eq=>diff (Fin.ext eq) : u.val≠j.val))
        have eq:=rule (.inr (.inl u)) (.inr (.inl j))
        rw [singleG] at eq
        simp only [groupId,spec,headFlag,tailFlag,ix,mul_one,mul_zero,one_mul,sub_self,zero_add,add_zero] at eq
        exact (mul_eq_zero.mp eq).resolve_left nz
      · apply clearZ (.inr (.inr j)) (bulkSet l f)ᶜ (by rw [Finset.card_compl,countBulk]) _ i
        intro a outside
        have inside : a∈bulkSet l f := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp inside
        have eq:=rule (.inr (.inr u)) (.inr (.inr j))
        rw [bulkG] at eq
        simpa [groupId,spec,headFlag,tailFlag,ix] using eq
    refine ⟨allZ,?_⟩
    rintro (⟨o,t⟩|(i|i)) j
    · apply clearG (.inl (o,t)) (groupSet o) (countGroup o).le _ j
      intro u outside
      rcases u with ⟨p,x⟩ | u
      · have diff : o≠p := by
          intro eq;subst p;exact outside (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩)
        have eq:=rule (.inl (o,t)) (.inl (p,x));rw [allZ] at eq
        have nz : (o.val:ℂ)+1-((p.val:ℂ)+1)≠0 := sub_ne_zero.mpr (by
          intro h; exact diff (Fin.ext (by exact_mod_cast add_right_cancel h)))
        simp only [groupId,spec,mul_zero,add_zero,zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left nz
      · have eq:=rule (.inl (o,t)) (.inr u);rw [allZ] at eq
        simp only [groupId,spec,mul_zero,zero_mul,sub_zero,add_zero,zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left (pos o)
    · exact singleG i j
    · exact bulkG i j
  have w:=switched_span 8 f f fits rowZ rowG col (fun _=>1) (fun j=>-groupId j) kill
  rwa [size] at w

end FriedlandRaisedDonors

/- Matched positive rectangular surpluses support arbitrary positive-mass donor blocks. -/

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

/-- One surplus coordinate on each side, at any saving f and at least f
extra middle fibres. Only the square needs the switched elimination law. -/
theorem unit_cross (f k : ℕ) (fit : f≤k) :
    Aug 10 (24*f+1) (24*k+1) 0 0 (25*k+1) (215*f+9) := by
  have sq:=positive_square 22 f
  change Aug 10 (24*f+1) (24*f+1) 0 0 (24*f+1+f) (9*(24*f+1)-f) at sq
  rw [show 9*(24*f+1)-f=215*f+9 by omega] at sq
  have tile : Aug 10 (24*f+1) 24 0 0 25 (215*f+9) := by
    have basic:=FriedlandCyclicRectangle.rectangle 8 (24*f+1) 24 f 1
      (by omega) (by decide) (by omega) (by omega)
    change Aug 10 (24*f+1) 24 0 0 25 (9*(24*f+1)-f) at basic
    rwa [show 9*(24*f+1)-f=215*f+9 by omega] at basic
  have res:=repeat_third (L:=215*f+9) (r₀:=0) (m:=0) sq tile (k-f) (by simp)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.zero_add,
    show 24*f+1+(k-f)*24=24*k+1 by omega,
    show 24*f+1+f+(k-f)*25=25*k+1 by omega] using res

private theorem third_strips (f v k : ℕ) (pos : 0<v) (room : v*f≤k) :
    Aug 10 (24*f+1) (24*k+v) 0 0 (25*k+v) (215*f+9) := by
  induction v generalizing k with
  | zero => omega
  | succ v ih =>
    by_cases none : v=0
    · subst v;simp only [Nat.zero_add,Nat.one_mul] at room ⊢;exact unit_cross f k room
    rw [Nat.succ_mul] at room
    have prev:=ih (k-f) (by omega) (by omega)
    have tile:=unit_cross f f le_rfl
    have both:=split_third (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
      (β₁:=25*(k-f)+v) (β₂:=25*f+1) (γ:=215*f+9)
      (by simpa only [Nat.add_zero] using prev) (by simpa only [Nat.add_zero] using tile)
    simpa only [Nat.add_zero,
      show 24*(k-f)+v+(24*f+1)=24*k+(v+1) by omega,
      show 25*(k-f)+v+(25*f+1)=25*k+(v+1) by omega] using both

private theorem middle_strips (u f F k v : ℕ) (positive : 0<v) (saving : f≤u*F) (room : v*F≤k) :
    Aug 10 (24*f+u) (24*k+v) 0 0 (25*k+v) (215*f+9*u) := by
  induction u generalizing f with
  | zero =>
    simp only [Nat.zero_mul,Nat.le_zero] at saving;subst f
    simpa only [Nat.mul_zero,Nat.zero_add] using empty_middle 10 (24*k+v) 0 0 (25*k+v) 0
  | succ u ih =>
    let h:=min f F
    have hf : h≤f := Nat.min_le_left _ _
    have hF : h≤F := Nat.min_le_right _ _
    have rest : f-h≤u*F := by
      rw [Nat.succ_mul] at saving
      by_cases small : f≤F
      · rw [show h=f from Nat.min_eq_left small];omega
      · rw [show h=F from Nat.min_eq_right (by omega)];omega
    have old:=ih (f-h) rest
    have one:=third_strips h v k positive ((Nat.mul_le_mul_left v hF).trans room)
    have both:=split_second (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (β:=25*k+v)
      (γ₁:=215*(f-h)+9*u) (γ₂:=215*h+9)
      (by simpa only [Nat.add_zero] using old) (by simpa only [Nat.add_zero] using one)
    simpa only [Nat.zero_add,Nat.add_zero,
      show 24*(f-h)+u+(24*h+1)=24*f+(u+1) by omega,
      show 215*(f-h)+9*u+(215*h+9)=215*f+9*(u+1) by omega] using both

/-- Partition the saving as evenly as possible over the u surplus rows. -/
theorem positive_cross (f u k v : ℕ) (up : 0<u) (vp : 0<v) (capacity : v*(f ⌈/⌉ u)≤k) :
    Aug 10 (24*f+u) (24*k+v) 0 0 (25*k+v) (215*f+9*u) :=
  middle_strips u f (f ⌈/⌉ u) k v vp ((ceilDiv_le_iff_le_mul up).mp le_rfl) capacity

theorem cross_of_fits {i c r C R : ℕ} (fit : CrossFits i c r C R) :
    Aug 10 i (C-c) 0 0 (R-r) r := by
  obtain ⟨f,u,k,v,up,_,vp,space,side,points,depth,money⟩:=fit
  rw [depth,money,side,points]
  exact positive_cross f u k v up vp space

end FriedlandRaisedDonors

/- Gluing arbitrary positive-surplus sources at the full raised dimension. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted)
open private FriedlandMultiway.extend from FriedlandMultiway

private theorem stack {C R : ℕ} (parts : List ℕ) (r : ℕ→ℕ)
    (paid : (parts.map r).sum ≤ R) (each : ∀ i∈parts, Aug 10 i C (r i) 0 (R-r i) 0) :
    Aug 10 parts.sum C (parts.map r).sum 0 (R-(parts.map r).sum) 0 := by
  induction parts with
  | nil => simpa only [List.map_nil,List.sum_nil,Nat.sub_zero] using empty_middle 10 C 0 0 R 0
  | cons i rest ih =>
    simp only [List.map_cons,List.sum_cons] at paid ⊢
    have head:=each i (by simp)
    have tail:=ih (by omega) (fun j member=>each j (List.mem_cons_of_mem _ member))
    let spare:=R-(r i+(rest.map r).sum)
    have headSlots : spare+(rest.map r).sum=R-r i := by dsimp only [spare];omega
    have tailSlots : spare+r i=R-(rest.map r).sum := by dsimp only [spare];omega
    rw [←headSlots] at head
    rw [←tailSlots] at tail
    exact split_second (r₁:=r i) (r₂:=(rest.map r).sum) (α₁:=0) (α₂:=0) (β:=spare) (γ₁:=0) (γ₂:=0) head tail

/-- For a target of any third dimension, possibly overlapping heterogeneous
source third dimensions are extended before joining their middle coordinates.
The source point counts sum to exactly the target count. -/
theorem list_span (parts : List ℕ) (c r : ℕ→ℕ) (C R : ℕ) (marks : (parts.map r).sum=R)
    (each : ∀ i∈parts, c i ≤ C ∧ Aug 10 i (c i) (r i) 0 0 0 ∧ CrossFits i (c i) (r i) C R) :
    Aug 10 parts.sum C R 0 0 0 := by
  have combined := stack parts r marks.le (by
    intro i member
    obtain ⟨within,start,fit⟩:=each i member
    exact FriedlandMultiway.extend within start (cross_of_fits fit))
  simpa only [marks,Nat.sub_self] using combined

/-- An explicit list of sharp sources on the completed two-fifths line
certifies the predicted rank one third coordinate above it. -/
theorem rank_from_list (b : ℕ) (parts : List ℕ) (critical : 195 ≤ b)
    (width : parts.sum=b) (marks : (parts.map price).sum=predicted b 1)
    (each : ∀ i∈parts, 193 ≤ i ∧ CrossFits i (third i) (price i) (third b+1) (predicted b 1)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  have witness:=list_span parts third price (third b+1) (predicted b 1) marks (by
    intro i member
    obtain ⟨old,fit⟩:=each i member
    have inside := List.le_sum_of_mem member
    rw [width] at inside
    have tangent:=FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic (FriedlandCompleteLine.critical i old)
    exact ⟨by unfold third;omega,zero_iff_spans.mpr tangent,fit⟩)
  rw [width] at witness
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by unfold third;omega) rfl (zero_iff_spans.mp witness)

/-- The two-anchor specialization of list gluing. -/
theorem rank_from_pair (b i j : ℕ) (critical : 195 ≤ b) (leftCritical : 193 ≤ i) (rightCritical : 193 ≤ j)
    (width : i+j=b) (marks : price i+price j=predicted b 1)
    (left : CrossFits i (third i) (price i) (third b+1) (predicted b 1))
    (right : CrossFits j (third j) (price j) (third b+1) (predicted b 1)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  apply rank_from_list b [i,j] critical (by simpa using width) (by simpa using marks)
  intro a member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact ⟨leftCritical,left⟩
  · exact ⟨rightCritical,right⟩

end FriedlandRaisedDonors

/- A cone of sharp propagation by compatible zero-mass donors. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open private FriedlandPeriod120.middle from FriedlandTwoFifthsPropagation
open private FriedlandMultiway.extend FriedlandMultiway.save_one_many FriedlandMultiway.stack from FriedlandMultiway
open private FriedlandMultiway.menu from FriedlandMultiwayCofinite

private theorem expand_third_fibres {a b c β γ Γ : ℕ} (under : γ≤Γ)
    (old : Aug a b c 0 0 β γ) : Aug a b c 0 0 β Γ := by
  have empty := empty_middle a c 0 0 β (Γ-γ)
  have pair := split_second (b₁:=b) (b₂:=0) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
    (β:=β) (γ₁:=γ) (γ₂:=Γ-γ) (by simpa only [Nat.add_zero] using old)
    (by simpa only [Nat.add_zero] using empty)
  simpa only [Nat.add_zero,Nat.add_sub_of_le under] using pair

private theorem advance {b c r k : ℕ} (ds : List ℕ) (size : ds.sum=5*k)
    (forward : 68≤c) (mass : FriedlandPeriod120.charge b≤r) (credit : 25*c≤24*r+1720)
    (start : Aug 10 b c r 0 0 0)
    (ready : ∀ d∈ds, FriedlandMultiway.Donor d ∧ d%5=3) :
    Aug 10 (b+120*k) (c+1032*k) (r+1075*k) 0 0 0 := by
  let C:=c+1032*k
  let R:=r+1075*k
  have tile:=expand_third_fibres mass (FriedlandPeriod120.middle b)
  have empty:=swap_last_two (empty_middle 10 b 0 0 (r-0) 0)
  have copies:=repeat_third (L:=r) (r₀:=0) (m:=0) empty tile k (by simp)
  have side : Aug 10 b (C-c) 0 0 (R-r) r := by
    simpa only [C,R,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.sub_zero,Nat.mul_comm k 1032,Nat.mul_comm k 1075] using copies
  have moved := FriedlandMultiway.extend (by dsimp only [C];omega : c≤C) start side
  have width : 24*ds.sum=120*k := by rw [size];ring
  have points : 215*ds.sum=1075*k := by rw [size];ring
  have donors : Aug 10 (24*ds.sum) C (215*ds.sum) 0 (R-215*ds.sum) 0 := by
    apply FriedlandMultiway.stack ds (by dsimp only [R];omega)
    intro d member
    obtain ⟨complete,optimal⟩:=ready d member
    have fits:=List.le_sum_of_mem member
    have target : third (24*d)≤C := by dsimp only [C,third];omega
    have good : 25*third (24*d)=24*(215*d)+1720 := by unfold third;omega
    have cash : 25*(C-third (24*d))≤24*(R-215*d) := by dsimp only [C,R] at *;omega
    exact FriedlandMultiway.extend target complete (FriedlandMultiway.save_one_many d _ _ cash)
  have front : R-r=215*ds.sum := by dsimp only [R];omega
  have rear : R-215*ds.sum=r := by dsimp only [R];omega
  rw [front] at moved;rw [rear] at donors
  have both:=split_second (r₁:=r) (r₂:=215*ds.sum) (α₁:=0) (α₂:=0) (β:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using moved) (by simpa only [Nat.zero_add] using donors)
  simpa only [C,R,width,points,Nat.zero_add] using both

private theorem eight_steps {b c r : ℕ} (forward : 68≤c)
    (mass : FriedlandPeriod120.charge b≤r) (credit : 25*c≤24*r+1720)
    (start : Aug 10 b c r 0 0 0) (j : ℕ) (small : j<8) :
    Aug 10 (b+120*(8+j)) (c+1032*(8+j)) (r+1075*(8+j)) 0 0 0 := by
  have tested : ∀ i : Fin 8, (FriedlandMultiway.menu i.val).sum=5*(8+i.val) ∧
      (FriedlandMultiway.menu i.val).all (fun d=>decide (d=8 ∨ d=13 ∨ d=18))=true := by decide
  obtain ⟨size,list⟩:=tested ⟨j,small⟩
  apply advance (FriedlandMultiway.menu j) size forward mass credit start
  intro d member
  have safe:=of_decide_eq_true ((List.all_eq_true.mp list) d member)
  exact ⟨FriedlandMultiway.perfect_donors d safe,by rcases safe with rfl|rfl|rfl <;> decide⟩

/-- Full-sharp propagation of an arbitrary third coordinate and point count
in the two scalar half-spaces. The propagator covers every period shift k≥8. -/
theorem donor_cone {b c r : ℕ} (width : 68≤c) (mass : FriedlandPeriod120.charge b≤r)
    (potential : 25*c≤24*r+1720) (start : Aug 10 b c r 0 0 0) (k : ℕ) (large : 8≤k) :
    Aug 10 (b+120*k) (c+1032*k) (r+1075*k) 0 0 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases short : k<16
    · have run:=eight_steps width mass potential start (k-8) (by omega)
      rwa [show 8+(k-8)=k by omega] at run
    · have previous:=ih (k-8) (by omega) (by omega)
      have price : FriedlandPeriod120.charge (b+120*(k-8))≤r+1075*(k-8) := by
        unfold FriedlandPeriod120.charge at mass ⊢;omega
      have run:=eight_steps (by omega : 68≤c+1032*(k-8)) price (by omega) previous 0 (by decide)
      simpa only [show b+120*(k-8)+120*(8+0)=b+120*k by omega,
        show c+1032*(k-8)+1032*(8+0)=c+1032*k by omega,
        show r+1075*(k-8)+1075*(8+0)=r+1075*k by omega] using run

/-- Favorable phase for donors on the previously proved line. -/
abbrev Good (b : ℕ) := 25*(third b+1)≤24*predicted b 1+1720

private abbrev Seed (b : ℕ) :=
  let c:=third b+1
  let r:=predicted b 1
  let H:=9*(b-1)+1-r
  11≤b ∧ b≤c ∧ c≤r ∧ r+H=9*(b-1)+1 ∧
    (H=0 ∨ H=1 ∨ H=2 ∨ (3≤H ∧
      ((10+2*H≤b+1 ∧ (r-c)*((b+8)%H-7)≤r*(10+b+c-2)-10*b*c) ∨
        ∃ d : Fin 5, CriticalRationalPackets.Fits H b 10 c r ((b+8)%H) d.val (d.val*((b+8)%H)/H))))

private theorem build_seed {b : ℕ} (cell : Seed b) :
    Aug 10 b (third b+1) (predicted b 1) 0 0 0 := by
  let c:=third b+1
  let r:=predicted b 1
  let H:=9*(b-1)+1-r
  obtain ⟨ordered,bc,cr,level,low|one|two|⟨height,⟨wide,slack⟩|⟨d,fit⟩⟩⟩:=cell
  · exact FriedlandLowMidpoint.height_zero _ _ _ _ cr (by omega)
  · exact FriedlandIntegralGroups.one_count _ _ _ _ (by decide) ordered (by omega) rfl
  · exact FriedlandLowMidpoint.height_two _ _ _ _ (by decide) (by omega) (by omega) rfl
  · apply zero_iff_spans.mpr
    have packet := (FriedlandNeighborPackets.packet_iff (a:=10) (b:=b) (c:=c) (r:=r) (H:=H)
      (by decide) (by omega) height wide level rfl).mpr
      (by simpa only [show 10+b-2=b+8 by omega] using slack)
    obtain ⟨t,d,e,hit⟩:=packet
    exact CriticalRationalPackets.spans_of_fit height cr level hit
  · have swapped : r+H=(b-1)*(10-1)+1 := by rw [Nat.mul_comm (b-1)];exact level
    have witness:=CriticalRationalPackets.spans_of_fit height cr swapped fit
    exact zero_iff_spans.mpr (CriticalRationalPackets.transpose_spans witness)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem start_table : ∀ s : Fin 120, Seed (240+s.val) := by
  unfold Seed CriticalRationalPackets.Fits;decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem prefix_table : ∀ s : Fin 1005, Good (195+s.val) → Seed (195+s.val) := by
  unfold Good Seed CriticalRationalPackets.Fits;decide

/-- The 56 favorable phase classes work at every critical middle width. -/
theorem favorable (b : ℕ) (critical : 195≤b) (good : Good b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  have span : Aug 10 b (third b+1) (predicted b 1) 0 0 0 := by
    by_cases early : b<1200
    · have record:=prefix_table ⟨b-195,by omega⟩
      rw [show 195+(b-195)=b by omega] at record
      exact build_seed (record good)
    · let m:=b/120-2
      let s:=b%120
      let b₀:=240+s
      have split : b=b₀+120*m := by dsimp only [s,m,b₀];omega
      have sm : s<120 := Nat.mod_lt _ (by decide)
      have hit:=build_seed (start_table ⟨s,sm⟩)
      have bc : 195≤b₀ := by dsimp only [b₀];omega
      have costs : predicted b 1=predicted b₀ 1+1075*m := by
        rw [FriedlandRaised.critical_count b critical,FriedlandRaised.critical_count b₀ bc]
        unfold FriedlandRaised.affine
        rw [show b₀%120=b%120 by dsimp only [b₀,s];omega]
        unfold FriedlandRaised.baseline;omega
      have sides : third b+1=third b₀+1+1032*m := by unfold third;omega
      have paid : FriedlandPeriod120.charge b₀≤predicted b₀ 1 := by
        rw [FriedlandRaised.critical_count b₀ bc]
        unfold FriedlandRaised.affine FriedlandRaised.baseline FriedlandPeriod120.charge;omega
      have enough : 25*(third b₀+1)≤24*predicted b₀ 1+1720 := by
        change 25*(third b+1)≤24*predicted b 1+1720 at good
        omega
      have next:=donor_cone (by unfold third;omega : 68≤third b₀+1) paid enough hit m (by dsimp only [m];omega)
      rw [←split,←sides,←costs] at next
      exact next
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by unfold third;omega) rfl (zero_iff_spans.mp span)

theorem good_count : ((List.range 120).filter (fun s=>decide (Good (240+s)))).length=56 := by decide

end FriedlandRaisedDonors

/- A sharp obstruction to every proper pure additive split in the low-mass
negative-potential sector of the first raised ray. -/

namespace FriedlandRaisedDonors

open FriedlandSharpGluing FriedlandTwoFifths FriedlandRaised

private theorem child_positive {i n r b C R : ℕ} (nonempty : 0 < i) (width : i < b)
    (side : n≤C) (paid : r≤R) (input : Feasible i n r)
    (cost : CrossVolume i n r C R) (mass : -215≤blockMu b R) (poor : blockPhi C R<0) :
    0 < blockMu i r := by
  by_contra! ng
  by_cases neg : blockMu i r<0
  · have price := feasible_minimum i n r input neg
    have shrink := off_ray_descent width side neg mass cost
    omega
  have zero : blockMu i r=0 := by omega
  have vol := volume_identity i n r
  have allows : (10:ℤ)*i*n≤(r:ℤ)*(i+n+8) := by exact_mod_cast input
  rw [zero,mul_zero,add_zero] at vol
  have floor : 0≤(i:ℤ)*blockPhi n r := by nlinarith only [vol,allows]
  have ip : 0<(i:ℤ) := by exact_mod_cast nonempty
  have childPhi : 0≤blockPhi n r := nonneg_of_mul_nonneg_right floor ip
  have up := cross_identity i n r C R
  change 24*((i:ℤ)*((R:ℤ)-r)+(r:ℤ)*((C:ℤ)-n)-10*(i:ℤ)*((C:ℤ)-n)) =
    (i:ℤ)*(blockPhi C R-blockPhi n r)+blockMu i r*((C:ℤ)-n) at up
  rw [zero,zero_mul,add_zero] at up
  unfold CrossVolume at cost
  zify [side,paid] at cost
  have need : 0≤(i:ℤ)*(blockPhi C R-blockPhi n r) := by linarith only [up,cost]
  have := nonneg_of_mul_nonneg_right need ip
  omega

/-- In negative potential, every nonempty component of an admissible proper
split must have positive mass. A target with unit mass can never be so split,
including with off-line children and a strict inequality in the mark budget. -/
theorem no_unit_split {I : Type*} [Fintype I] {b C R : ℕ} (bp : 0<b)
    (mass : blockMu b R=1) (negative : blockPhi C R<0)
    (w c r : I→ℕ) (proper : ∀ i,w i < b) (slices : ∀ i,c i≤C)
    (feasible : ∀ i,Feasible (w i) (c i) (r i))
    (sizes : (∑ i,w i)=b) (budget : (∑ i,r i)≤R) :
    ¬∀ i,CrossVolume (w i) (c i) (r i) C R := by
  classical
  intro fits
  have bound (i:I) : r i≤R := (Finset.single_le_sum (f:=r) (fun j _=>Nat.zero_le (r j)) (Finset.mem_univ i)).trans budget
  have positive (i:I) (yes : 0<w i) : 0<blockMu (w i) (r i) :=
    child_positive yes (proper i) (slices i) (bound i) (feasible i) (fits i) (by omega) negative
  have nonnegative (i:I) : 0≤blockMu (w i) (r i) := by
    by_cases yes : 0<w i
    · exact (positive i yes).le
    · rw [show w i=0 by omega];simp only [blockMu,Nat.cast_zero,mul_zero,sub_zero]
      exact mul_nonneg (by decide) (Int.natCast_nonneg _)
  have some : ∃ i,0<w i := by
    by_contra! all
    have none : (∑ i,w i)=0 := Finset.sum_eq_zero (fun i _=>by have := all i;omega)
    omega
  obtain ⟨i,pi⟩:=some
  have different : ∃ j,j≠i ∧ 0<w j := by
    by_contra! only
    have unique : (∑ k,w k)=w i := Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun a _ ne=>by have := only a ne;omega)
    have := proper i
    omega
  obtain ⟨j,distinct,pj⟩:=different
  have two := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j}:Finset I))
    (f:=fun z => blockMu (w z) (r z)) (fun k _ _=>nonnegative k)
  rw [Finset.sum_insert (by simp [distinct.symm]),Finset.sum_singleton] at two
  have points : (∑ i,(r i:ℤ))≤(R:ℤ) := by exact_mod_cast budget
  have widths : (∑ i,(w i:ℤ))=(b:ℤ) := by exact_mod_cast sizes
  have sum : (∑ i,blockMu (w i) (r i))=24*(∑ i,(r i:ℤ))-215*(b:ℤ) := by
    simp only [blockMu,Finset.sum_sub_distrib,←Finset.mul_sum,widths]
  have hi:=positive i pi
  have hj:=positive j pj
  unfold blockMu at mass
  omega

/-- At residue 25 the first raised ray has unit mass and potential minus four. -/
theorem residue25_no_pure_split {I : Type*} [Fintype I] (b : ℕ)
    (critical : 195 ≤ b) (phase : b%120=25)
    (w c r : I→ℕ) (proper : ∀ i,w i < b) (slices : ∀ i,c i≤third b+1)
    (feasible : ∀ i,Feasible (w i) (c i) (r i))
    (sizes : (∑ i,w i)=b) (budget : (∑ i,r i)≤predicted b 1) :
    ¬∀ i,CrossVolume (w i) (c i) (r i) (third b+1) (predicted b 1) := by
  let m:=b/120
  have back:=Nat.div_add_mod b 120
  have eq : 120*m+25=b := by dsimp only [m];omega
  have sh:=FriedlandRaised.price_in_periods m 25 (by dsimp only [m];omega) (by decide)
  change predicted (120*m+25) 1=1075*m+224 at sh
  rw [eq] at sh
  have side : third b+1=1032*m+284 := by rw [←eq];unfold third;omega
  have e : (120:ℤ)*m+25=(b:ℤ) := by exact_mod_cast eq
  have mass : blockMu b (predicted b 1)=1 := by unfold blockMu;rw [sh];push_cast;omega
  have potential : blockPhi (third b+1) (predicted b 1)= -4 := by
    unfold blockPhi;rw [sh,side];push_cast;ring
  exact no_unit_split (by omega) mass (by omega) w c r proper slices feasible sizes budget

end FriedlandRaisedDonors

/- Swapping the two large axes does not rescue a translated pure donor anchor. -/

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented FriedlandTwoFifths FriedlandRaised

/-- After swapping the large axes, the source of width c needs to reach 120k new
third coordinates with 1075k middle fibres. Its volume already forces 25c≤24r. -/
theorem transposed_period_cost (c r k : ℕ) (positive : 0<k)
    (geometry : Aug 10 c (120*k) 0 0 (1075*k) r) : 25*c ≤ 24*r := by
  have cap:=FriedlandSharpGluing.pure_volume geometry
  have scaled : (1200*c)*k≤(1075*c+120*r)*k := by
    simp only [Nat.zero_mul,Nat.zero_add] at cap
    nlinarith only [cap]
  have base:=Nat.le_of_mul_le_mul_right scaled positive
  omega

/-- Every first-raised critical width fails this necessary condition. This
excludes a transposed pure extension from its previous same-phase anchor at
any positive period shift, independently of the other blocks being added. -/
theorem transposed_no_period (b k : ℕ) (critical : 195 ≤ b) (positive : 0<k) :
    ¬Aug 10 (third b+1) (120*k) 0 0 (1075*k) (predicted b 1) := by
  intro w
  have failed:=transposed_period_cost _ _ _ positive w
  rw [critical_count b critical] at failed
  unfold affine baseline bonus third at failed
  split_ifs at failed <;> omega

end FriedlandRaisedDonors

/- Infinitely many explicit critical tensor widths at every positive distance
above the two-fifths line. The top and six preceding third dimensions share a rank. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third price)
open private FriedlandMultiway.extend from FriedlandMultiway

private theorem repeated {i n r C : ℕ} (t : ℕ) (within : n ≤ C)
    (rank : IsGenericRank [10,i,n] r) (fit : CrossFits i n r C (t*r)) :
    Aug 10 (t*i) C (t*r) 0 0 0 := by
  have source := zero_iff_spans.mpr (FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic rank)
  have whole := FriedlandMultiway.extend within source (cross_of_fits fit)
  have empty := empty_middle 10 C 0 0 (t*r-0) 0
  have done := repeat_middle (L:=t*r) (r₀:=0) (m:=r) empty whole t (by simp)
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.sub_self] using done

private theorem count_from_slack {v D r loss : ℕ} (dp : 0 < D)
    (balance : 24*v+loss=24*(r*D)) (small : loss < 24*D) : v ⌈/⌉ D=r := by
  have upper : v ⌈/⌉ D ≤ r := (ceilDiv_le_iff_le_mul dp).mpr (by rw [Nat.mul_comm];omega)
  by_contra! bad
  have fall : v ⌈/⌉ D ≤ r-1 := by omega
  have old:=(ceilDiv_le_iff_le_mul dp).mp fall
  have back:=congrArg (D*·) (Nat.sub_add_cancel (by omega : 1 ≤ r))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm D r] at back
  omega

private theorem band_margin {q i A d j b C n : ℕ} (qp : 0 < q) (ip : 0 < i)
    (ab : A ≤ 47) (large : 76+d ≤ i) (smallJ : j ≤ 6)
    (width : b=5*(q*i)) (top : C=43*(q*i)+68+d) (back : n+j=C) :
    5*q*(i*(A+20)+76+d+(25*i-1)*j) < 24*(b+n+8) := by
  have left : i*(A+20) ≤ 67*i := by
    rw [Nat.mul_comm 67 i]
    exact Nat.mul_le_mul_left i (by omega)
  have tail : (25*i-1)*j ≤ 150*i := calc
    _ ≤ (25*i)*6 := Nat.mul_le_mul (Nat.sub_le (25*i) 1) smallJ
    _ = 150*i := by ring
  have bound : i*(A+20)+76+d+(25*i-1)*j ≤ 218*i := by omega
  have coverage : 48*(q*i) ≤ b+n+8 := by omega
  calc
    _ ≤ (5*q)*(218*i) := Nat.mul_le_mul_left _ bound
    _ = 1090*(q*i) := by ring
    _ < 1152*(q*i) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos qp ip)
    _ = 24*(48*(q*i)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 24 coverage

private theorem order_in_band {q i b C d n j : ℕ} (width : b=5*(q*i))
    (top : C=43*(q*i)+68+d) (smallJ : j ≤ 6) (back : n+j=C) : b ≤ n := by omega

set_option maxHeartbeats 2200000 in
/-- For every offset d≥1 and every m≥d, let q=ceil(25d/48), i=120m+97, b=5qi.
At every one of the seven third dimensions from T(b)+d−6 through T(b)+d
the count is attained at exactly 5q times the known rank of the i-format. -/
theorem arbitrary_raised_band (d m : ℕ) (positive : 1 ≤ d) (wide : d ≤ m) :
    let q:=25*d ⌈/⌉ 48
    let i:=120*m+97
    let b:=5*q*i
    let C:=third b+d
    let R:=5*q*(1075*m+869)
    ∀ n : ℕ, C-6 ≤ n → n ≤ C →
      10*b*n ⌈/⌉ (10+b+n-2)=R ∧ IsGenericRank [10,b,n] R := by
  intro q i b C R
  let r:=1075*m+869
  let c:=1032*m+903
  let f:=5*m+4
  have qi : 25*d ≤ 48*q := (ceilDiv_le_iff_le_mul (by decide : 0 < (48:ℕ))).mp (le_refl q)
  have qd : q ≤ d := (ceilDiv_le_iff_le_mul (by decide : 0 < (48:ℕ))).mpr (by omega)
  have qp : 0 < q := by omega
  have excess : 48*q < 25*d+48 := by
    by_contra! notSmall
    have less := (ceilDiv_le_iff_le_mul (by decide : 0 < (48:ℕ))).mpr (show 25*d ≤ 48*(q-1) by omega)
    change q ≤ q-1 at less
    omega
  let A:=48*q-25*d
  have aa : A+25*d=48*q := Nat.sub_add_cancel qi
  have ab : A ≤ 47 := by omega
  have start : 193 ≤ i := by dsimp only [i];omega
  have enoughI : 76+d ≤ i := by dsimp only [i];omega
  have ti : third i=c := by dsimp only [third,i,c];omega
  have ri : price i=r := by
    rw [FriedlandCompleteLine.count_eq _ start]
    unfold FriedlandCompleteLine.closedRank
    rw [show i%120=97 by dsimp only [i];omega,if_neg (by decide)]
    dsimp only [i,r];omega
  have bshape : b=5*(q*i) := by dsimp only [b];ring
  have massI : 2 ≤ q*i := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul (show 1 ≤ q by omega) (show 2 ≤ i by omega)
  have ten : 10 ≤ b := by rw [bshape];omega
  have top : C=43*(q*i)+68+d := by
    have numer : 43*(b+8)=5*(43*(q*i)+68)+4 := by rw [bshape];ring
    dsimp only [C,third]
    rw [numer,Nat.mul_add_div (by decide : 0 < (5:ℕ)),show 4/5=0 by decide,Nat.add_zero]
  have phase : r=215*f+9 := by dsimp only [r,f];ring
  have side : i=24*f+1 := by dsimp only [i,f];ring
  let k₀:=215*q-43
  let k₁:=174*q-34-d
  let k:=k₀*m+k₁
  let v:=25*d-5*q-19
  have kEq : k₀+43=215*q := by dsimp only [k₀];omega
  have kOne : k₁+34+d=174*q := by dsimp only [k₁];omega
  have vEq : v+5*q+19=25*d := by dsimp only [v];omega
  have vp : 0 < v := by omega
  have cap : v*f ≤ k := by
    have lead := Nat.mul_le_mul_right m (show 5*v ≤ k₀ by omega)
    have tail : 4*v ≤ k₁ := by omega
    dsimp only [f,k];nlinarith only [lead,tail]
  have times := congrArg (·*m) kEq
  have cplus : c+(24*k+v)=C := by
    rw [top];dsimp only [c,k,i];nlinarith only [times,kOne,vEq]
  have rplus : r+(25*k+v)=R := by
    dsimp only [k,r,R]
    nlinarith only [times,kOne,vEq]
  have ready : CrossFits i c r C R :=
    ⟨f,1,k,v,by decide,by dsimp only [f];omega,vp,by simpa using cap,side,phase,
     by rw [←cplus,Nat.add_sub_cancel_left],by rw [←rplus,Nat.add_sub_cancel_left]⟩
  have old := FriedlandCompleteLine.critical i start
  rw [ti,ri] at old
  have whole : Aug 10 b C R 0 0 0 := repeated (5*q) (by omega) old ready
  have marg : 24*(10*b*C)+5*q*(i*(A+20)+76+d)=24*(R*(b+C+8)) := by
    have scaled := congrArg ((5*q*i)*·) aa
    rw [top,bshape];dsimp only [R,r,i] at scaled ⊢
    nlinarith only [scaled]
  have numerator : 5*q*(25*i-1)+24*R=24*(10*b) := by
    have cut : 25*i-1+1=25*i := Nat.sub_add_cancel (by dsimp only [i];omega)
    have timesQ:=congrArg ((5*q)*·) cut
    dsimp only [i,R,r,b] at timesQ ⊢
    nlinarith only [timesQ]
  intro n lo hi
  let j:=C-n
  have back : n+j=C := by dsimp only [j];omega
  have smallJ : j ≤ 6 := by dsimp only [j];omega
  let E:=i*(A+20)+76+d+(25*i-1)*j
  have balance : 24*(10*b*n)+5*q*E=24*(R*(b+n+8)) := by
    have a1:=congrArg ((10*b)*·) back
    have a2:=congrArg (R*·) back
    have a3:=congrArg (·*j) numerator
    dsimp only [E];nlinarith only [marg,a1,a2,a3]
  have small : 5*q*E < 24*(b+n+8) :=
    band_margin qp (show 0 < i by omega) ab enoughI smallJ bshape top back
  have tally : 10*b*n ⌈/⌉ (10+b+n-2)=R := by
    rw [show 10+b+n-2=b+n+8 by omega];exact count_from_slack (by omega) balance small
  have restricted:=FriedlandLowMidpoint.project hi whole
  exact ⟨tally,CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide)
    ten (order_in_band bshape top smallJ back) tally.symm (zero_iff_spans.mp restricted)⟩

end FriedlandRaisedDonors

/- Exact period arithmetic for finite lists of positive-mass source anchors. -/

namespace FriedlandAnchorTable

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted affine)
open FriedlandCompleteLine (closedRank)
open FriedlandRaisedDonors (CrossFits rank_from_list)

abbrev Seed := ℕ × ℕ

/-- A source width at one phase and its speed in 120-periods. Capacity is
checked at this phase and at the level of the two linear slopes. -/
abbrev Usable (B P : ℕ) (x : Seed) : Prop :=
  let i:=x.1
  let d:=x.2
  let c:=third i
  let r:=closedRank i
  let C:=third B+1
  let R:=affine B
  let f:=9*i-r
  let u:=i-24*f
  let k:=(R-r)-(C-c)
  let v:=(C-c)-24*k
  193 ≤ i ∧ d ≤ P ∧ c ≤ C ∧ r ≤ R ∧ 0<u ∧ u ≤ f ∧ 0<v ∧
    i=24*f+u ∧ r=215*f+9*u ∧ C-c=24*k+v ∧ R-r=25*k+v ∧
    v*(f+u-1) ≤ u*k ∧ 5*d*v ≤ 43*(P-d)*u

abbrev SeedOK (B P : ℕ) (xs : List Seed) : Prop :=
  195 ≤ B ∧ (xs.map Prod.fst).sum=B ∧ (xs.map Prod.snd).sum=P ∧
    (xs.map (fun x=>closedRank x.1)).sum=affine B ∧
    xs.all (fun x=>decide (Usable B P x))=true

private theorem third_adv (b t : ℕ) : third (b+120*t)=third b+1032*t := by
  unfold third
  rw [show 43*(b+120*t+8)=5*(1032*t)+43*(b+8) by ring,Nat.mul_add_div (by decide : 0<5)]
  omega

private theorem price_adv (b : ℕ) (hb : 193 ≤ b) (t : ℕ) :
    price (b+120*t)=closedRank b+1075*t := by
  induction t with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using FriedlandCompleteLine.count_eq b hb
  | succ t ih =>
    rw [show b+120*(t+1)=(b+120*t)+120 by ring,FriedlandCompleteLine.count_period _ (by omega),ih]
    ring

private theorem raised_adv (b : ℕ) (hb : 195 ≤ b) (t : ℕ) :
    predicted (b+120*t) 1=affine b+1075*t := by
  induction t with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using FriedlandRaised.critical_count b hb
  | succ t ih =>
    rw [show b+120*(t+1)=(b+120*t)+120 by ring,FriedlandRaised.period _ (by omega),ih]
    ring

private theorem cross_advance {i c r C R P d f u k v : ℕ} (dp : d ≤ P)
    (cC : c ≤ C) (rR : r ≤ R) (up : 0<u) (uf : u ≤ f) (vp : 0<v)
    (width : i=24*f+u) (count : r=215*f+9*u) (opw : C-c=24*k+v) (opcount : R-r=25*k+v)
    (seed : v*(f+u-1) ≤ u*k) (slope : 5*d*v ≤ 43*(P-d)*u) (q : ℕ) :
    CrossFits (i+120*d*q) (c+1032*d*q) (r+1075*d*q) (C+1032*P*q) (R+1075*P*q) := by
  have split := Nat.sub_add_cancel dp
  have grow (j : ℕ) : j*P*q=j*(P-d)*q+j*d*q := by
    calc j*P*q = j*((P-d)+d)*q := by rw [split]
         _ = _ := by ring
  have hC : (C+1032*P*q)-(c+1032*d*q)=(C-c)+1032*(P-d)*q := by rw [grow 1032];omega
  have hR : (R+1075*P*q)-(r+1075*d*q)=(R-r)+1075*(P-d)*q := by rw [grow 1075];omega
  let F:=f+5*d*q
  let K:=k+43*(P-d)*q
  have credit : v*(F+u-1) ≤ u*K := calc
    v*(F+u-1) = v*((f+u-1)+5*d*q) := by dsimp only [F];congr 1;omega
    _ = v*(f+u-1)+(5*d*v)*q := by ring
    _ ≤ u*k+(43*(P-d)*u)*q := Nat.add_le_add seed (Nat.mul_le_mul_right q slope)
    _ = u*K := by dsimp only [K];ring
  have roof : u*(F ⌈/⌉ u) ≤ F+u-1 := (Nat.mul_comm u _).trans_le (Nat.div_mul_le_self _ _)
  have budget : v*(F ⌈/⌉ u) ≤ K := by
    apply Nat.le_of_mul_le_mul_left (c:=u) _ up
    calc u*(v*(F ⌈/⌉ u)) = v*(u*(F ⌈/⌉ u)) := by ring
         _ ≤ _ := (Nat.mul_le_mul_left v roof).trans credit
  refine ⟨F,u,K,v,up,(uf.trans (Nat.le_add_right _ _)),vp,budget,?_,?_,?_,?_⟩
  · dsimp only [F];rw [width];ring
  · dsimp only [F];rw [count];ring
  · dsimp only [K];rw [hC,opw];ring
  · dsimp only [K];rw [hR,opcount];ring

private def advance (t : ℕ) (x : Seed) := x.1+120*x.2*t

private theorem local_cross (B P t : ℕ) (critical : 195 ≤ B) (x : Seed) (data : Usable B P x) :
    193 ≤ advance t x ∧ CrossFits (advance t x) (third (advance t x)) (price (advance t x))
      (third (B+120*P*t)+1) (predicted (B+120*P*t) 1) := by
  obtain ⟨initial,dp,cC,rR,up,uf,vp,width,count,opw,opcount,credit,slope⟩ := data
  have geometry:=cross_advance dp cC rR up uf vp width count opw opcount credit slope t
  unfold advance
  refine ⟨initial.trans (Nat.le_add_right _ _),?_⟩
  rw [show x.1+120*x.2*t=x.1+120*(x.2*t) by ring,
    show B+120*P*t=B+120*(P*t) by ring,
    third_adv,price_adv _ initial,third_adv,raised_adv _ critical]
  simpa only [Nat.mul_assoc, Nat.add_right_comm (third B),Nat.add_assoc] using geometry

private theorem sum_adv (xs : List Seed) (t : ℕ) :
    (xs.map (advance t)).sum=(xs.map Prod.fst).sum+120*(xs.map Prod.snd).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,advance]
    ring

private theorem price_sum (xs : List Seed) (t : ℕ) (crit : ∀ x∈xs, 193 ≤ x.1) :
    ((xs.map (advance t)).map price).sum=
      (xs.map (fun x=>closedRank x.1)).sum+1075*(xs.map Prod.snd).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have initial:=crit x (by simp)
    have rest:=ih (fun y hy=>crit y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,rest,advance]
    rw [show x.1+120*x.2*t=x.1+120*(x.2*t) by ring,price_adv _ initial]
    ring

/-- A checked finite list gives an infinite progression of actual generic ranks. -/
theorem of_seed (B P t : ℕ) (xs : List Seed) (good : SeedOK B P xs) :
    IsGenericRank [10,B+120*P*t,third (B+120*P*t)+1] (predicted (B+120*P*t) 1) := by
  obtain ⟨bc,width,speed,priceSum,ok⟩ := good
  have each (x : Seed) (mem : x∈xs) : Usable B P x := of_decide_eq_true ((List.all_eq_true.mp ok) x mem)
  apply rank_from_list _ (xs.map (advance t)) (by omega)
  · rw [sum_adv,width,speed]
  · rw [price_sum _ _ (fun x hx=>(each x hx).1),priceSum,speed]
    rw [show B+120*P*t=B+120*(P*t) by ring,raised_adv _ bc]
    ring
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact local_cross B P t bc x (each x hx)

end FriedlandAnchorTable

/- An explicit finite selector for positive-mass source anchors on the
first raised two-fifths ray. Each tested phase propagates by exact period
arithmetic. The six exceptions refer to this positive T-anchor construction. -/

namespace FriedlandAnchorTable

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted affine)
open FriedlandCompleteLine (closedRank)

abbrev Negative (s : ℕ) : Prop :=
  24*affine s+1720 < 25*(third s+1)

abbrev Hard (s : ℕ) : Prop :=
  s=25 ∨ s=26 ∨ s=27 ∨ s=50 ∨ s=98 ∨ s=99

abbrev Active (s : ℕ) : Prop := Negative s ∧ ¬Hard s

private structure Plan where
  threshold : ℕ
  period : ℕ
  sources : List Seed

private def plan : ℕ → Plan
  | 3 => ⟨8, 3, [(49,1), (97,1), (97,1)]⟩
  | 4 => ⟨12, 11, [(73,2), (97,3), (97,3), (97,3)]⟩
  | 6 => ⟨4, 3, [(27,2), (99,1)]⟩
  | 7 => ⟨6, 11, [(2,5), (98,2), (27,4)]⟩
  | 8 => ⟨4, 3, [(27,2), (101,1)]⟩
  | 9 => ⟨4, 3, [(52,2), (77,1)]⟩
  | 11 => ⟨4, 2, [(77,1), (54,1)]⟩
  | 12 => ⟨5, 3, [(77,2), (55,1)]⟩
  | 14 => ⟨4, 2, [(7,1), (7,1)]⟩
  | 17 => ⟨4, 2, [(102,1), (35,1)]⟩
  | 19 => ⟨5, 2, [(57,1), (82,1)]⟩
  | 22 => ⟨5, 5, [(102,2), (40,3)]⟩
  | 28 => ⟨5, 3, [(2,2), (26,1)]⟩
  | 29 => ⟨8, 2, [(2,1), (27,1)]⟩
  | 31 => ⟨4, 2, [(27,1), (4,1)]⟩
  | 32 => ⟨6, 3, [(2,1), (3,1), (27,1)]⟩
  | 33 => ⟨4, 2, [(2,1), (31,1)]⟩
  | 34 => ⟨3, 2, [(77,1), (77,1)]⟩
  | 36 => ⟨3, 2, [(77,1), (79,1)]⟩
  | 37 => ⟨4, 3, [(77,2), (80,1)]⟩
  | 39 => ⟨4, 2, [(7,1), (32,1)]⟩
  | 42 => ⟨4, 3, [(7,2), (35,1)]⟩
  | 47 => ⟨5, 5, [(102,2), (65,3)]⟩
  | 51 => ⟨10, 3, [(97,1), (97,1), (97,1)]⟩
  | 52 => ⟨53, 15, [(97,4), (97,4), (97,4), (1,3)]⟩
  | 53 => ⟨4, 3, [(2,2), (51,1)]⟩
  | 54 => ⟨6, 2, [(27,1), (27,1)]⟩
  | 56 => ⟨4, 2, [(4,1), (52,1)]⟩
  | 57 => ⟨6, 3, [(3,1), (27,1), (27,1)]⟩
  | 59 => ⟨3, 2, [(77,1), (102,1)]⟩
  | 61 => ⟨3, 2, [(77,1), (104,1)]⟩
  | 62 => ⟨3, 3, [(102,2), (80,1)]⟩
  | 64 => ⟨4, 2, [(32,1), (32,1)]⟩
  | 67 => ⟨4, 3, [(7,2), (60,1)]⟩
  | 72 => ⟨6, 2, [(77,1), (115,1)]⟩
  | 75 => ⟨5, 3, [(97,1), (97,1), (1,1)]⟩
  | 76 => ⟨5, 4, [(97,1), (97,1), (2,2)]⟩
  | 77 => ⟨10, 16, [(97,4), (97,3), (1,3), (2,6)]⟩
  | 78 => ⟨3, 3, [(2,2), (76,1)]⟩
  | 79 => ⟨4, 2, [(27,1), (52,1)]⟩
  | 81 => ⟨4, 2, [(52,1), (29,1)]⟩
  | 82 => ⟨5, 5, [(52,3), (30,2)]⟩
  | 84 => ⟨3, 2, [(102,1), (102,1)]⟩
  | 86 => ⟨4, 2, [(52,1), (34,1)]⟩
  | 87 => ⟨3, 3, [(102,2), (105,1)]⟩
  | 89 => ⟨4, 2, [(32,1), (57,1)]⟩
  | 92 => ⟨4, 3, [(7,2), (85,1)]⟩
  | 100 => ⟨3, 2, [(97,1), (3,1)]⟩
  | 101 => ⟨5, 3, [(97,1), (2,1), (2,1)]⟩
  | 102 => ⟨9, 7, [(2,3), (2,3), (98,1)]⟩
  | 103 => ⟨3, 3, [(27,2), (76,1)]⟩
  | 104 => ⟨4, 2, [(52,1), (52,1)]⟩
  | 106 => ⟨4, 2, [(52,1), (54,1)]⟩
  | 107 => ⟨4, 5, [(77,3), (30,2)]⟩
  | 109 => ⟨3, 2, [(102,1), (7,1)]⟩
  | 112 => ⟨3, 2, [(102,1), (10,1)]⟩
  | 114 => ⟨4, 2, [(57,1), (57,1)]⟩
  | 117 => ⟨4, 2, [(7,1), (110,1)]⟩
  | _ => ⟨0,1,[]⟩

private def distribute (P pool offset : ℕ) : List Seed → List Seed
  | [] => []
  | (s,d)::xs =>
    let part := pool*(offset+d)/P-pool*offset/P
    (120*part+s,d)::distribute P pool (offset+d) xs

private def phase (s e : ℕ) : List Seed :=
  let p := plan s
  let carry := ((p.sources.map Prod.fst).sum-s)/120
  distribute p.period (p.threshold+e-carry) 0 p.sources

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16000 in
private theorem bounds : ∀ s : Fin 120, Active s.val →
    0 < (plan s.val).period ∧ (plan s.val).period ≤ 16 ∧ (plan s.val).threshold ≤ 53 ∧
    (120*((plan s.val).threshold-1)+s.val ≤ 6292) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
private theorem all_phases : ∀ s : Fin 120, ∀ e : Fin 16, Active s.val → e.val < (plan s.val).period →
    SeedOK (120*((plan s.val).threshold+e.val)+s.val) (plan s.val).period (phase s.val e.val) := by
  decide +kernel

/-- All 58 selected residues have a uniform, explicit cofinite start. -/
theorem cofinite (b : ℕ) (high : 6293 ≤ b) (active : Active (b%120)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  let s := b%120
  let M := b/120
  let p := plan s
  have rem : s<120 := Nat.mod_lt _ (by decide)
  have base : 120*M+s=b := Nat.div_add_mod b 120
  obtain ⟨positive,per,_,prev⟩:=bounds ⟨s,rem⟩ active
  change 0<p.period at positive
  change p.period ≤ 16 at per
  change 120*(p.threshold-1)+s ≤ 6292 at prev
  have start : p.threshold ≤ M := by omega
  let e := (M-p.threshold)%p.period
  let t := (M-p.threshold)/p.period
  have es : e<p.period := Nat.mod_lt _ positive
  have reserve : p.period*t+e=M-p.threshold := Nat.div_add_mod (M-p.threshold) p.period
  have checked := all_phases ⟨s,rem⟩ ⟨e,lt_of_lt_of_le es per⟩ active es
  have result := of_seed (120*(p.threshold+e)+s) p.period t _ checked
  have eq : (120*(p.threshold+e)+s)+120*p.period*t=b := by rw [Nat.mul_assoc];omega
  rwa [eq] at result

/-- Number of negative-potential residues, selected residues, and explicit exceptions. -/
theorem census :
    ((List.range 120).filter (fun s=>decide (Negative s))).length=64 ∧
    ((List.range 120).filter (fun s=>decide (Active s))).length=58 ∧
    (List.range 120).filter (fun s=>decide (Negative s ∧ Hard s))=[25,26,27,50,98,99] := by
  decide +kernel

end FriedlandAnchorTable

/- The individual start of each certified residue plan. -/

namespace FriedlandAnchorTable
open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)

def ready (b : ℕ) : Prop := Plan.threshold (plan (b%120)) ≤ b/120

instance (b : ℕ) : Decidable (ready b) := inferInstanceAs (Decidable (Plan.threshold (plan (b%120)) ≤ b/120))

theorem rank_of_ready (b : ℕ) (_critical : 195 ≤ b) (active : Active (b%120)) (isReady : ready b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  let s := b%120
  let M := b/120
  let p := plan s
  have rem : s<120 := Nat.mod_lt _ (by decide)
  have base : 120*M+s=b := Nat.div_add_mod b 120
  obtain ⟨positive,per,_,prev⟩:=bounds ⟨s,rem⟩ active
  change 0<(Plan.period p) at positive
  change (Plan.period p) ≤ 16 at per
  change 120*((Plan.threshold p)-1)+s ≤ 6292 at prev
  have start : (Plan.threshold p) ≤ M := isReady
  let e := (M-(Plan.threshold p))%(Plan.period p)
  let t := (M-(Plan.threshold p))/(Plan.period p)
  have es : e<(Plan.period p) := Nat.mod_lt _ positive
  have reserve : (Plan.period p)*t+e=M-(Plan.threshold p) := Nat.div_add_mod (M-(Plan.threshold p)) (Plan.period p)
  have checked := all_phases ⟨s,rem⟩ ⟨e,lt_of_lt_of_le es per⟩ active es
  have result := of_seed (120*((Plan.threshold p)+e)+s) (Plan.period p) t _ checked
  have eq : (120*((Plan.threshold p)+e)+s)+120*(Plan.period p)*t=b := by rw [Nat.mul_assoc];omega
  rwa [eq] at result

end FriedlandAnchorTable

/- Arithmetic obstruction for positive source widths to split a hard raised endpoint. -/

namespace FriedlandAnchorTable

open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted affine)
open FriedlandCompleteLine (closedRank)
open FriedlandRaisedDonors (CrossFits)

private theorem source_phase (i : ℕ) (large : 193 ≤ i) :
    price i=1075*(i/120)+closedRank (i%120) := by
  rw [FriedlandCompleteLine.count_eq i large]
  unfold closedRank
  have size := Nat.mod_lt i (by decide : 0 < 120)
  have div := Nat.div_add_mod i 120
  rw [Nat.mod_eq_of_lt size]
  by_cases low : FriedlandPeriod120.lowCharge (i%120)
  · have pos : 0 < i%120 := by unfold FriedlandPeriod120.lowCharge at low;omega
    simp only [if_pos low];omega
  · simp only [if_neg low];omega

private theorem target_phase (b : ℕ) (large : 195 ≤ b) :
    predicted b 1=1075*(b/120)+affine (b%120) := by
  rw [FriedlandRaised.critical_count b large]
  unfold affine FriedlandRaised.baseline
  have size := Nat.mod_lt b (by decide : 0 < 120)
  have div := Nat.div_add_mod b 120
  simp only [FriedlandRaised.bonus,Nat.mod_eq_of_lt size]
  omega

private theorem third_phase (b : ℕ) : third b = 1032*(b/120)+third (b%120) := by
  have qr:=Nat.div_add_mod b 120
  have split : 43*(b+8)=5*(1032*(b/120))+43*(b%120+8) := by omega
  unfold third
  rw [split,Nat.mul_add_div (by decide : 0 < 5)]

private theorem source_mass : ∀ j : Fin 120, 215*j.val < 24*closedRank j.val →
    24*closedRank j.val=215*j.val+j.val%24 := by decide +kernel

private theorem hard_mass : ∀ s : Fin 120, Hard s.val →
    24*affine s.val=215*s.val+s.val%24 ∧ s.val%24 ≤ 3 := by decide +kernel

private abbrev vcode (s j : ℕ) := 25*(third s+1)+24*closedRank j-(25*third j+24*affine s)
private abbrev weight (s j : ℕ) := (215000*(j%24)) ⌈/⌉ (215*(j%24)+25*vcode s j)

private theorem quota {R r f u k v : ℕ} (up : 0 < u) (rr : r=215*f+9*u)
    (total : R=r+25*k+v) (cap : v*(f ⌈/⌉ u) ≤ k) :
    1000*r ≤ ((215000*u) ⌈/⌉ (215*u+25*v))*R+400*u := by
  let den:=215*u+25*v
  have dp : 0 < den := by dsimp [den];omega
  have lower : f ≤ u*(f ⌈/⌉ u) := (ceilDiv_le_iff_le_mul up).mp le_rfl
  have pay : v*f ≤ u*k := calc
    _ ≤ v*(u*(f ⌈/⌉ u)) := Nat.mul_le_mul_left v lower
    _ = u*(v*(f ⌈/⌉ u)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left u cap
  have weighted : den*r ≤ 215*u*R+10*u*v := by
    dsimp only [den]
    rw [total,rr];nlinarith only [pay]
  let w:=(215000*u) ⌈/⌉ den
  have envelope : 215000*u ≤ den*w := (ceilDiv_le_iff_le_mul dp).mp le_rfl
  have leftover : 1000*(10*u*v) ≤ den*(400*u) := by
    dsimp only [den];nlinarith only [Nat.zero_le (u*u)]
  apply Nat.le_of_mul_le_mul_left (c:=den) _ dp
  calc den*(1000*r) = 1000*(den*r) := by ring
       _ ≤ 1000*(215*u*R+10*u*v) := Nat.mul_le_mul_left _ weighted
       _ = (215000*u)*R+1000*(10*u*v) := by ring
       _ ≤ (den*w)*R+den*(400*u) := Nat.add_le_add (Nat.mul_le_mul_right R envelope) leftover
       _ = den*(w*R+400*u) := by ring

private theorem atom (b i : ℕ) (bc : 195 ≤ b) (ic : 193 ≤ i)
    (fit : CrossFits i (third i) (price i) (third b+1) (predicted b 1)) :
    0 < i%24 ∧ 24*(price i)=215*i+i%24 ∧
      1000*(price i) ≤ weight (b%120) (i%120)*(predicted b 1)+400*(i%24) := by
  obtain ⟨f,u,k,v,up,_,vp,cap,wi,ri,cross,rc⟩ := fit
  have count : 24*price i=215*i+u := by rw [ri,wi];ring
  have div := Nat.div_add_mod i 120
  have sv := source_phase i ic
  have bval := target_phase b bc
  have cval := third_phase b
  have ci := third_phase i
  have jval : 24*closedRank (i%120)=215*(i%120)+u := by omega
  have jm := source_mass ⟨i%120,Nat.mod_lt _ (by decide)⟩ (by change 215*(i%120) < 24*closedRank (i%120);omega)
  change 24*closedRank (i%120)=215*(i%120)+(i%120)%24 at jm
  have mu : u=i%24 := by omega
  have ueq : (i%120)%24=u := by omega
  have vsmall : v=vcode (b%120) (i%120) := by
    dsimp only [vcode];omega
  have total : predicted b 1=price i+25*k+v := by omega
  refine ⟨by omega,by omega,?_⟩
  dsimp only [weight]
  rw [ueq,←vsmall,←mu]
  exact quota up ri total cap

private def tiny (j : Fin 10) : ℕ := 24*(j.val/2)+(j.val%2)+1

private theorem pick_tiny {i : ℕ} (positive : 0 < i%24) (small : i%24 ≤ 2) :
    ∃ t : Fin 10, tiny t=i%120 := by
  let k:=2*((i%120)/24)+(i%24)-1
  have qr := Nat.div_add_mod (i%120) 24
  have lim := Nat.mod_lt i (by decide : 0 < 120)
  refine ⟨⟨k,by dsimp only [k];omega⟩,?_⟩
  dsimp only [tiny,k];omega

set_option maxHeartbeats 2000000 in
private theorem two_table : ∀ s : Fin 120, Hard s.val → ∀ j k : Fin 10,
    (tiny j+tiny k)%120=s.val → (tiny j)%24+(tiny k)%24=s.val%24 →
    weight s.val (tiny j)+weight s.val (tiny k) ≤ 999 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem three_table : ∀ s : Fin 120, Hard s.val → ∀ j k l : Fin 10,
    (tiny j+tiny k+tiny l)%120=s.val → (tiny j)%24+(tiny k)%24+(tiny l)%24=s.val%24 →
    weight s.val (tiny j)+weight s.val (tiny k)+weight s.val (tiny l) ≤ 999 := by decide +kernel

private theorem mass_sum (xs : List ℕ) (good : ∀ i∈xs, 24*price i=215*i+i%24) :
    24*(xs.map price).sum=215*xs.sum+(xs.map (·%24)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first:=good x (by simp)
    have rest:=ih (fun y hy=>good y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,first,rest]
    omega

private theorem nonempty_mass (xs : List ℕ) (good : ∀ i∈xs, 0 < i%24) :
    xs.length ≤ (xs.map (·%24)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first:=good x (by simp)
    have rest:=ih (fun y hy=>good y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem sum_quota (xs : List ℕ) (s R:ℕ)
    (good : ∀ i∈xs, 1000*price i ≤ weight s (i%120)*R+400*(i%24)) :
    1000*(xs.map price).sum ≤ (xs.map (fun i=>weight s (i%120))).sum*R+400*(xs.map (·%24)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first:=good x (by simp)
    have rest:=ih (fun y hy=>good y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
    omega

private theorem residual_budget (xs : List ℕ) (s : Fin 120) (hard : Hard s.val)
    (size : 2 ≤ xs.length) (width : xs.sum%120=s.val) (mass : (xs.map (·%24)).sum=s.val%24)
    (pos : ∀ i∈xs,0 < i%24) :
    (xs.map (fun i=>weight s.val (i%120))).sum ≤ 999 := by
  have maxMass := (hard_mass s hard).2
  have bound := nonempty_mass xs pos
  rcases xs with _ | ⟨i,xs⟩
  · simp at size
  rcases xs with _ | ⟨j,xs⟩
  · simp at size
  rcases xs with _ | ⟨k,tail⟩
  · have pi:=pos i (by simp)
    have pj:=pos j (by simp)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at mass width ⊢
    obtain ⟨a,ha⟩:=pick_tiny pi (by omega)
    obtain ⟨b,hb⟩:=pick_tiny pj (by omega)
    have geom:=(two_table s hard a b) (by rw [ha,hb];omega) (by rw [ha,hb];omega)
    rwa [ha,hb] at geom
  · cases tail with
    | cons t rest =>
      simp only [List.length_cons] at bound
      rw [mass] at bound
      omega
    | nil =>
      have pi:=pos i (by simp)
      have pj:=pos j (by simp)
      have pk:=pos k (by simp)
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at mass width ⊢
      obtain ⟨a,ha⟩:=pick_tiny pi (by omega)
      obtain ⟨b,hb⟩:=pick_tiny pj (by omega)
      obtain ⟨c,hc⟩:=pick_tiny pk (by omega)
      have geom:=(three_table s hard a b c) (by rw [ha,hb,hc];omega) (by rw [ha,hb,hc];omega)
      rw [ha,hb,hc] at geom
      omega

/-- In these six classes no finite list of at least two published-line donors
can meet the positive-mass cross criterion, even with unequal or b-dependent widths. -/
theorem no_positive_split (b : ℕ) (critical : 195 ≤ b) (hard : Hard (b%120)) (xs : List ℕ)
    (many : 2 ≤ xs.length) (width : xs.sum=b) (marks : (xs.map price).sum=predicted b 1)
    (each : ∀ i∈xs, 193 ≤ i ∧ CrossFits i (third i) (price i) (third b+1) (predicted b 1)) :
    False := by
  let s:=b%120
  let R:=predicted b 1
  have atoms (i:ℕ) (mem:i∈xs) := atom b i critical (each i mem).1 (each i mem).2
  have bits:=mass_sum xs (fun i mem=>(atoms i mem).2.1)
  have capSum:=sum_quota xs s R (fun i mem=>(atoms i mem).2.2)
  have h0:=(hard_mass ⟨s,Nat.mod_lt _ (by decide)⟩ hard).1
  change 24*affine s=215*s+s%24 at h0
  have phase:=target_phase b critical
  change R=1075*(b/120)+affine s at phase
  have div:=Nat.div_add_mod b 120
  change 120*(b/120)+s=b at div
  have balance : 24*R=215*b+s%24 := by omega
  rw [marks,width] at bits
  have mu : (xs.map (·%24)).sum=s%24 := by change 24*R=_ at bits;omega
  have mass := (hard_mass ⟨s,Nat.mod_lt _ (by decide)⟩ hard).2
  change s%24 ≤ 3 at mass
  have table_cap:=residual_budget xs ⟨s,Nat.mod_lt _ (by decide)⟩ hard many (by rw [width]) mu
    (fun i mem=>(atoms i mem).1)
  change (xs.map (fun i=>weight s (i%120))).sum ≤ 999 at table_cap
  have scaled:=Nat.mul_le_mul_right R table_cap
  rw [marks,mu] at capSum
  change 1000*R ≤ _ at capSum
  have Rbig : 1200 < R := by
    dsimp only [R]
    rw [FriedlandRaised.critical_count b critical]
    unfold affine FriedlandRaised.baseline
    omega
  omega

end FriedlandAnchorTable

/- The two independently verified donor mechanisms cover 114 raised-ray sectors. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandTwoFifths FriedlandRaised

/-- Potential of the actual target coincides in sign with the reduced residue table. -/
theorem phase {b : ℕ} (critical : 195 ≤ b) :
    Good b ↔ ¬FriedlandAnchorTable.Negative (b%120) := by
  let s:=b%120
  let m:=b/120
  have rep : 120*m+s=b := Nat.div_add_mod b 120
  have small : s<120 := Nat.mod_lt _ (by decide)
  have n : third b=1032*m+third s := by unfold third;omega
  have mass : affine b=1075*m+affine s := by
    unfold affine
    have residue : s%120=b%120 := Nat.mod_eq_of_lt small
    rw [residue];unfold baseline;omega
  change 25*(third b+1)≤24*predicted b 1+1720 ↔ ¬(24*affine s+1720<25*(third s+1))
  rw [critical_count b critical,mass,n];omega

/-- All sufficiently large critical widths except six explicit residues
attain the dimension count one coordinate above the original line. -/
theorem cofinite_114 (b : ℕ) (large : 6293 ≤ b) (other : ¬FriedlandAnchorTable.Hard (b%120)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  by_cases bad : FriedlandAnchorTable.Negative (b%120)
  · exact FriedlandAnchorTable.cofinite b large ⟨bad,other⟩
  · exact favorable b (by omega) ((phase (by omega : 195≤b)).mpr bad)

/-- All smaller third widths with the same parameter count inherit the result. -/
theorem below_114 (b n : ℕ) (large : 6293 ≤ b) (other : ¬FriedlandAnchorTable.Hard (b%120))
    (width : n≤third b+1) (count : 10*b*n ⌈/⌉ (10+b+n-2)=predicted b 1) :
    IsGenericRank [10,b,n] (predicted b 1) :=
  FriedlandPeriodCore.CriticalHigher.generic_rank_project width (by omega) count (cofinite_114 b large other)

theorem total_classes : ((List.range 120).filter (fun s=>decide (¬FriedlandAnchorTable.Hard s))).length=114 := by decide

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.switched_span

#print axioms FriedlandRaisedDonors.positive_square

#print axioms FriedlandRaisedDonors.positive_cross

#print axioms FriedlandRaisedDonors.rank_from_list

#print axioms FriedlandRaisedDonors.donor_cone

#print axioms FriedlandRaisedDonors.favorable

#print axioms FriedlandAnchorTable.cofinite

#print axioms FriedlandAnchorTable.rank_of_ready

#print axioms FriedlandRaisedDonors.cofinite_114

#print axioms FriedlandRaisedDonors.below_114

#print axioms FriedlandRaisedDonors.residue25_no_pure_split

#print axioms FriedlandRaisedDonors.transposed_no_period

#print axioms FriedlandRaisedDonors.arbitrary_raised_band

#print axioms FriedlandAnchorTable.no_positive_split
