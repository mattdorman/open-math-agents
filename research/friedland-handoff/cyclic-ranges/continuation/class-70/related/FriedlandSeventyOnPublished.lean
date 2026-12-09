import FriedlandMultiwayCofinite
import Batteries.Tactic.OpenPrivate

/-! # Residue 70 from two class-71 anchors, reusing the published cyclic and multiway libraries. -/

/- A separated low-rank zero pattern certifies pure rectangular tensors
even when each row has arbitrarily many zero incidences. -/

namespace FriedlandSeventy

open FriedlandPeriodCore.CriticalAugmented FriedlandShiftedSquare

private def atom {I : Type} [DecidableEq I] (i j : I) : ℂ := if j=i then 1 else 0

private theorem pick {I : Type} [Fintype I] [DecidableEq I] (i : I) (f : I→ℂ) :
    ∑ j,atom i j*f j=f i := by simp [atom,ite_mul,Finset.sum_ite_eq']

set_option maxHeartbeats 550000 in
/-- A matrix of affine separation rank at most n+1 supplies all geometric
factors. The number of zeros per row may exceed the first dimension. -/
theorem incidence_span {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (n f k : ℕ) (fb : f≤Fintype.card I) (sets : I→Finset J)
    (colCount : ∀ j, (Finset.univ.filter (fun i=>j∈sets i)).card=f)
    (rowBound : ∀ i, (sets i).card≤k)
    (row : I→Fin n→ℂ) (col : J→Fin n→ℂ) (offset : J→ℂ)
    (roots : ∀ i j, offset j+(∑ h, col j h*row i h)=0 ↔ j∈sets i) :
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
  let bx : V→A→ℂ := fun v a => v.elim (fun j => a.elim ![1,offset j] (col j))
    (fun _ => a.elim ![0,1] (fun _=>0))
  let bz : V→J→ℂ := fun v => v.elim atom (fun h j=>(pole h.val-s j)⁻¹)
  let cx : W→A→ℂ := fun w a => w.elim (fun q => a.elim ![0,-row q.1 q.2] (atom q.2))
    (fun _ => a.elim ![1,0] (fun _=>0))
  let cy : W→I→ℂ := fun w => w.elim (fun q=>atom q.1) (fun l i=>(pole l.val-node (ix i).val)⁻¹)
  have detects (H : A→I→J→ℂ)
      (left : ∀ t i,(∑ a,∑ j,bx t a*bz t j*H a i j)=0)
      (right : ∀ t j,(∑ a,∑ i,cx t a*cy t i*H a i j)=0) : H=0 := by
    let z (i : I) (j : J) := H (.inl 0) i j
    let g (i : I) (j : J) := H (.inl 1) i j
    have linear (i : I) (h : Fin n) (j : J) : H (.inr h) i j=row i h*g i j := by
      have eq := right (.inl (i,h)) j
      simp only [cx,cy,Sum.elim_inl,mul_assoc,←Finset.mul_sum,pick] at eq
      dsimp only [A] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simp [pick] at eq
      dsimp only [g]
      linear_combination eq
    have plane (i : I) (j : J) : z i j+(offset j + ∑ h, col j h*row i h)*g i j=0 := by
      have eq := left (.inl j) i
      simp only [bx,bz,Sum.elim_inl,mul_assoc,←Finset.mul_sum,pick] at eq
      dsimp only [A] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simp at eq
      dsimp only [z,g]
      simp_rw [linear i _ j] at eq
      dsimp only [g] at eq
      rw [add_mul,Finset.sum_mul]
      convert eq using 1
      ring_nf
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
    have clear (j : J) : (fun i=>z i j)=0 := by
      let zeroRows := Finset.univ.filter (fun i=>j ∈ sets i)
      apply FriedlandCyclicSquare.supported_cauchy zeroRowsᶜ (fun l : Fin (b-f)=>pole l.val)
        (fun i : I=>node (ix i).val) poles ri (fun i l=>apart (ix i).val l.val) _ _ _ (fun l=>rows l j)
      · simp only [Finset.card_compl,zeroRows,colCount,Fintype.card_fin,b,le_refl]
      · intro i miss
        have inside : j ∈ sets i := by simpa [zeroRows] using miss
        simpa only [(roots i j).mpr inside,zero_mul,add_zero] using plane i j
    have gone (i : I) : g i=0 := by
      apply FriedlandCyclicSquare.supported_cauchy (sets i) (fun h : Fin k=>pole h.val) s poles si
        (fun j h=>apart (jx j).val h.val) (by simpa only [Fintype.card_fin] using rowBound i) _ _ (fun h=>cols h i)
      intro j miss
      have eq := plane i j
      rw [show z i j=0 from congrFun (clear j) i,zero_add] at eq
      exact (mul_eq_zero.mp eq).resolve_left (fun h=>miss ((roots i j).mp h))
    funext a i j
    have top : g i j=0 := congrFun (gone i) j
    cases a with
    | inl h =>
      fin_cases h
      · exact congrFun (clear j) i
      · exact top
    | inr h => simpa only [top,mul_zero,Pi.zero_apply] using linear i h j
  have out := relabel bx bz cx cy detects
  have count : b*n+(b-f)=(n+1)*b-f := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n b];omega
  change Fintype.card I*n+(b-f)=(n+1)*b-f at count
  simpa only [A,V,W,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_comm 2 n,count] using out

end FriedlandSeventy

/- Perfect pure squares of size (g+2)f−1 with arbitrarily many saved fibres. -/

namespace FriedlandSeventy

open FriedlandPeriodCore.CriticalAugmented

private abbrev Cell (g f : ℕ) := (Fin g × Fin f) ⊕ (Fin f ⊕ Fin (f-1))

private def ordinary {g f : ℕ} (i : Fin g) : Fin f ↪ Cell g f :=
  ⟨fun j => .inl (i,j),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩

private def single {g f : ℕ} : Fin f ↪ Cell g f :=
  ⟨fun i => .inr (.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩

private def bulk {g f : ℕ} : Fin (f-1) ↪ Cell g f :=
  ⟨fun i => .inr (.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩

@[simp] private theorem ordinary_apply {g f : ℕ} (i : Fin g) (j : Fin f) :
    ordinary i j = (Sum.inl (i,j) : Cell g f) := rfl
@[simp] private theorem single_apply {g f : ℕ} (i : Fin f) :
    single i = (Sum.inr (.inl i) : Cell g f) := rfl
@[simp] private theorem bulk_apply {g f : ℕ} (i : Fin (f-1)) :
    bulk i = (Sum.inr (.inr i) : Cell g f) := rfl

private def members {g f : ℕ} : Cell g f → Finset (Cell g f)
  | .inl (i,_) => Finset.univ.map (ordinary i)
  | .inr (.inl i) => insert (single i) (Finset.univ.map bulk)
  | .inr (.inr _) => Finset.univ.map single

private def Adj {g f : ℕ} : Cell g f → Cell g f → Prop
  | .inl (i,_),.inl (j,_) => i=j
  | .inr (.inl i),.inr (.inl j) => i=j
  | .inr (.inl _),.inr (.inr _) => True
  | .inr (.inr _),.inr (.inl _) => True
  | _,_ => False

private lemma member_iff {g f : ℕ} (i j : Cell g f) :
    j∈members i ↔ Adj i j := by
  rcases i with ⟨i,v⟩ | (i|i) <;> rcases j with ⟨j,w⟩ | (j|j) <;>
    simp [members,Adj,Finset.mem_map,eq_comm]

private lemma symmetric {g f : ℕ} (i j : Cell g f) :
    Adj i j ↔ Adj j i := by
  rcases i with ⟨i,v⟩ | (i|i) <;> rcases j with ⟨j,w⟩ | (j|j) <;> simp [Adj,eq_comm]

private lemma degree {g f : ℕ} (pos : 0<f) (i : Cell g f) : (members i).card=f := by
  rcases i with ⟨i,v⟩ | (i|i)
  · simp [members]
  · have miss : single i ∉ (Finset.univ.map (bulk (g:=g) (f:=f))) := by
      simp [Finset.mem_map]
    simp only [members,Finset.card_insert_of_notMem miss,Finset.card_map,Finset.card_univ,Fintype.card_fin]
    omega
  · simp [members]

private def groupId {g f : ℕ} : Cell g f → ℂ
  | .inl (i,_) => (i.val : ℂ)+1
  | .inr _ => 0

private def headFlag {g f : ℕ} : Cell g f → ℂ
  | .inr (.inl _) => 1
  | _ => 0

private def tailFlag {g f : ℕ} : Cell g f → ℂ
  | .inr (.inr _) => 1
  | _ => 0

private def value {g f : ℕ} : Cell g f → ℂ
  | .inr (.inl i) => (i.val:ℂ)
  | _ => 0

private def row {g f : ℕ} (i : Cell g f) : Fin 8 → ℂ :=
  ![groupId i,tailFlag i,value i,headFlag i,0,0,0,0]
private def col {g f : ℕ} (j : Cell g f) : Fin 8 → ℂ :=
  ![1,tailFlag j,headFlag j,-value j,0,0,0,0]

private lemma pattern {g f : ℕ} (i j : Cell g f) :
    -groupId j+(∑ h, col j h*row i h)=0 ↔ j∈members i := by
  rw [member_iff]
  have loss (k : Fin g) : (k.val:ℂ)+1≠0 := by exact_mod_cast (show k.val+1≠0 by omega)
  have ident : -groupId j+(∑ h, col j h*row i h)=
      groupId i-groupId j+tailFlag i*tailFlag j+value i*headFlag j-headFlag i*value j := by
    simp [col,row,Fin.sum_univ_succ]
    ring
  rw [ident]
  rcases i with ⟨i,v⟩ | (i|i) <;> rcases j with ⟨j,w⟩ | (j|j) <;>
    simp [groupId,tailFlag,headFlag,value,Adj,loss,sub_eq_zero,Fin.ext_iff] <;>
    intro eq <;> apply loss j <;> linear_combination -eq

/-- A matching and two repeated vertex sets make an f-regular special block
of size 2f−1. Each ordinary block contributes f further vertices. The affine
point/hyperplane representation costs four coordinates independently of f. -/
theorem perfect_square (g f : ℕ) (pos : 0<f) :
    let K:=(g+2)*f-1
    Aug 10 K K 0 0 (K+f) (9*K-f) := by
  intro K
  have size : Fintype.card (Cell g f)=K := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [K];rw [Nat.add_mul];omega
  have fits : f≤Fintype.card (Cell g f) := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega
  have regular (j : Cell g f) : (Finset.univ.filter (fun i=>j∈members i)).card=f := by
    have eq : Finset.univ.filter (fun i=>j∈members i)=members j := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,member_iff]
      exact symmetric i j
    rw [eq];exact degree pos j
  have w:=incidence_span 8 f f fits members regular (fun i => (degree pos i).le)
    row col (fun j => -groupId j) pattern
  rwa [size] at w

end FriedlandSeventy

/- Sharp pure crosses for the class-71 sources of a class-70 target. -/

namespace FriedlandSeventy

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open private FriedlandMultiway.save_one_many from FriedlandMultiway

/-- One matching defect can be placed at the front of a rectangle and extended
by exact 24-row blocks along the middle dimension. -/
theorem one_cross (f k : ℕ) (pos : 0<k) (fits : k≤f) :
    Aug 10 (24*f-1) (24*k-1) 0 0 (25*k-1) (215*f-9) := by
  have square := perfect_square 22 k pos
  change Aug 10 (24*k-1) (24*k-1) 0 0 (24*k-1+k) (9*(24*k-1)-k) at square
  rw [show 24*k-1+k=25*k-1 by omega,show 9*(24*k-1)-k=215*k-9 by omega] at square
  have extra:=FriedlandMultiway.save_one_many (f-k) (24*k-1) (25*k-1) (by omega)
  have both:=split_second (a:=10) (c:=24*k-1) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
    (β:=25*k-1) (γ₁:=215*k-9) (γ₂:=215*(f-k))
    (by simpa only [Nat.add_zero] using square) (by simpa only [Nat.add_zero] using extra)
  simpa only [Nat.add_zero,show 24*k-1+24*(f-k)=24*f-1 by omega,
    show 215*k-9+215*(f-k)=215*f-9 by omega] using both

/-- A rectangle whose sides are 24f−1 and 24k−t reaches its full volume
budget exactly when k≤tf, for positive strips t≤k. -/
theorem cross (f t k : ℕ) (positive : 0<f) (strips : t≤k) (volume : k≤t*f) :
    Aug 10 (24*f-1) (24*k-t) 0 0 (25*k-t) (215*f-9) := by
  induction t generalizing k with
  | zero =>
    simp only [Nat.zero_mul,Nat.le_zero] at volume
    subst k
    simpa only [Nat.mul_zero,Nat.sub_zero] using
      (swap_last_two (empty_middle 10 (24*f-1) 0 0 (215*f-9) 0))
  | succ t ih =>
    let part:=min f (k-t)
    have partPos : 0<part := by dsimp [part];omega
    have partMax : part≤f := Nat.min_le_left _ _
    have partK : part≤k-t := Nat.min_le_right _ _
    have base : t≤t*f := by simpa using Nat.mul_le_mul_left t positive
    have rest : k-part≤t*f := by
      rw [Nat.succ_mul] at volume
      dsimp [part]
      by_cases le : f≤k-t
      · rw [Nat.min_eq_left le];omega
      · rw [Nat.min_eq_right (by omega)];omega
    have small:=ih (k-part) (by omega) rest
    have last:=one_cross f part partPos partMax
    have combined := split_third (a:=10) (b:=24*f-1) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
      (β₁:=25*(k-part)-t) (β₂:=25*part-1) (γ:=215*f-9)
      (by simpa only [Nat.add_zero] using small) (by simpa only [Nat.add_zero] using last)
    simpa only [Nat.add_zero,show 24*(k-part)-t+(24*part-1)=24*k-(t+1) by omega,
      show 25*(k-part)-t+(25*part-1)=25*k-(t+1) by omega] using combined

end FriedlandSeventy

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

/- An explicit coupled-source construction reduces the tail of residue 70
to two nearly equal members of residue 71. -/

namespace FriedlandSeventy

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented
open private FriedlandMultiway.extend FriedlandMultiway.save_one_many from FriedlandMultiway

abbrev Ray70 (m : ℕ) : Prop := IsGenericRank [10,120*m+70,1032*m+670] (1075*m+627)
abbrev Ray71 (x : ℕ) : Prop := IsGenericRank [10,120*x+71,1032*x+679] (1075*x+636)

/-- Each negative anchor has one missing middle slot and nine missing third slots
in its pure cross. The general construction pays exactly the resulting volume inequality. -/
theorem negative_cross (m x : ℕ) (small : x < m)
    (volume : 43*(m-x) ≤ 9*(5*x+3)) :
    Aug 10 (120*x+71) (1032*m+670-(1032*x+679)) 0 0
      (1075*m+627-(1075*x+636)) (1075*x+636) := by
  have branch:=cross (5*x+3) 9 (43*(m-x)) (by omega) (by omega) volume
  rw [show 24*(5*x+3)-1=120*x+71 by omega,
      show 24*(43*(m-x))-9=1032*m+670-(1032*x+679) by omega,
      show 25*(43*(m-x))-9=1075*m+627-(1075*x+636) by omega,
      show 215*(5*x+3)-9=1075*x+636 by omega] at branch
  exact branch

private theorem lifted (m x : ℕ) (small : x < m)
    (volume : 43*(m-x) ≤ 9*(5*x+3)) (anchor : Ray71 x) :
    Aug 10 (120*x+71) (1032*m+670) (1075*x+636) 0 (1075*m+627-(1075*x+636)) 0 := by
  have w:=FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic anchor
  exact FriedlandMultiway.extend (by omega : 1032*x+679 ≤ 1032*m+670)
    (zero_iff_spans.mpr w) (negative_cross m x small volume)

private theorem lifted_donor (m : ℕ) (large : 3 ≤ m) :
    Aug 10 288 (1032*m+670) 2580 0 (1075*m+627-2580) 0 := by
  have old : Aug 10 288 2545 2580 0 0 0 :=
    FriedlandMultiway.seed_at (b:=288) (by decide)
  have extra:=FriedlandMultiway.save_one_many 12 (1032*m+670-2545) (1075*m+627-2580) (by omega)
  exact FriedlandMultiway.extend (by omega : 2545 ≤ 1032*m+670) old extra

/-- Gluing two sharp residue-71 sources with the fixed neutral width 288.
All three cross conditions give actual augmented spanning configurations. -/
theorem transfer (m x y : ℕ) (total : x+y+3=m)
    (leftRoom : 43*(m-x) ≤ 9*(5*x+3)) (rightRoom : 43*(m-y) ≤ 9*(5*y+3))
    (left : Ray71 x) (right : Ray71 y) : Ray70 m := by
  let C:=1032*m+670
  let R:=1075*m+627
  let px:=1075*x+636
  let py:=1075*y+636
  have ex := lifted m x (by omega) leftRoom left
  have ey := lifted m y (by omega) rightRoom right
  have fixed := lifted_donor m (by omega)
  have sum : px+py+2580=R := by dsimp only [px,py,R];omega
  change Aug 10 _ C px 0 (R-px) 0 at ex
  change Aug 10 _ C py 0 (R-py) 0 at ey
  change Aug 10 288 C 2580 0 (R-2580) 0 at fixed
  rw [show R-px=2580+py by omega] at ex
  rw [show R-py=2580+px by omega] at ey
  have pair:=split_second (β:=2580) ex ey
  rw [show R-2580=px+py by omega] at fixed
  have glued:=split_second (β:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.add_zero,Nat.zero_add] using pair :
       Aug 10 (120*x+71+(120*y+71)) C (px+py) 0 (0+2580) 0)
    (by simpa only [Nat.zero_add] using fixed : Aug 10 288 C 2580 0 (0+(px+py)) 0)
  have width : 120*x+71+(120*y+71)+288=120*m+70 := by omega
  rw [width,sum] at glued
  have count := FriedlandPeriod120.price m 70 (by decide) (by omega)
  change 10*(120*m+70)*FriedlandTwoFifths.third (120*m+70) ⌈/⌉
    (10+(120*m+70)+FriedlandTwoFifths.third (120*m+70)-2)=1075*m+627 at count
  have side : FriedlandTwoFifths.third (120*m+70)=C := by
    dsimp only [FriedlandTwoFifths.third,C];omega
  rw [side] at count
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by omega) count.symm (zero_iff_spans.mp glued)

/-- All levels m≥149, and also odd m≥105, admit balanced residue-71 anchors.
The two inputs are equal at an odd level and consecutive at an even level. -/
theorem balanced (m : ℕ) (large : 149 ≤ m ∨ (105 ≤ m ∧ m%2=1))
    (left : Ray71 ((m-3)/2)) (right : Ray71 ((m-2)/2)) : Ray70 m := by
  exact transfer m ((m-3)/2) ((m-2)/2) (by omega) (by omega) (by omega) left right

/-- A proof on residue 71 from level 6 onward settles residue 70 from level 149 onward. -/
theorem cofinite_of_71 (family71 : ∀ x : ℕ, 6 ≤ x → Ray71 x) (m : ℕ) (large : 149 ≤ m) : Ray70 m :=
  balanced m (Or.inl large) (family71 _ (by omega)) (family71 _ (by omega))

/-- Once residue 71 is given, only finitely many residue-70 levels remain:
6 through 104 and the even levels from 106 through 148. -/
theorem finite_remainder (family71 : ∀ x : ℕ, 6 ≤ x → Ray71 x) :
    (∀ m : ℕ, 6 ≤ m → Ray70 m) ↔
      ∀ m : ℕ, 6 ≤ m → (m<105 ∨ (m<149 ∧ m%2=0)) → Ray70 m := by
  constructor
  · intro all m hm _;exact all m hm
  · intro early m hm
    by_cases covered : 149 ≤ m ∨ (105 ≤ m ∧ m%2=1)
    · exact balanced m covered (family71 _ (by omega)) (family71 _ (by omega))
    · exact early m hm (by omega)

end FriedlandSeventy

#print axioms FriedlandSeventy.incidence_span

#print axioms FriedlandSeventy.perfect_square

#print axioms FriedlandSeventy.one_cross

#print axioms FriedlandSeventy.cross

#print axioms FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic

#print axioms FriedlandSeventy.negative_cross

#print axioms FriedlandSeventy.transfer

#print axioms FriedlandSeventy.balanced

#print axioms FriedlandSeventy.cofinite_of_71

#print axioms FriedlandSeventy.finite_remainder
