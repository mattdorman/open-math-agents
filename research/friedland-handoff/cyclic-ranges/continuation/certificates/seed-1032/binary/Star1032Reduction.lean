import FriedlandFullIntegerCriticalAudit

/-! A binary weighted block of size 215 suffices for the 8,944-slice endpoint. -/

namespace FriedlandGap1032

open FriedlandPeriodCore Arxiv.«0805.3777»

/-- A left inverse modulo two lifts to characteristic zero by its determinant. -/
theorem injective_lift {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℤ)
    (good : Function.Injective (M.map (Int.castRingHom (ZMod 2))).mulVec) :
    Function.Injective (M.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let A := M.map (Int.castRingHom (ZMod 2))
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr good)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix'];exact hL
  let N : Matrix J I ℤ := fun j i => (B j i).val
  have reduce : N.map (Int.castRingHom (ZMod 2))=B := by
    ext j i;change (((B j i).val : ℤ) : ZMod 2)=B j i;simp
  have residue : (Int.castRingHom (ZMod 2)) (N*M).det=1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,reduce,left,Matrix.det_one]
  have nz : (N*M).det≠0 := by intro h;rw [h,map_zero] at residue;exact zero_ne_one residue
  have unit : IsUnit (((N*M).map (Int.castRingHom ℂ)).det) := by
    apply isUnit_iff_ne_zero.mpr
    rw [←RingHom.mapMatrix_apply,←RingHom.map_det]
    change ((N*M).det : ℂ) ≠ 0
    exact_mod_cast nz
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr unit)
  intro x y eq
  apply hi
  rw [Matrix.map_mul,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,eq]

/-- The matrix of the finite-field weighted normal equations has integral entries. -/
def stack {A B S G W : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (label : G → S) (weight : Matrix W G ℤ) (x : S → A → ℤ) (y : S → B → ℤ) :
    Matrix ((G × (S ⊕ (A ⊕ B))) ⊕ (W × (A × B))) (G × (A × B)) ℤ :=
  fun row col => row.elim
    (fun ge => if col.1=ge.1 then ge.2.elim
      (fun s => x s col.2.1*y s col.2.2)
      (Sum.elim (fun i => if col.2.1=i then y (label ge.1) col.2.2 else 0)
        (fun j => if col.2.2=j then x (label ge.1) col.2.1 else 0)) else 0)
    (fun wij => if col.2=wij.2 then weight wij.1 col.1 else 0)

private theorem stack_iff (K : Type*) [Field K] {A B S G W : Type*}
    [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (label : G → S) (weight : Matrix W G ℤ) (x : S → A → ℤ) (y : S → B → ℤ) :
    Function.Injective ((stack label weight x y).map (Int.castRingHom K)).mulVec ↔
    CriticalLargeAxes.WeightedKernel label (weight.map (Int.castRingHom K))
      (fun t i => (x t i:K)) (fun t j => (y t j:K)) := by
  refine CriticalLastSlice.TwoPlanes.weighted_stack_iff label (weight.map (Int.castRingHom K))
    (fun t i => (x t i:K)) (fun t j => (y t j:K)) _ ?_
  rintro (⟨g,s|i|j⟩|⟨w,ij⟩) ⟨t,uv⟩ <;>
    simp [stack,Matrix.map_apply,apply_ite] <;> split_ifs <;> simp_all

theorem packet_lift {A B S G W : Type*}
    [Fintype A] [Fintype B] [Fintype S] [Fintype G] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (label : G → S) (weight : Matrix W G ℤ) (x : S → A → ℤ) (y : S → B → ℤ)
    (good : CriticalLargeAxes.WeightedKernel label (weight.map (Int.castRingHom (ZMod 2)))
      (fun t i => (x t i:ZMod 2)) (fun t j => (y t j:ZMod 2))) :
    CriticalLargeAxes.WeightedKernel label (weight.map (Int.castRingHom ℂ))
      (fun t i => (x t i:ℂ)) (fun t j => (y t j:ℂ)) :=
  (stack_iff ℂ label weight x y).mp
    (injective_lift _ ((stack_iff (ZMod 2) label weight x y).mpr good))

set_option maxRecDepth 24000 in
/-- Forty-three perfect seven-relation packets give the 8,944-slice endpoint. -/
theorem rank_of_packet (big : Matrix (Fin 7) (Fin 215) ℂ)
    (onto : Function.Surjective big.mulVec)
    (packet : ∃ mark : Fin 215 ↪ Fin 9245, ∃ x : Fin 9245 → Fin 10 → ℂ,
      ∃ y : Fin 9245 → Fin 1032 → ℂ, CriticalLargeAxes.WeightedKernel mark big x y) :
    IsGenericRank [10,1032,8944] 9245 := by
  have full : CriticalTensor.Spans 10 1032 8944 9245 := by
    refine CriticalLargeAxes.spans_of_weighted_blocks (I:=Fin 43)
      (J:=fun _=>Fin 215) (W:=fun _=>Fin 7) (by decide) ?_ ?_ (fun _=>big)
      (fun _=>onto) (fun _=>packet)
    · simp
    · simp
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide) (by decide)
    (by decide) full

end FriedlandGap1032

#print axioms FriedlandGap1032.packet_lift
#print axioms FriedlandGap1032.rank_of_packet

/- Coordinate-star support and its exact reduction to 1032 scalar unknowns per marked normal. -/

namespace FriedlandGap1032.Star

set_option maxRecDepth 24000

open FriedlandPeriodCore Arxiv.«0805.3777»

abbrev Point := (Fin 1032 × Fin 8) ⊕ Fin 989

def X {K : Type*} [Zero K] [One K] (g : Fin 1032 → Fin 9) (xi : Fin 989 → Fin 9 → K) :
    Point → Fin 10 → K
  | .inl (j,v),i => if i=((g j).succAbove v).succ then 1 else 0
  | .inr s,i => Fin.cases 1 (xi s) i

def Y {K : Type*} [Zero K] [One K] (eta : Fin 989 → Fin 1032 → K) : Point → Fin 1032 → K
  | .inl (j,_),k => if k=j then 1 else 0
  | .inr s,j => eta s j

/-- The scalar equations after removing the pinned cells and eliminating the top row. -/
def Reduced {K : Type*} [Field K] (g : Fin 1032 → Fin 9)
    (xi : Fin 989 → Fin 9 → K) (eta : Fin 989 → Fin 1032 → K) (mark : Fin 215 → Fin 989)
    (wt : Matrix (Fin 7) (Fin 215) K) : Prop :=
  ∀ v : Fin 215 → Fin 1032 → K,
    (∀ t s,∑ j,eta s j*(xi s (g j)-xi (mark t) (g j))*v t j=0) →
    (∀ t k,∑ j,(if k=g j then eta (mark t) j*v t j else 0)=0) →
    (∀ w j,∑ t,wt w t*v t j=0) →
    (∀ w j,∑ t,wt w t*(xi (mark t) (g j)*v t j)=0) → v=0

theorem from_reduced {K : Type*} [Field K] (g : Fin 1032 → Fin 9)
    (xi : Fin 989 → Fin 9 → K) (eta : Fin 989 → Fin 1032 → K) (mark : Fin 215 → Fin 989)
    (wt : Matrix (Fin 7) (Fin 215) K) (good : Reduced g xi eta mark wt) :
    CriticalLargeAxes.WeightedKernel (fun t => .inr (mark t) : Fin 215 → Point)
      wt (X g xi) (Y eta) := by
  classical
  intro F outer left right sums
  let v (t : Fin 215) (j : Fin 1032) := F t ((g j).succ,j)
  have pin (t : Fin 215) (j : Fin 1032) (i : Fin 9) (diff : i≠g j) : F t (i.succ,j)=0 := by
    obtain ⟨l,eq⟩ := Fin.exists_succAbove_eq diff
    have h := outer t (Sum.inl (j,l))
    simpa [Fintype.sum_prod_type,X,Y,eq,ite_mul,mul_ite,Finset.sum_ite_eq'] using h
  have row (t : Fin 215) (j : Fin 1032) (i : Fin 9) :
      F t (i.succ,j)=if i=g j then v t j else 0 := by
    split_ifs with hit
    · subst i;rfl
    · exact pin t j i hit
  have top (t : Fin 215) (j : Fin 1032) : F t (0,j)=-(xi (mark t) (g j)*v t j) := by
    have h := right t j
    rw [Fin.sum_univ_succ] at h
    simp only [X,Fin.cases_zero,Fin.cases_succ,one_mul,row,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
    exact eq_neg_of_add_eq_zero_left h
  have eqs (t : Fin 215) (s : Fin 989) :
      ∑ j,eta s j*(xi s (g j)-xi (mark t) (g j))*v t j=0 := by
    have h := outer t (.inr s)
    rw [Fintype.sum_prod_type,Finset.sum_comm] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succ]
    simp only [X,Y,Fin.cases_zero,Fin.cases_succ,one_mul,row,top,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  have rows (t : Fin 215) (k : Fin 9) :
      ∑ j,(if k=g j then eta (mark t) j*v t j else 0)=0 := by
    simpa only [Y,row,mul_ite,mul_zero] using left t k.succ
  have base (w : Fin 7) (j : Fin 1032) : ∑ t,wt w t*v t j=0 := by
    simpa only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun (sums w) ((g j).succ,j)
  have weighted (w : Fin 7) (j : Fin 1032) : ∑ t,wt w t*(xi (mark t) (g j)*v t j)=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,top,mul_neg,
      Finset.sum_neg_distrib,neg_eq_zero] using congrFun (sums w) (0,j)
  have zero := good v eqs rows base weighted
  funext t ⟨i,j⟩
  rcases Fin.eq_zero_or_eq_succ i with h|⟨k,h⟩
  · subst i;simp only [top,zero,Pi.zero_apply,mul_zero,neg_zero]
  · subst i;simp only [row,zero,Pi.zero_apply,ite_self]

private theorem congr_X {K : Type*} [Field K] (g : Fin 1032 → Fin 9) (xi : Fin 989 → Fin 9 → ℤ) :
    (fun t i => (X (K:=ℤ) g xi t i:K))=X g (fun t i => (xi t i:K)) := by
  funext t i
  rcases t with ⟨j,v⟩ | s
  · simp [X,apply_ite]
  · rcases Fin.eq_zero_or_eq_succ i with h|⟨k,h⟩ <;> subst i <;> simp [X]

private theorem congr_Y {K : Type*} [Field K] (eta : Fin 989 → Fin 1032 → ℤ) :
    (fun t j => (Y (K:=ℤ) eta t j:K))=Y (fun t j => (eta t j:K)) := by
  funext t j
  rcases t with ⟨k,v⟩ | s <;> simp [Y,apply_ite]

/-- It suffices to check the reduced scalar system in the binary field. -/
theorem rank_of_star (g : Fin 1032 → Fin 9) (xi : Fin 989 → Fin 9 → ℤ)
    (eta : Fin 989 → Fin 1032 → ℤ) (mark : Fin 215 ↪ Fin 989) (wt : Matrix (Fin 7) (Fin 215) ℤ)
    (onto : Function.Surjective (wt.map (Int.castRingHom ℂ)).mulVec)
    (good : Reduced g (fun t i => (xi t i:ZMod 2)) (fun t j => (eta t j:ZMod 2))
      mark (wt.map (Int.castRingHom (ZMod 2)))) :
    IsGenericRank [10,1032,8944] 9245 := by
  classical
  let label : Fin 215 → Point := fun t => .inr (mark t)
  have modtwo := from_reduced g _ _ mark _ good
  have intData : CriticalLargeAxes.WeightedKernel label (wt.map (Int.castRingHom (ZMod 2)))
      (fun t i=>(X (K:=ℤ) g xi t i : ZMod 2)) (fun t j=>(Y (K:=ℤ) eta t j : ZMod 2)) := by
    rw [congr_X,congr_Y]
    exact modtwo
  have complex := FriedlandGap1032.packet_lift label wt (X g xi) (Y eta) intData
  let e : Point ≃ Fin 9245 := Fintype.equivFinOfCardEq (by simp [Point])
  let emb : Fin 215 ↪ Fin 9245 := ⟨fun t=>e (label t), fun _ _ h => mark.injective (Sum.inr.inj (e.injective h))⟩
  have placed (t : Fin 215) : e.symm (emb t)=label t := e.symm_apply_apply _
  apply FriedlandGap1032.rank_of_packet _ onto
  refine ⟨emb,fun t i=>(X (K:=ℤ) g xi (e.symm t) i:ℂ),fun t j=>(Y (K:=ℤ) eta (e.symm t) j:ℂ),?_⟩
  intro F outer left right sums
  exact complex F (fun t s => by simpa only [e.symm_apply_apply] using outer t (e s))
    (fun t i=>by simpa only [placed] using left t i)
    (fun t j=>by simpa only [placed] using right t j) sums

end FriedlandGap1032.Star

#print axioms FriedlandGap1032.Star.rank_of_star
