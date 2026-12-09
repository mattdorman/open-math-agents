import FriedlandTwoFifthsPropagation

/-! A binary weighted block of size 224 suffices for the 3,766-slice endpoint. -/

namespace FriedlandGap430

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

private def marks : Fin 17 ⊕ Unit → ℕ := Sum.elim (fun _ => 224) (fun _ => 44)
private def rows : Fin 17 ⊕ Unit → ℕ := Sum.elim (fun _ => 5) (fun _ => 1)
private def weights (big : Matrix (Fin 5) (Fin 224) ℂ) (i : Fin 17 ⊕ Unit) :
    Matrix (Fin (rows i)) (Fin (marks i)) ℂ := by
  cases i with
  | inl _ => exact big
  | inr _ => exact fun _ _ => 1

set_option maxRecDepth 10000 in
/-- Seventeen identical perfect 224-point blocks and one ordinary 44-point
block give an actual complex tangent witness, via simultaneous specialization. -/
theorem rank_of_packet (big : Matrix (Fin 5) (Fin 224) ℂ)
    (onto : Function.Surjective big.mulVec)
    (packet : ∃ mark : Fin 224 ↪ Fin 3852, ∃ x : Fin 3852 → Fin 10 → ℂ,
      ∃ y : Fin 3852 → Fin 430 → ℂ, CriticalLargeAxes.WeightedKernel mark big x y) :
    IsGenericRank [10,430,3766] 3852 := by
  have ord := CriticalRationalPackets.ordinary_at_width (h:=10) (A:=10) (B:=430) (r:=3852)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change CriticalLargeAxes.OrdinarySpecimen 10 430 3852 44 at ord
  have full : CriticalTensor.Spans 10 430 3766 3852 := by
    refine CriticalLargeAxes.spans_of_weighted_blocks (I:=Fin 17 ⊕ Unit)
      (J:=fun i=>Fin (marks i)) (W:=fun i=>Fin (rows i)) (by decide) ?_ ?_ (weights big) ?_ ?_
    · rw [Fintype.sum_sum_type]
      change (∑ _ : Fin 17,Fintype.card (Fin 224))+(∑ _ : Unit,Fintype.card (Fin 44))=3852
      simp
    · rw [Fintype.sum_sum_type]
      change (∑ _ : Fin 17,Fintype.card (Fin 5))+(∑ _ : Unit,Fintype.card (Fin 1))=3852-3766
      simp
    · rintro (i|_)
      · exact onto
      · change Function.Surjective (Matrix.mulVec (fun _ : Fin 1 => fun _ : Fin 44 => (1:ℂ)))
        intro f
        refine ⟨fun j => if j=0 then f 0 else 0,?_⟩
        funext i
        change Fin 1 at i
        have eq : i=0 := Subsingleton.elim _ _
        subst i
        simp [Matrix.mulVec,dotProduct]
    · rintro (i|_)
      · exact packet
      · change ∃ mark : Fin 44 ↪ Fin 3852, ∃ x : Fin 3852 → Fin 10 → ℂ,
          ∃ y : Fin 3852 → Fin 430 → ℂ, CriticalLargeAxes.WeightedKernel mark
            (fun _ : Fin 1 => fun _ : Fin 44 => (1:ℂ)) x y
        obtain ⟨mark,x,y,ok⟩ := ord
        refine ⟨mark,x,y,?_⟩
        intro F outer left right weighted
        exact ok F outer left right (by simpa only [one_smul] using weighted (0 : Fin 1))
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide) (by decide)
    (by decide) full

end FriedlandGap430

#print axioms FriedlandGap430.packet_lift
#print axioms FriedlandGap430.rank_of_packet
