import FriedlandTwoFifthsPropagation

/-! Alternating elimination of low-rank row and column constraints. -/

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

#print axioms FriedlandRaisedDonors.switched_span
