import FriedlandSeventyMixed

/-! The entire rank plateau of the class-70 endpoint. -/

namespace FriedlandSeventyMixed

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap

set_option maxRecDepth 12000

private theorem ceiling_iff {V D r : ℕ} (den : 0<D) (rp : 0<r) :
    V ⌈/⌉ D=r ↔ V≤D*r ∧ D*(r-1)<V := by
  have upper : V ⌈/⌉ D≤r ↔ V≤D*r := ceilDiv_le_iff_le_mul den
  have previous : V ⌈/⌉ D≤r-1 ↔ V≤D*(r-1) := ceilDiv_le_iff_le_mul den
  omega

/-- The ten-width plateau is exact, including its lower and upper cuts.
This is pure dimension arithmetic and has no finite cap hypothesis. -/
theorem plateau_count (n k : ℕ) :
    10*B n*k ⌈/⌉ (10+B n+k-2)=Z n ↔ C n-9≤k ∧ k≤C n := by
  have sides : 10+B n+k-2=S n+k := by unfold B S;omega
  have factor : 10*B n=Z n+D n := by unfold B Z D;omega
  have den : 0<S n+k := by unfold S;omega
  have rankPos : 0<Z n := by unfold Z;omega
  have dp : 0<D n := by unfold D;omega
  have top : Z n*S n=D n*C n+4*n := by unfold Z S D C;ring
  have small : 4*n<D n := by unfold D;omega
  have endQuot : (Z n*S n)/D n=C n := by
    rw [top,Nat.mul_add_div dp,Nat.div_eq_of_lt small,Nat.add_zero]
  have lower : (Z n-1)*S n=(D n+1)*(C n-10)+(102*n+90) := by
    rw [show Z n-1=1075*n+1701 by unfold Z;omega,show C n-10=1032*n+1692 by unfold C;omega]
    unfold S D;ring
  have smaller : 102*n+90<D n+1 := by unfold D;omega
  have startQuot : ((Z n-1)*S n)/(D n+1)=C n-10 := by
    rw [lower,Nat.mul_add_div (by omega : 0<D n+1),Nat.div_eq_of_lt smaller,Nat.add_zero]
  have upperIff : (Z n+D n)*k≤(S n+k)*Z n ↔ k≤C n := by
    rw [Nat.add_mul (Z n) (D n) k,Nat.add_mul (S n) k (Z n),Nat.mul_comm (S n) (Z n),Nat.mul_comm k (Z n)]
    calc
      Z n*k+D n*k≤Z n*S n+Z n*k ↔ k*D n≤Z n*S n := by rw [Nat.mul_comm k (D n)];omega
      _ ↔ k≤Z n*S n/D n := (Nat.le_div_iff_mul_le dp).symm
      _ ↔ k≤C n := by rw [endQuot]
  have lowerIff : (S n+k)*(Z n-1)<(Z n+D n)*k ↔ C n-9≤k := by
    rw [show Z n+D n=(Z n-1)+(D n+1) by omega,Nat.add_mul (S n) k (Z n-1),Nat.add_mul (Z n-1) (D n+1) k,
        Nat.mul_comm (S n) (Z n-1),Nat.mul_comm k (Z n-1)]
    calc
      (Z n-1)*S n+(Z n-1)*k<(Z n-1)*k+(D n+1)*k ↔ (Z n-1)*S n<k*(D n+1) := by
        rw [Nat.mul_comm k (D n+1)];omega
      _ ↔ ((Z n-1)*S n)/(D n+1)<k := (Nat.div_lt_iff_lt_mul (by omega : 0<D n+1)).symm
      _ ↔ C n-9≤k := by rw [startQuot];unfold C;omega
  rw [sides,ceiling_iff den rankPos,factor,upperIff,lowerIff,and_comm]

/-- The rank conclusion throughout the complete plateau follows from the
same single finite cap. -/
theorem plateau (cap : Cap2) (n k : ℕ) (lo : C n-9≤k) (hi : k≤C n) :
    IsGenericRank [10,B n,k] (Z n) := by
  have marks : M n+8*D n=Z n := by unfold M D Z;omega
  have depth : J n+8*S n=C n := by unfold J S C;omega
  have w:=repeat_third (L:=Z n) (r₀:=M n) (m:=D n) (partial_of_cap cap n) (full_packet n) 8 marks.le
  have full : Aug 10 (B n) (C n) (Z n) 0 0 0 := by
    simpa only [marks,depth,Nat.mul_zero,Nat.zero_add,Nat.sub_self] using w
  have restricted:=FriedlandLowMidpoint.project hi full
  have order : B n≤k := by unfold B C at *;omega
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by unfold B;omega) order
    ((plateau_count n k).mpr ⟨lo,hi⟩).symm (zero_iff_spans.mp restricted)

end FriedlandSeventyMixed

#print axioms FriedlandSeventyMixed.plateau_count
#print axioms FriedlandSeventyMixed.plateau
