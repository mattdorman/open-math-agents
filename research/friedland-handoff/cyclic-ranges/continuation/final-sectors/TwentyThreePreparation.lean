import FriedlandTwoFifthsPropagation

/-! The two starts, the 43-coordinate cap adjustment and the exact parameter plateau for residue 23. -/

namespace FriedlandTwentyThree

set_option maxRecDepth 12000

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap

abbrev H (n : ℕ) := 5*n+3
abbrev B (n : ℕ) := 120*n+263
abbrev C (n : ℕ) := 1032*n+2330
abbrev Z (n : ℕ) := 1075*n+2356
abbrev S (n : ℕ) := 120*n+271
abbrev D (n : ℕ) := 125*n+274
abbrev J (n : ℕ) := 72*n+162
abbrev M (n : ℕ) := 75*n+164
abbrev Partial (n : ℕ) := Aug 10 (B n) (J n) (M n) 0 0 (Z n-M n)

/-- The normal heights three and eight supply the two parity starts directly. -/
theorem starts : Partial 0 ∧ Partial 1 := by
  constructor
  · exact FriedlandMarkedPackets.partial_marked_packet 3 10 263 2 164
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact FriedlandMarkedPackets.partial_marked_packet 8 10 383 5 239
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The shared cap has enough extra middle fibres to fill the 43-coordinate
difference between the class-71 and class-23 fractional packets. -/
theorem fill_right (n : ℕ)
    (common : Aug 10 240 (191+(n+1)*72) 149 0 (45+(n+1)*75) 2001) :
    Aug 10 240 (J n+144) 149 0 (M n+1) 2001 := by
  have strip : Aug 10 240 43 0 0 45 2150 :=
    FriedlandCyclicRectangle.pure_rectangle 10 240 43 10 2 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have both := split_third (a:=10) (b:=240) (r₁:=149) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=45+(n+1)*75) (β₂:=45) (γ:=2001) common strip
  simpa only [Nat.add_zero,Nat.zero_add,show 191+(n+1)*72+43=J n+144 by unfold J;omega,
    show 45+(n+1)*75+45=M n+1 by unfold M;omega] using both

private theorem ceiling_iff {V E r : ℕ} (den : 0<E) (rp : 0<r) :
    V ⌈/⌉ E=r ↔ V≤E*r ∧ E*(r-1)<V := by
  have upper : V ⌈/⌉ E≤r ↔ V≤E*r := ceilDiv_le_iff_le_mul den
  have previous : V ⌈/⌉ E≤r-1 ↔ V≤E*(r-1) := ceilDiv_le_iff_le_mul den
  omega

/-- Exactly ten third widths have the class-23 count. -/
theorem plateau_count (n k : ℕ) :
    10*B n*k ⌈/⌉ (10+B n+k-2)=Z n ↔ C n-9≤k ∧ k≤C n := by
  have sides : 10+B n+k-2=S n+k := by unfold B S;omega
  have factor : 10*B n=Z n+D n := by unfold B Z D;omega
  have den : 0<S n+k := by unfold S;omega
  have rp : 0<Z n := by unfold Z;omega
  have dp : 0<D n := by unfold D;omega
  have top : Z n*S n=D n*C n+(27*n+56) := by unfold Z S D C;ring
  have small : 27*n+56<D n := by unfold D;omega
  have endQuot : Z n*S n/D n=C n := by
    rw [top,Nat.mul_add_div dp,Nat.div_eq_of_lt small,Nat.add_zero]
  have low : (Z n-1)*S n=(D n+1)*(C n-10)+(125*n+205) := by
    rw [show Z n-1=1075*n+2355 by unfold Z;omega,show C n-10=1032*n+2320 by unfold C;omega]
    unfold S D;ring
  have smallLow : 125*n+205<D n+1 := by unfold D;omega
  have startQuot : (Z n-1)*S n/(D n+1)=C n-10 := by
    rw [low,Nat.mul_add_div (by omega : 0<D n+1),Nat.div_eq_of_lt smallLow,Nat.add_zero]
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
      _ ↔ (Z n-1)*S n/(D n+1)<k := (Nat.div_lt_iff_lt_mul (by omega : 0<D n+1)).symm
      _ ↔ C n-9≤k := by rw [startQuot];unfold C;omega
  rw [sides,ceiling_iff den rp,factor,upperIff,lowerIff,and_comm]

/-- Eight full packets absorb everything outside the fractional packet. -/
theorem finish (n : ℕ) (partialPacket : Partial n)
    (full : Aug 10 (B n) (S n) (D n) 0 0 (Z n-D n)) :
    IsGenericRank [10,B n,C n] (Z n) := by
  have marks : M n+8*D n=Z n := by unfold M D Z;omega
  have depth : J n+8*S n=C n := by unfold J S C;omega
  have attached := repeat_third (L:=Z n) (r₀:=M n) (m:=D n) partialPacket full 8 marks.le
  have spans : Aug 10 (B n) (C n) (Z n) 0 0 0 := by
    simpa only [marks,depth,Nat.mul_zero,Nat.zero_add,Nat.sub_self] using attached
  have hit := (plateau_count n (C n)).mpr ⟨Nat.sub_le _ _,le_rfl⟩
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by unfold B;omega)
    (by unfold B C;omega) hit.symm (zero_iff_spans.mp spans)

end FriedlandTwentyThree

#print axioms FriedlandTwentyThree.starts
#print axioms FriedlandTwentyThree.fill_right
#print axioms FriedlandTwentyThree.plateau_count
#print axioms FriedlandTwentyThree.finish
