import FriedlandNinetyFiveMixed

/-! Exact third-side plateaus in residue 95, including the exceptional initial width. -/

namespace FriedlandNinetyFiveMixed

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented
set_option maxRecDepth 12000

abbrev lower (n : ℕ) := C n - (if n=0 then 9 else 8)

private theorem ceiling_iff {v d r : ℕ} (den : 0<d) (rp : 0<r) :
    v ⌈/⌉ d=r ↔ v≤d*r ∧ d*(r-1)<v := by
  have upper : v ⌈/⌉ d≤r ↔ v≤d*r := ceilDiv_le_iff_le_mul den
  have previous : v ⌈/⌉ d≤r-1 ↔ v≤d*(r-1) := ceilDiv_le_iff_le_mul den
  omega

/-- There are ten third widths at b=215 and nine at every later width.
Both the lower and the upper neighbors outside the interval have different counts. -/
theorem plateau_count (n k : ℕ) :
    10*B n*k ⌈/⌉ (10+B n+k-2)=Z n ↔ lower n≤k ∧ k≤C n := by
  have sides : 10+B n+k-2=S n+k := by unfold B S;omega
  have factor : 10*B n=Z n+D n := by unfold B Z D;omega
  have den : 0<S n+k := by unfold S;omega
  have rp : 0<Z n := by unfold Z;omega
  have dp : 0<D n := by unfold D;omega
  have top : Z n*S n=D n*C n+(52*n+90) := by unfold Z S D C;ring
  have small : 52*n+90 < D n := by unfold D;omega
  have endQuot : (Z n*S n)/D n=C n := by
    rw [top,Nat.mul_add_div dp,Nat.div_eq_of_lt small,Nat.add_zero]
  have startQuot : ((Z n-1)*S n)/(D n+1)+1=lower n := by
    by_cases zero : n=0
    · subst n;decide
    have saldo : (Z n-1)*S n+25=(D n+1)*(C n-9)+25*n := by
      rw [show Z n-1=1075*n+1925 by unfold Z;omega,show C n-9=1032*n+1908 by unfold C;omega]
      unfold S D;ring
    have split : (Z n-1)*S n=(D n+1)*(C n-9)+(25*n-25) := by omega
    have rem : 25*n-25<D n+1 := by unfold D;omega
    rw [split,Nat.mul_add_div (by omega : 0<D n+1),Nat.div_eq_of_lt rem,Nat.add_zero]
    simp only [lower,if_neg zero]
    unfold C;omega
  have hi : (Z n+D n)*k≤(S n+k)*Z n ↔ k≤C n := by
    rw [Nat.add_mul (Z n) (D n) k,Nat.add_mul (S n) k (Z n),Nat.mul_comm (S n) (Z n),Nat.mul_comm k (Z n)]
    calc
      Z n*k+D n*k≤Z n*S n+Z n*k ↔ k*D n≤Z n*S n := by rw [Nat.mul_comm k (D n)];omega
      _ ↔ k≤Z n*S n/D n := (Nat.le_div_iff_mul_le dp).symm
      _ ↔ k≤C n := by rw [endQuot]
  have lo : (S n+k)*(Z n-1)<(Z n+D n)*k ↔ lower n≤k := by
    rw [show Z n+D n=(Z n-1)+(D n+1) by omega,Nat.add_mul (S n) k (Z n-1),Nat.add_mul (Z n-1) (D n+1) k,
        Nat.mul_comm (S n) (Z n-1),Nat.mul_comm k (Z n-1)]
    calc
      (Z n-1)*S n+(Z n-1)*k<(Z n-1)*k+(D n+1)*k ↔ (Z n-1)*S n<k*(D n+1) := by
        rw [Nat.mul_comm k (D n+1)];omega
      _ ↔ ((Z n-1)*S n)/(D n+1)<k := (Nat.div_lt_iff_lt_mul (by omega : 0<D n+1)).symm
      _ ↔ lower n≤k := by omega
  rw [sides,ceiling_iff den rp,factor,hi,lo,and_comm]

theorem plateau (cap : SharedCap) (n k : ℕ) (lo : lower n≤k) (hi : k≤C n) :
    IsGenericRank [10,B n,k] (Z n) := by
  have restricted:=FriedlandLowMidpoint.project hi (top_room cap n)
  have order : B n≤k := by
    unfold B lower C at *
    split at lo <;> omega
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by unfold B;omega) order
    ((plateau_count n k).2 ⟨lo,hi⟩).symm (zero_iff_spans.mp restricted)

theorem all_class95_plateau (cap : SharedCap) (b k : ℕ) (critical : 193≤b) (phase : b%120=95)
    (lo : FriedlandTwoFifths.third b - (if b=215 then 9 else 8) ≤ k)
    (hi : k ≤ FriedlandTwoFifths.third b) :
    IsGenericRank [10,b,k] (FriedlandTwoFifths.price b) := by
  let n:=b/120-1
  have tally:=Nat.div_add_mod b 120
  have bs : B n=b := by dsimp only [B,n];omega
  have cs : FriedlandTwoFifths.third b=C n := by rw [←bs];unfold FriedlandTwoFifths.third B C;omega
  have rs : FriedlandTwoFifths.price b=Z n := by
    unfold FriedlandTwoFifths.price
    rw [cs,←bs];exact count n
  rw [cs] at lo hi
  have cut : n=0 ↔ b=215 := by dsimp only [B] at bs;omega
  have bot : lower n≤k := by simpa only [lower,cut] using lo
  rw [rs,←bs];exact plateau cap n k bot hi

end FriedlandNinetyFiveMixed

#print axioms FriedlandNinetyFiveMixed.plateau_count
#print axioms FriedlandNinetyFiveMixed.plateau
#print axioms FriedlandNinetyFiveMixed.all_class95_plateau
