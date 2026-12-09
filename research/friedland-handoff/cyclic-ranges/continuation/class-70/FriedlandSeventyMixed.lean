import FriedlandTwoFifthsPropagation
import Batteries.Tactic.OpenPrivate

/-! A two-period mixed-block induction on the affine class b=70 modulo 120. -/

namespace FriedlandSeventyMixed

set_option maxRecDepth 12000

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open private FriedlandThirdCutStride.starter from FriedlandTwoFifthsPropagation

abbrev B (n : ℕ) := 120*n+190
abbrev C (n : ℕ) := 1032*n+1702
abbrev Z (n : ℕ) := 1075*n+1702
abbrev H (n : ℕ) := 5*n
abbrev S (n : ℕ) := 120*n+198
abbrev D (n : ℕ) := 125*n+198
abbrev J (n : ℕ) := 72*n+118
abbrev M (n : ℕ) := 75*n+118

abbrev Partial (n : ℕ) := Aug 10 (B n) (J n) (M n) 0 0 (Z n-M n)
abbrev Cross2 := Aug 10 190 144 2 0 148 1700
abbrev Cap2 := Aug 10 240 190 148 0 45 2002

private theorem scalar_packet (j : ℕ) (bound : j ≤ 1702) :
    Aug 10 190 j j 0 0 (1702-j) := by
  have empty : Aug 10 190 0 0 0 0 (1702-0) := swap_last_two (empty_middle 10 190 0 0 (1702-0) 0)
  have one : Aug 10 190 1 1 0 0 (1702-1) := third_leaf (by decide)
  have done:=repeat_third (L:=1702) (r₀:=0) (m:=1) empty one j (by simpa only [Nat.mul_one,Nat.zero_add] using bound)
  simpa only [Nat.zero_add,Nat.mul_one,Nat.mul_zero] using done

/-- Two crossed ordinary points pay for the deficient pure interaction. -/
theorem double_cross : Cross2 := by
  have old := scalar_packet 2 (by decide)
  have pure : Aug 10 190 142 0 0 148 1702 :=
    FriedlandCyclicRectangle.pure_rectangle 10 190 142 8 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact split_third (a:=10) (b:=190) (r₁:=2) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=0) (β₂:=148) (γ:=1700) old pure

private theorem double_third_tile : Aug 10 120 144 0 0 150 1075 := by
  have square : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  exact FriedlandMidpointGluing.cross (a:=10) (b₀:=24) (c₀:=24) (r₀:=25) (e₀:=190) square 5 6

private theorem double_middle_tile : Aug 10 240 72 0 0 75 2150 := by
  have square : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  exact FriedlandMidpointGluing.cross (a:=10) (b₀:=24) (c₀:=24) (r₀:=25) (e₀:=190) square 10 3

/-- Direct construction of the two parity seeds of the fractional packet. -/
theorem starts : Partial 0 ∧ Partial 1 := by
  constructor
  · exact scalar_packet 118 (by decide)
  · exact FriedlandMarkedPackets.partial_marked_packet 5 10 310 3 193
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Extend across two periods. Two points occupy the cross sector and the
finite cap retains one of the 72-coordinate neutral third blocks. -/
theorem step (cap : Cap2) (n : ℕ) (prior : Partial n) : Partial (n+2) := by
  have bshape : 190+n*120=B n := by dsimp only [B];omega
  have oldOut : 1700+n*1075=Z n-2 := by dsimp only [Z];omega
  have side0:=repeat_middle (L:=150) (r₀:=2) (m:=0) double_cross double_third_tile n (by simp)
  have side : Aug 10 (B n) 144 2 0 148 (Z n-2) := by
    simpa only [Nat.mul_zero,Nat.add_zero,bshape,oldOut] using side0
  have first:=repeat_third (L:=Z n) (r₀:=M n) (m:=2) prior side 1
    (by simp only [Nat.one_mul];dsimp only [M,Z];omega)
  have cShape : J n+144=J (n+2) := by dsimp only [J];omega
  have left : Aug 10 (B n) (J (n+2)) (M n+2) 0 148 (Z n-(M n+2)) := by
    simpa only [Nat.one_mul,Nat.zero_add,cShape] using first
  have repeated:=repeat_third (L:=2150) (r₀:=148) (m:=0) cap double_middle_tile (n+1) (by simp)
  have uShape : 190+(n+1)*72=J (n+2) := by dsimp only [J];omega
  have cost : 45+(n+1)*75=M n+2 := by dsimp only [M];omega
  have right : Aug 10 240 (J (n+2)) 148 0 (M n+2) 2002 := by
    simpa only [Nat.mul_zero,Nat.add_zero,uShape,cost] using repeated
  have joined:=split_second (r₁:=M n+2) (r₂:=148) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=Z n-(M n+2)) (γ₂:=2002) (by simpa only [Nat.zero_add] using left)
                                    (by simpa only [Nat.zero_add] using right)
  have nb : B n+240=B (n+2) := by dsimp only [B];omega
  have nm : M n+2+148=M (n+2) := by dsimp only [M];omega
  have nf : Z n-(M n+2)+2002=Z (n+2)-M (n+2) := by dsimp only [Z,M];omega
  simpa only [Partial,nb,nm,nf,Nat.zero_add] using joined

theorem partial_of_cap (cap : Cap2) (n : ℕ) : Partial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n=0 ∨ n=1 ∨ 2≤n by omega) with z|o|hi
    · subst n;exact starts.1
    · subst n;exact starts.2
    · have next:=step cap (n-2) (ih (n-2) (by omega))
      simpa only [Nat.sub_add_cancel hi] using next

private theorem strides (e : ℕ) : FriedlandStride.Packet 8 24 190 e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases base : e<8
    · have seed:=FriedlandThirdCutStride.starter 8 24 190 (e+1) (by decide) (by decide)
        (by decide) (by omega) (by omega) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel] using seed
    · have prior:=ih (e-8) (by omega)
      have advanced:=FriedlandThirdCutStride.packet_step 8 24 190 (e-8) (by decide) (by decide)
        (by decide) (by decide) (by decide) (FriedlandCyclicRectangle.unrestricted_square 8 190 (by decide)) prior
      simpa only [Nat.sub_add_cancel (show 8≤e by omega)] using advanced

/-- A whole block of 5n relations at the full cost and width, for every n. -/
theorem full_packet (n : ℕ) : Aug 10 (B n) (S n) (D n) 0 0 (Z n-D n) := by
  by_cases zero : n=0
  · subst n;exact scalar_packet 198 (by decide)
  have packet:=strides (5*n-1)
  unfold FriedlandStride.Packet at packet
  dsimp only at packet
  have pos : 1≤5*n := by omega
  rw [Nat.sub_add_cancel pos] at packet
  have b : 190+5*n*24=B n := by dsimp only [B];omega
  have s : B n+8=S n := rfl
  have d : S n+(5*n-1)+1=D n := by dsimp only [S,D];omega
  have z : (8+1)*190-8+(5*n)*((8+1)*24-1)=Z n := by dsimp only [Z];omega
  rwa [b,s,d,z] at packet

theorem count (n : ℕ) : 10*B n*C n ⌈/⌉ (10+B n+C n-2)=Z n := by
  have exactVolume : 10*B n*C n+4*n=Z n*(10+B n+C n-2) := by
    rw [show 10+B n+C n-2=1152*n+1900 by unfold B C;omega]
    unfold B C Z;ring
  have pos : 0<10+B n+C n-2 := by unfold B C;omega
  have tight : 4*n<10+B n+C n-2 := by unfold B C;omega
  apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr (by rw [Nat.mul_comm (10+B n+C n-2)];omega))
  by_contra! low
  have cost:=(ceilDiv_le_iff_le_mul pos).mp (show 10*B n*C n ⌈/⌉ (10+B n+C n-2) ≤ Z n-1 by omega)
  have back:=congrArg ((10+B n+C n-2)*·) (show Z n-1+1=Z n by unfold Z;omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (10+B n+C n-2) (Z n)] at back
  omega

/-- Eight full packets and the single fractional packet account for every
ordinary point and every third coordinate. -/
theorem rank_of_partial (n : ℕ) (part : Partial n) : IsGenericRank [10,B n,C n] (Z n) := by
  have exactly : M n+8*D n=Z n := by unfold M D Z;omega
  have span:=repeat_third (L:=Z n) (r₀:=M n) (m:=D n) part (full_packet n) 8 exactly.le
  have depth : J n+8*S n=C n := by unfold J S C;omega
  have w : Aug 10 (B n) (C n) (Z n) 0 0 0 := by
    simpa only [depth,exactly,Nat.mul_zero,Nat.zero_add,Nat.sub_self] using span
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by unfold B;omega)
    (by unfold B C;omega) (count n).symm (zero_iff_spans.mp w)

theorem all_ranks (cap : Cap2) (n : ℕ) : IsGenericRank [10,B n,C n] (Z n) :=
  rank_of_partial n (partial_of_cap cap n)

theorem all_class70 (cap : Cap2) (b : ℕ) (lo : 193≤b) (phase : b%120=70) :
    IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b) := by
  let n:=b/120-1
  have tally:=Nat.div_add_mod b 120
  have bShape : B n=b := by dsimp only [B,n];omega
  have cShape : FriedlandTwoFifths.third b=C n := by rw [←bShape];unfold FriedlandTwoFifths.third B C;omega
  have rShape : FriedlandTwoFifths.price b=Z n := by
    unfold FriedlandTwoFifths.price
    rw [cShape,←bShape];exact count n
  rw [cShape,rShape,←bShape]
  exact all_ranks cap n

end FriedlandSeventyMixed

#print axioms FriedlandSeventyMixed.double_cross
#print axioms FriedlandSeventyMixed.full_packet
#print axioms FriedlandSeventyMixed.step
#print axioms FriedlandSeventyMixed.all_class70
