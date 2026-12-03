import FriedlandSeventyMixed
import Batteries.Tactic.OpenPrivate

/-! The class-71 two-period recurrence and shared high-normal geometry. -/

namespace FriedlandSeventyOneMixed

set_option maxRecDepth 12000

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open private FriedlandThirdCutStride.starter from FriedlandTwoFifthsPropagation
open private FriedlandSeventyMixed.double_middle_tile from FriedlandSeventyMixed

abbrev B (n : ℕ) := 120*n+191
abbrev C (n : ℕ) := 1032*n+1711
abbrev Z (n : ℕ) := 1075*n+1711
abbrev J (n : ℕ) := 72*n+119
abbrev M (n : ℕ) := 75*n+119
abbrev Partial (n : ℕ) := Aug 10 (B n) (J n) (M n) 0 0 (Z n-M n)
abbrev Cap := Aug 10 240 191 149 0 45 2001

private theorem scalar_packet (j : ℕ) (bound : j ≤ 1711) :
    Aug 10 191 j j 0 0 (1711-j) := by
  have empty : Aug 10 191 0 0 0 0 (1711-0) := swap_last_two (empty_middle 10 191 0 0 (1711-0) 0)
  have one : Aug 10 191 1 1 0 0 (1711-1) := third_leaf (by decide)
  have done:=repeat_third (L:=1711) (r₀:=0) (m:=1) empty one j (by simpa only [Nat.mul_one,Nat.zero_add] using bound)
  simpa only [Nat.zero_add,Nat.mul_one,Nat.mul_zero] using done

/-- One crossed ordinary point pays the six-coordinate deficit in the
two-period interaction. -/
private theorem left_seed : Aug 10 191 144 1 0 149 1710 := by
  have pure : Aug 10 191 143 0 0 149 1711 :=
    FriedlandCyclicRectangle.pure_rectangle 10 191 143 8 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact split_third (a:=10) (b:=191) (r₁:=1) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=0) (β₂:=149) (γ:=1710) (scalar_packet 1 (by decide)) pure

private theorem neutral : Aug 10 24 144 0 0 150 215 := by
  have square : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  exact FriedlandMidpointGluing.cross (a:=10) (b₀:=24) (c₀:=24) (r₀:=25) (e₀:=190) square 1 6

/-- The crossed part at any normal height, common to the remaining phases. -/
theorem cross_at_height (h : ℕ) :
    Aug 10 (24*h+191) 144 1 0 149 (215*h+1710) := by
  have all:=repeat_middle (L:=150) (r₀:=1) (m:=0) left_seed neutral h (by simp)
  simpa only [Nat.mul_zero,Nat.add_zero,show 191+h*24=24*h+191 by omega,
              show 1710+h*215=215*h+1710 by omega] using all

/-- A cap may be extended by any number of neutral 72-coordinate blocks. -/
theorem right_tiles (cap : Cap) (k : ℕ) :
    Aug 10 240 (191+k*72) 149 0 (45+k*75) 2001 := by
  have all:=repeat_third (L:=2150) (r₀:=149) (m:=0) cap FriedlandSeventyMixed.double_middle_tile k (by simp)
  simpa only [Nat.mul_zero,Nat.add_zero] using all

/-- Two periods with an arbitrary residual third width and ordinary count.
It is enough to supply the right cap at its final third dimension. -/
theorem mixed_step (h J M : ℕ) (money : M+1 ≤ 215*h+1711)
    (old : Aug 10 (24*h+191) J M 0 0 (215*h+1711-M))
    (right : Aug 10 240 (J+144) 149 0 (M+1) 2001) :
    Aug 10 (24*(h+10)+191) (J+144) (M+150) 0 0 (215*(h+10)+1711-(M+150)) := by
  have side : Aug 10 (24*h+191) 144 1 0 149 (215*h+1711-1) := by
    simpa only [show 215*h+1711-1=215*h+1710 by omega] using cross_at_height h
  have grow:=repeat_third (L:=215*h+1711) (r₀:=M) (m:=1) old side 1
    (by simpa only [Nat.one_mul] using money)
  have left : Aug 10 (24*h+191) (J+144) (M+1) 0 149 (215*h+1711-(M+1)) := by
    simpa only [Nat.one_mul,Nat.zero_add] using grow
  have all:=split_second (r₁:=M+1) (r₂:=149) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=215*h+1711-(M+1)) (γ₂:=2001) (by simpa only [Nat.zero_add] using left)
                                          (by simpa only [Nat.zero_add] using right)
  simpa only [show 24*h+191+240=24*(h+10)+191 by omega,
              show M+1+149=M+150 by omega,Nat.zero_add,
              show 215*h+1711-(M+1)+2001=215*(h+10)+1711-(M+150) by omega] using all

/-- The original full-height stride iterates in steps of eight. -/
theorem strides (e : ℕ) : FriedlandStride.Packet 8 24 191 e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases base : e<8
    · have seed:=FriedlandThirdCutStride.starter 8 24 191 (e+1) (by decide) (by decide)
        (by decide) (by omega) (by omega) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel] using seed
    · have prior:=ih (e-8) (by omega)
      have advanced:=FriedlandThirdCutStride.packet_step 8 24 191 (e-8) (by decide) (by decide)
        (by decide) (by decide) (by decide) (FriedlandCyclicRectangle.unrestricted_square 8 191 (by decide)) prior
      simpa only [Nat.sub_add_cancel (show 8≤e by omega)] using advanced

/-- A full packet for every normal height on b=24h+191. -/
theorem full_packet_h (h : ℕ) :
    Aug 10 (24*h+191) (24*h+199) (25*h+199) 0 0 (215*h+1711-(25*h+199)) := by
  by_cases zero : h=0
  · subst h;exact scalar_packet 199 (by decide)
  have all:=strides (h-1)
  unfold FriedlandStride.Packet at all
  dsimp only at all
  have pos : 1≤h := by omega
  rw [Nat.sub_add_cancel pos] at all
  have b : 191+h*24=24*h+191 := by omega
  have right : 24*h+191+8=24*h+199 := by omega
  have marks : 24*h+199+(h-1)+1=25*h+199 := by omega
  have total : (8+1)*191-8+h*((8+1)*24-1)=215*h+1711 := by omega
  rwa [b,right,marks,total] at all

theorem starts : Partial 0 ∧ Partial 1 := by
  constructor
  · exact scalar_packet 119 (by decide)
  · exact FriedlandMarkedPackets.partial_marked_packet 5 10 311 3 194
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem partial_of_cap (cap : Cap) (n : ℕ) : Partial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n=0 ∨ n=1 ∨ 2≤n by omega) with z|o|hi
    · subst n;exact starts.1
    · subst n;exact starts.2
    · let k:=n-2
      have prev:=ih k (by dsimp only [k];omega)
      have rh:=right_tiles cap (k+1)
      have rb : 191+(k+1)*72=J k+144 := by unfold J;omega
      have rm : 45+(k+1)*75=M k+1 := by unfold M;omega
      rw [rb,rm] at rh
      have right : Aug 10 240 (J k+144) 149 0 (M k+1) 2001 := rh
      have old : Aug 10 (24*(5*k)+191) (J k) (M k) 0 0 (215*(5*k)+1711-M k) := by
        simpa only [Partial,B,Z,show 24*(5*k)=120*k by ring,show 215*(5*k)=1075*k by ring] using prev
      have up:=mixed_step (5*k) (J k) (M k) (by unfold M;omega) old right
      change Aug 10 (B n) (J n) (M n) 0 0 (Z n-M n)
      have back : k+2=n := Nat.sub_add_cancel hi
      convert up using 1 <;> dsimp only [B,J,M,Z] <;> omega

theorem count (n : ℕ) : 10*B n*C n ⌈/⌉ (10+B n+C n-2)=Z n := by
  have exactVolume : 10*B n*C n+2*n=Z n*(10+B n+C n-2) := by
    rw [show 10+B n+C n-2=1152*n+1910 by unfold B C;omega]
    unfold B C Z;ring
  have pos : 0<10+B n+C n-2 := by unfold B C;omega
  have tight : 2*n<10+B n+C n-2 := by unfold B C;omega
  apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr (by rw [Nat.mul_comm (10+B n+C n-2)];omega))
  by_contra! low
  have cost:=(ceilDiv_le_iff_le_mul pos).mp (show 10*B n*C n ⌈/⌉ (10+B n+C n-2) ≤ Z n-1 by omega)
  have back:=congrArg ((10+B n+C n-2)*·) (show Z n-1+1=Z n by unfold Z;omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (10+B n+C n-2) (Z n)] at back
  omega

/-- The same full-packet assembly may be used by every affine phase. -/
theorem packet_join (h j m : ℕ) (fraction : Aug 10 (24*h+191) j m 0 0 (215*h+1711-m))
    (marks : m+8*(25*h+199)=215*h+1711) :
    Aug 10 (24*h+191) (j+8*(24*h+199)) (215*h+1711) 0 0 0 := by
  have span:=repeat_third (L:=215*h+1711) (r₀:=m) (m:=25*h+199) fraction (full_packet_h h) 8 marks.le
  simpa only [marks,Nat.mul_zero,Nat.zero_add,Nat.sub_self] using span

theorem complete (cap : Cap) (n : ℕ) : Aug 10 (B n) (C n) (Z n) 0 0 0 := by
  have frac:=partial_of_cap cap n
  have stepB : 24*(5*n)+191=B n := by unfold B;omega
  have total : 215*(5*n)+1711=Z n := by unfold Z;omega
  have frac' : Aug 10 (24*(5*n)+191) (J n) (M n) 0 0 (215*(5*n)+1711-M n) := by
    rwa [stepB,total]
  have marks : M n+8*(25*(5*n)+199)=215*(5*n)+1711 := by unfold M;omega
  have span:=packet_join (5*n) (J n) (M n) frac' marks
  rwa [stepB,total,show J n+8*(24*(5*n)+199)=C n by unfold J C;omega] at span

theorem all_ranks (cap : Cap) (n : ℕ) : IsGenericRank [10,B n,C n] (Z n) :=
  CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by unfold B;omega)
    (by unfold B C;omega) (count n).symm (zero_iff_spans.mp (complete cap n))

theorem all_class71 (cap : Cap) (b : ℕ) (critical : 193≤b) (phase : b%120=71) :
    IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b) := by
  let n:=b/120-1
  have tally:=Nat.div_add_mod b 120
  have bshape : B n=b := by dsimp only [B,n];omega
  have cshape : FriedlandTwoFifths.third b=C n := by rw [←bshape];unfold FriedlandTwoFifths.third B C;omega
  have rshape : FriedlandTwoFifths.price b=Z n := by
    unfold FriedlandTwoFifths.price
    rw [cshape,←bshape];exact count n
  rw [cshape,rshape,←bshape]
  exact all_ranks cap n

end FriedlandSeventyOneMixed

#print axioms FriedlandSeventyOneMixed.full_packet_h
#print axioms FriedlandSeventyOneMixed.mixed_step
#print axioms FriedlandSeventyOneMixed.partial_of_cap
#print axioms FriedlandSeventyOneMixed.all_class71
