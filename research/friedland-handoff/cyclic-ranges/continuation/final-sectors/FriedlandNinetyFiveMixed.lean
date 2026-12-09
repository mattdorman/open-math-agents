import FriedlandSeventyOneMixed

/-! The mixed-partial-packet progression for middle width 95 modulo 120. -/

namespace FriedlandNinetyFiveMixed

set_option maxRecDepth 12000

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap

abbrev B (n : ℕ) := 120*n+215
abbrev C (n : ℕ) := 1032*n+1917
abbrev Z (n : ℕ) := 1075*n+1926
abbrev H (n : ℕ) := 5*n+1
abbrev S (n : ℕ) := 120*n+223
abbrev D (n : ℕ) := 125*n+224
abbrev J (n : ℕ) := 72*n+133
abbrev M (n : ℕ) := 75*n+134
abbrev Partial (n : ℕ) := Aug 10 (B n) (J n) (M n) 0 0 (Z n-M n)
abbrev SharedCap := Aug 10 240 191 149 0 45 2001

/-- Append a pure fourteen-slice rectangle to the shared class-71 cap
and any number of complete neutral right tiles. -/
theorem extended_right (cap : SharedCap) (k : ℕ) :
    Aug 10 240 ((191+k*72)+14) 149 0 ((45+k*75)+15) 2001 := by
  have tile : Aug 10 240 14 0 0 15 2150 :=
    FriedlandCyclicRectangle.pure_rectangle 10 240 14 10 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact split_third (a:=10) (b:=240) (r₁:=149) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=45+k*75) (β₂:=15) (γ:=2001) (FriedlandSeventyOneMixed.right_tiles cap k) tile

/-- The height-one and height-six starting packets are ordinary published geometry. -/
theorem starts : Partial 0 ∧ Partial 1 := by
  constructor
  · exact CriticalShiftedOneNormal.one_normal_aug (a:=10) (b:=215) (c:=133) (w:=1926)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact FriedlandMarkedPackets.partial_marked_packet 6 10 335 4 209
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step (cap : SharedCap) (n : ℕ) (prior : Partial n) : Partial (n+2) := by
  have b : 24*H n+191=B n := by unfold B H;omega
  have z : 215*H n+1711=Z n := by unfold Z H;omega
  have ry:=extended_right cap (n+1)
  have rd : 191+(n+1)*72+14=J n+144 := by unfold J;omega
  have rm : 45+(n+1)*75+15=M n+1 := by unfold M;omega
  rw [rd,rm] at ry
  have prior' : Aug 10 (24*H n+191) (J n) (M n) 0 0 (215*H n+1711-M n) := by
    rwa [b,z]
  have next:=FriedlandSeventyOneMixed.mixed_step (H n) (J n) (M n)
    (by unfold M H;omega) prior' ry
  have B' : 24*(H n+10)+191=B (n+2) := by unfold H B;omega
  have Z' : 215*(H n+10)+1711=Z (n+2) := by unfold H Z;omega
  have J' : J n+144=J (n+2) := by unfold J;omega
  have M' : M n+150=M (n+2) := by unfold M;omega
  simpa only [Partial,B',Z',J',M'] using next

theorem partial_of_cap (cap : SharedCap) (n : ℕ) : Partial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n=0 ∨ n=1 ∨ 2≤n by omega) with z|o|hi
    · subst n;exact starts.1
    · subst n;exact starts.2
    · simpa only [Nat.sub_add_cancel hi] using step cap (n-2) (ih (n-2) (by omega))

theorem count (n : ℕ) : 10*B n*C n ⌈/⌉ (10+B n+C n-2)=Z n := by
  have exactVolume : 10*B n*C n+(52*n+90)=Z n*(10+B n+C n-2) := by
    rw [show 10+B n+C n-2=1152*n+2140 by unfold B C;omega]
    unfold B C Z;ring
  have pos : 0<10+B n+C n-2 := by unfold B C;omega
  have tight : 52*n+90<10+B n+C n-2 := by unfold B C;omega
  apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr (by rw [Nat.mul_comm (10+B n+C n-2)];omega))
  by_contra! low
  have cost:=(ceilDiv_le_iff_le_mul pos).mp (show 10*B n*C n ⌈/⌉ (10+B n+C n-2) ≤ Z n-1 by omega)
  have back:=congrArg ((10+B n+C n-2)*·) (show Z n-1+1=Z n by unfold Z;omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (10+B n+C n-2) (Z n)] at back
  omega

theorem top_room (cap : SharedCap) (n : ℕ) : Aug 10 (B n) (C n) (Z n) 0 0 0 := by
  have b : 24*H n+191=B n := by unfold B H;omega
  have z : 215*H n+1711=Z n := by unfold Z H;omega
  have p : Aug 10 (24*H n+191) (J n) (M n) 0 0 (215*H n+1711-M n) := by
    rw [b,z];exact partial_of_cap cap n
  have result:=FriedlandSeventyOneMixed.packet_join (H n) (J n) (M n) p
    (by unfold M H;omega)
  rwa [b,z,show J n+8*(24*H n+199)=C n by unfold J H C;omega] at result

theorem all_ranks (cap : SharedCap) (n : ℕ) : IsGenericRank [10,B n,C n] (Z n) :=
  CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by unfold B;omega)
    (by unfold B C;omega) (count n).symm (zero_iff_spans.mp (top_room cap n))

theorem all_class95 (cap : SharedCap) (b : ℕ) (lo : 193≤b) (phase : b%120=95) :
    IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b) := by
  let n:=b/120-1
  have div:=Nat.div_add_mod b 120
  have sides : B n=b := by dsimp only [B,n];omega
  have slices : FriedlandTwoFifths.third b=C n := by rw [←sides];unfold FriedlandTwoFifths.third B C;omega
  have price : FriedlandTwoFifths.price b=Z n := by
    unfold FriedlandTwoFifths.price
    rw [slices,←sides];exact count n
  rw [slices,price,←sides]
  exact all_ranks cap n

end FriedlandNinetyFiveMixed

#print axioms FriedlandNinetyFiveMixed.extended_right
#print axioms FriedlandNinetyFiveMixed.step
#print axioms FriedlandNinetyFiveMixed.top_room
#print axioms FriedlandNinetyFiveMixed.all_class95
