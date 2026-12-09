import ResidualRoomTransfer
import TransferFull204
import FourthPackets
import Batteries.Tactic.OpenPrivate

/-! The offset-five progression with a single unit of additional dimension slack per period. -/

namespace FriedlandThinSlack

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq
  from FriedlandTwoFifthsPropagation

theorem offset (t : ℕ) : third (120*t+276)+5=1032*t+2447 := by
  unfold third
  omega

private theorem balance :
    FriedlandPeriod120.Balanced 36 (FriedlandPeriod120.rise 36+5) 323 := by decide

theorem count (t : ℕ) :
    FriedlandFourthPackets.count (120*t+276) (1032*t+2447)=1075*t+2473 := by
  have made:=FriedlandPeriod120.price_exact (t+2) 36 (FriedlandPeriod120.rise 36+5) 323
    (by omega) balance
  have width : 120*(t+2)+36=120*t+276 := by omega
  rw [←offset,←width]
  rw [FriedlandPeriod120.rise_eq]
  simpa only [FriedlandFourthPackets.count,Nat.add_assoc,
    show 1075*(t+2)+323=1075*t+2473 by omega] using made

/-- Each period adds only one to the global tangent-space dimension surplus. -/
theorem surplus (t : ℕ) :
    (1075*t+2473)*((120*t+276)+(1032*t+2447)+8)=
      10*(120*t+276)*(1032*t+2447)+(t+43) := by ring

/-- These three necessary constraints for the previous cofinite grid already
exclude every parameter from 529 onward, even if the row counts can be chosen freely. -/
theorem old_grid_limit (t l a f : ℕ) (height : 5*t+3=8*l+f)
    (marks : l*127+a=25*(3*t+2)+127) (tail : 127*(f ⌈/⌉ 11) ≤ 3*t+2) :
    2*t+8*a ≤ 1057 := by
  have cap : f ≤ 11*(f ⌈/⌉ 11) := (ceilDiv_le_iff_le_mul (by decide : 0<11)).mp le_rfl
  omega

/-- The residual construction with all twelve surplus columns in its last block. -/
theorem residual (t : ℕ) (large : 2477 ≤ t) :
    FriedlandRaisedResidual.Partial 204 (5*t+3) (72*t+175) (75*t+177) := by
  let u:=3*t+2
  have built:=FriedlandTransferRoom.of_bounded_loss 12 127 (5*t+3) u (by decide)
    (by decide) (by decide) (by dsimp only [u]; omega) (by dsimp only [u]; omega)
    (by dsimp only [u]; omega)
  simpa only [show 192+12=204 by decide,show 24*u+127=72*t+175 by dsimp only [u]; omega,
    show 25*u+127=75*t+177 by dsimp only [u]; omega] using built

/-- Exact generic complex rank for an infinite progression two slices past the four-slice band. -/
theorem rank (t : ℕ) (large : 2477 ≤ t) :
    IsGenericRank [10,120*t+276,1032*t+2447] (1075*t+2473) := by
  rw [←count t]
  apply FriedlandFourthPackets.assemble (K:=204) (h:=5*t+3) (j:=72*t+175) (m:=75*t+177)
  · constructor <;> omega
  · unfold FriedlandRaisedResidual.B; omega
  · rw [count]; unfold FriedlandRaisedResidual.Z; omega
  · unfold FriedlandRaisedResidual.S; omega
  · unfold FriedlandRaisedResidual.D FriedlandRaisedResidual.Z; omega
  · exact FriedlandTransferFull.stress_packet t (by omega)
  · exact residual t large

private theorem plateau_count (t i : ℕ) (bound : i ≤ 9) :
    FriedlandFourthPackets.count (120*t+276) (1032*t+2438+i)=1075*t+2473 := by
  unfold FriedlandFourthPackets.count
  rw [show 10+(120*t+276)+(1032*t+2438+i)-2=1152*t+2722+i by omega]
  have pos : 0 < 1152*t+2722+i := by omega
  have high : 10*(120*t+276)*(1032*t+2438+i) ≤ (1152*t+2722+i)*(1075*t+2473) := by
    nlinarith only [Nat.mul_le_mul_left (125*t+287) bound, Nat.zero_le t]
  have low : (1152*t+2722+i)*(1075*t+2472) < 10*(120*t+276)*(1032*t+2438+i) := by
    nlinarith only [Nat.zero_le t, Nat.zero_le ((125*t+288)*i)]
  have top := (ceilDiv_le_iff_le_mul pos).2 high
  by_contra different
  have smaller : 10*(120*t+276)*(1032*t+2438+i) ⌈/⌉ (1152*t+2722+i) ≤ 1075*t+2472 := by omega
  exact (not_le_of_gt low) ((ceilDiv_le_iff_le_mul pos).1 smaller)

/-- Projection gives the same generic complex rank for ten consecutive third dimensions. -/
theorem plateau (t i : ℕ) (large : 2477 ≤ t) (bound : i ≤ 9) :
    IsGenericRank [10,120*t+276,1032*t+2438+i] (1075*t+2473) :=
  FriedlandPeriodCore.CriticalHigher.generic_rank_project (by omega) (by omega)
    (plateau_count t i bound) (rank t large)

end FriedlandThinSlack

#print axioms FriedlandThinSlack.offset
#print axioms FriedlandThinSlack.count
#print axioms FriedlandThinSlack.surplus
#print axioms FriedlandThinSlack.old_grid_limit
#print axioms FriedlandThinSlack.residual
#print axioms FriedlandThinSlack.rank
#print axioms FriedlandThinSlack.plateau
