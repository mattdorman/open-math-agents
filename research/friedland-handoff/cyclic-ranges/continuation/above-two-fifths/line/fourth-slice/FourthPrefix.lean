import FourthPackets
import FourthExceptionalResidual
import FourthDonorBridge

/-! The initial interval of the fourth slice and the three phases needing a different residual block. -/

namespace FriedlandFourthLine

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open FriedlandFourthPackets
open FriedlandRaisedResidual (Full)
open FriedlandFourthDonors (Gap)
open private FriedlandFourthFraction.charge from FourthExceptionalResidual

abbrev At (b : ℕ) := IsGenericRank [10,b,third b+3] (predicted b 3)

/-- The old cap bound is exceeded by one, two or three units on these
progressions, independently of the number of periods. -/
theorem exceptional_budget (t e : ℕ) (small : e < 3) :
    let b := 120*t+270+e
    25*FriedlandRaisedTwo.J b 3 = 24*FriedlandRaisedTwo.M b 3+121+e := by
  intro b
  have price : FriedlandRaisedTwo.R b 3 = 1075*t+2419+9*e :=
    FriedlandFourthFraction.charge e t small
  have j : FriedlandRaisedTwo.J b 3=72*t+169+e := by
    unfold FriedlandRaisedTwo.J FriedlandRaisedTwo.C FriedlandRaisedTwo.S third
    dsimp only [b]; interval_cases e <;> omega
  have m : FriedlandRaisedTwo.M b 3=75*t+171+e := by
    unfold FriedlandRaisedTwo.M FriedlandRaisedTwo.D
    rw [price]; dsimp only [b]; omega
  rw [j, m]; omega

/-- On each exceptional phase only a single full-packet assertion remains.
The residual block is supplied by a middle-axis split. -/
theorem exceptional_of_full (t e : ℕ) (small : e < 3)
    (full : Full (198+e) (5*t+3)) : At (120*t+270+e) := by
  have charge := FriedlandFourthFraction.charge e t small
  apply assemble (K:=198+e) (h:=5*t+3) (j:=72*t+169+e) (m:=75*t+171+e)
  · unfold third; constructor <;> omega
  · unfold FriedlandRaisedResidual.B; omega
  · change 215*(5*t+3)+9*(198+e)-8 = FriedlandRaisedTwo.R (120*t+270+e) 3
    rw [charge]; omega
  · unfold FriedlandRaisedResidual.S third
    interval_cases e <;> omega
  · unfold FriedlandRaisedResidual.D FriedlandRaisedResidual.Z; omega
  · exact full
  · exact FriedlandFourthFraction.packet e t small

private abbrev SmallFit (b : ℕ) : Prop :=
  let c := third b+3
  Admitted b c ∨ (Gap (b%120) ∧ Chart b c ∧ StrideFit (intercept b c) (height b c))

local instance (h a b c r s d e : ℕ) :
    Decidable (CriticalRationalPackets.Fits h a b c r s d e) := by
  unfold CriticalRationalPackets.Fits
  infer_instance

set_option maxRecDepth 65000 in
set_option maxHeartbeats 18000000 in
private theorem initial_cells : ∀ i : Fin 4270, SmallFit (200+i.val) := by decide +kernel

/-- The fourth slice attains the count across the entire initial critical interval,
including the first width that was outside the earlier contiguous result. -/
theorem initial (b : ℕ) (low : 200 ≤ b) (high : b ≤ 4469) : At b := by
  have cell := initial_cells ⟨b-200, by omega⟩
  change SmallFit (200+(b-200)) at cell
  rw [show 200+(b-200)=b by omega] at cell
  rcases cell with ordinary | ⟨hard,chart,stride⟩
  · exact rank_of_admitted ordinary
  · have range : 30 ≤ b%120 ∧ b%120 ≤ 32 := by
      unfold Gap at hard; omega
    exact rank_of_pieces chart (full_of_stride stride) (FriedlandFourthFraction.exceptional b low range)

example : IsGenericRank [10,583,5085] 5223 := initial 583 (by decide) (by decide)

end FriedlandFourthLine

#print axioms FriedlandFourthLine.exceptional_of_full
#print axioms FriedlandFourthLine.exceptional_budget
#print axioms FriedlandFourthLine.initial
