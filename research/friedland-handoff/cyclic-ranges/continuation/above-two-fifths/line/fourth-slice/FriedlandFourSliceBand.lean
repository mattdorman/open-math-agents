import FourthPrefix
import FourthFull199
import FourthFull200

/-! Generic complex tensor rank on the four consecutive third dimensions
starting at the ten-dimensional two-fifths line. -/

namespace FriedlandFourSliceBand

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open FriedlandFourthPackets
open FriedlandFourthLine (At)
open FriedlandFourthDonors (Gap)
open FriedlandFourthDonors.Bridge (Missing)
open FriedlandRaisedResidual (Full)

private theorem full198 (h : ℕ) : Full 198 h := by
  have caps:=FriedlandMixedSplit.two_witnesses
    FriedlandFiniteJ7A1Cap.verified FriedlandFiniteD2J7A1Cap.verified
  exact FriedlandFinitePacking.all_six caps.1 caps.2 FriedlandMixedSplit.all_four
    198 h (by decide) (by decide)

private theorem exceptional (b : ℕ) (critical : 200 ≤ b) (gap : Gap (b%120)) : At b := by
  let e:=b%120-30
  let t:=b/120-2
  have bounds : 30 ≤ b%120 ∧ b%120 ≤ 32 := by unfold Gap at gap; omega
  have er : e<3 := by dsimp only [e]; omega
  have div := Nat.div_add_mod b 120
  have width : b=120*t+270+e := by dsimp only [t,e]; omega
  rw [width]
  apply FriedlandFourthLine.exceptional_of_full t e er
  rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with z|one|two
  · rw [z]; exact full198 _
  · rw [one]; exact FriedlandFourthFull.full199 _
  · rw [two]; exact FriedlandFourthFull.full200 _

private theorem bridge_width (b : ℕ) (miss : Missing b) : At b := by
  let c:=third b+3
  have inputs : Chart b c ∧ intercept b c=200 ∧
      FractionFit (intercept b c) (height b c) (depth b c) (marks b c) := by
    rcases miss with rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨chart,intercept_eq,part⟩:=inputs
  apply rank_of_pieces chart _ (fraction_of_fit part)
  rw [intercept_eq]
  exact FriedlandFourthFull.full200 _

/-- The first critical middle dimension on the fourth slice is 200. -/
theorem critical_domain (b : ℕ) (ordered : 10 ≤ b) :
    third b+3 ≤ 9*(b-1) ↔ 200 ≤ b := by
  rw [FriedlandRaised.critical_iff b 3 ordered]
  omega

/-- Every critical width on the fourth slice attains the dimension-count rank. -/
theorem fourth (b : ℕ) (critical : 200 ≤ b) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  by_cases early : b ≤ 4469
  · exact FriedlandFourthLine.initial b critical early
  by_cases gap : Gap (b%120)
  · exact exceptional b critical gap
  by_cases miss : Missing b
  · exact bridge_width b miss
  exact FriedlandFourthDonors.Bridge.except_four b (by omega) gap miss

/-- The complete band of four consecutive critical third dimensions. -/
theorem band (b c : ℕ) (ordered : 10 ≤ b) (low : third b ≤ c)
    (high : c ≤ third b+3) (critical : c ≤ 9*(b-1)) :
    IsGenericRank [10,b,c] (10*b*c ⌈/⌉ (10+b+c-2)) := by
  by_cases earlier : c ≤ third b+2
  · exact FriedlandThreeSliceBand.band b c ordered low earlier critical
  have last : c=third b+3 := by omega
  rw [last] at critical ⊢
  exact fourth b ((critical_domain b ordered).mp critical)

/-- All middle dimensions on each of the four slices, with the published
unbalanced rank formula below the corresponding critical cutoff. -/
theorem all_widths (b d : ℕ) (level : d ≤ 3) :
    IsGenericRank [10,b,third b+d]
      (if 9*(b-1)<third b+d then min (10*b) (third b+d) else predicted b d) := by
  by_cases out : 9*(b-1)<third b+d
  · rw [if_pos out]
    by_cases small : b ≤ 192
    · exact FriedlandRaisedFinite.small b d small
    · exact FriedlandRaisedFinite.unbalanced b _ (by omega) out
  · rw [if_neg out]
    have ordered : 10 ≤ b := by unfold third at out; omega
    exact band b _ ordered (by omega) (by omega) (by omega)

example : IsGenericRank [10,200,1791] 1792 := fourth 200 (by decide)
example : IsGenericRank [10,12032,103547] 107787 := fourth 12032 (by decide)

end FriedlandFourSliceBand

#print axioms FriedlandFourSliceBand.critical_domain
#print axioms FriedlandFourSliceBand.fourth
#print axioms FriedlandFourSliceBand.band
#print axioms FriedlandFourSliceBand.all_widths
