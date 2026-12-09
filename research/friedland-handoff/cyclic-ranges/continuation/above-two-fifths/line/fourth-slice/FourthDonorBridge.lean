import FourthDonor117

/-! Finite witnesses at the two latest starts for positive-donor fourth-line ranks. -/

namespace FriedlandFourthDonors.Bridge

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open FriedlandSecondAnchors (Seed)

/-- Individual middle widths left by the positive-donor bridge. -/
abbrev Missing (b : ℕ) : Prop := b=4544 ∨ b=4664 ∨ b=5504 ∨ b=5624

private def candidates : ℕ → List Seed
  | 3824 => [(409,0,0), (1467,0,1), (1948,0,2)]
  | 3944 => [(409,0,0), (986,0,1), (2549,0,2)]
  | 4064 => [(505,0,1), (505,0,1), (505,0,1), (2549,0,2)]
  | 4183 => [(505,0,1), (529,0,0), (3149,0,2)]
  | 4184 => [(505,0,1), (505,0,1), (505,0,1), (2669,0,2)]
  | 4303 => [(625,0,1), (529,0,0), (3149,0,2)]
  | 4304 => [(505,0,1), (505,0,1), (505,0,1), (2789,0,2)]
  | 4423 => [(625,0,1), (529,0,0), (3269,0,2)]
  | 4424 => [(1106,0,1), (1106,0,1), (1106,0,1), (1106,0,1)]
  | 4543 => [(625,0,1), (529,0,0), (3389,0,2)]
  | 4663 => [(625,0,1), (529,0,0), (3509,0,2)]
  | 4783 => [(625,0,1), (529,0,0), (3629,0,2)]
  | 4784 => [(529,0,0), (1827,0,1), (2428,0,2)]
  | 4903 => [(529,0,0), (2187,0,1), (2187,0,1)]
  | 4904 => [(529,0,0), (1226,0,1), (3149,0,2)]
  | 5023 => [(745,0,1), (529,0,0), (3749,0,2)]
  | 5024 => [(529,0,0), (1226,0,1), (3269,0,2)]
  | 5143 => [(745,0,1), (649,0,0), (3749,0,2)]
  | 5144 => [(529,0,0), (1947,0,1), (2668,0,2)]
  | 5263 => [(745,0,1), (649,0,0), (3869,0,2)]
  | 5264 => [(529,0,0), (1346,0,1), (3389,0,2)]
  | 5383 => [(745,0,1), (649,0,0), (3989,0,2)]
  | 5384 => [(529,0,0), (1346,0,1), (3509,0,2)]
  | 5503 => [(745,0,1), (649,0,0), (4109,0,2)]
  | 5623 => [(745,0,1), (649,0,0), (4229,0,2)]
  | 5743 => [(745,0,1), (649,0,0), (4349,0,2)]
  | 5744 => [(529,0,0), (1466,0,1), (3749,0,2)]
  | 5863 => [(865,0,1), (649,0,0), (4349,0,2)]
  | 5864 => [(649,0,0), (1466,0,1), (3749,0,2)]
  | 5984 => [(649,0,0), (1466,0,1), (3869,0,2)]
  | 6104 => [(649,0,0), (1466,0,1), (3989,0,2)]
  | 6224 => [(649,0,0), (1586,0,1), (3989,0,2)]
  | 6344 => [(649,0,0), (1586,0,1), (4109,0,2)]
  | 6464 => [(649,0,0), (1586,0,1), (4229,0,2)]
  | 6584 => [(649,0,0), (2547,0,1), (3388,0,2)]
  | _ => []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ m : Fin 55,
    (34 ≤ m.val → m.val<49 → SeedOK (120*m.val+103) 0 (candidates (120*m.val+103))) ∧
    (31 ≤ m.val → ¬Missing (120*m.val+104) →
      SeedOK (120*m.val+104) 0 (candidates (120*m.val+104))) := by decide +kernel

private theorem fixed (b : ℕ) (h : SeedOK b 0 (candidates b)) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  simpa only [Nat.mul_zero,Nat.add_zero] using of_seed b 0 0 (candidates b) h

private theorem earlier : ∀ s : Fin 120, ¬Gap s.val → s.val≠103 → s.val≠104 → startPeriod s.val ≤ 11 := by
  decide +kernel

/-- Every positive-donor residue except the last two can use eleven full periods. -/
theorem other_classes (b : ℕ) (high : 1320 ≤ b) (included : ¬Gap (b%120))
    (h₁ : b%120≠103) (h₂ : b%120≠104) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  have small := Nat.mod_lt b (by decide : 0<120)
  have start:=earlier ⟨b%120,small⟩ included h₁ h₂
  change startPeriod (b%120) ≤ 11 at start
  apply from_own_threshold b included
  omega

/-- At residue 103 the positive-donor proof starts at the physical width 4183. -/
theorem class_103 (b : ℕ) (phase : b%120=103) (high : 4183 ≤ b) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  by_cases old : 49 ≤ b/120
  · apply from_own_threshold b (by unfold Gap;omega)
    rw [phase]
    exact old
  have eq:=Nat.div_add_mod b 120
  rw [phase] at eq
  have checkedCell:=(checked ⟨b/120,by omega⟩).1 (show 34 ≤ b/120 by omega) (show b/120<49 by omega)
  change SeedOK (120*(b/120)+103) 0 (candidates (120*(b/120)+103)) at checkedCell
  rw [eq] at checkedCell
  exact fixed b checkedCell

/-- At residue 104 the bridge starts at 3824 and requires four exceptions. -/
theorem class_104_bridge (b : ℕ) (phase : b%120=104) (high : 3824 ≤ b) (included : ¬Missing b) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  by_cases old : 55 ≤ b/120
  · apply from_own_threshold b (by unfold Gap;omega)
    rw [phase]
    exact old
  have eq:=Nat.div_add_mod b 120
  rw [phase] at eq
  have checkedCell:=(checked ⟨b/120,by omega⟩).2 (show 31 ≤ b/120 by omega) (by simpa only [eq] using included)
  change SeedOK (120*(b/120)+104) 0 (candidates (120*(b/120)+104)) at checkedCell
  rw [eq] at checkedCell
  exact fixed b checkedCell

/-- Every width on residue 104 from 5744 onwards attains the predicted rank. -/
theorem class_104 (b : ℕ) (phase : b%120=104) (high : 5744 ≤ b) :
    IsGenericRank [10,b,third b+3] (predicted b 3) :=
  class_104_bridge b phase (by omega) (by unfold Missing;omega)

/-- Four explicit finite checks suffice above 4183 for all 117 selected residues. -/
theorem except_four (b : ℕ) (high : 4183 ≤ b) (included : ¬Gap (b%120)) (fine : ¬Missing b) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  by_cases h₁ : b%120=103
  · exact class_103 b h₁ high
  by_cases h₂ : b%120=104
  · exact class_104_bridge b h₂ (by omega) fine
  exact other_classes b (by omega) included h₁ h₂

/-- Improved uniform cofinite cutoff from the explicit finite donor bridge. -/
theorem cofinite_117 (b : ℕ) (high : 5625 ≤ b) (included : ¬Gap (b%120)) :
    IsGenericRank [10,b,third b+3] (predicted b 3) :=
  except_four b (by omega) included (by unfold Missing;omega)

end FriedlandFourthDonors.Bridge

#print axioms FriedlandFourthDonors.Bridge.class_103
#print axioms FriedlandFourthDonors.Bridge.class_104_bridge
#print axioms FriedlandFourthDonors.Bridge.except_four
#print axioms FriedlandFourthDonors.Bridge.cofinite_117
