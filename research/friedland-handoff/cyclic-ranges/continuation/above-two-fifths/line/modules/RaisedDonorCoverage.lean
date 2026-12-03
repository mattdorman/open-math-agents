import RaisedDonorCone
import RaisedAnchorSelector

/-! The two independently verified donor mechanisms cover 114 raised-ray sectors. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandTwoFifths FriedlandRaised

/-- Potential of the actual target coincides in sign with the reduced residue table. -/
theorem phase {b : ℕ} (critical : 195 ≤ b) :
    Good b ↔ ¬FriedlandAnchorTable.Negative (b%120) := by
  let s:=b%120
  let m:=b/120
  have rep : 120*m+s=b := Nat.div_add_mod b 120
  have small : s<120 := Nat.mod_lt _ (by decide)
  have n : third b=1032*m+third s := by unfold third;omega
  have mass : affine b=1075*m+affine s := by
    unfold affine
    have residue : s%120=b%120 := Nat.mod_eq_of_lt small
    rw [residue];unfold baseline;omega
  change 25*(third b+1)≤24*predicted b 1+1720 ↔ ¬(24*affine s+1720<25*(third s+1))
  rw [critical_count b critical,mass,n];omega

/-- All sufficiently large critical widths except six explicit residues
attain the dimension count one coordinate above the original line. -/
theorem cofinite_114 (b : ℕ) (large : 6293 ≤ b) (other : ¬FriedlandAnchorTable.Hard (b%120)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  by_cases bad : FriedlandAnchorTable.Negative (b%120)
  · exact FriedlandAnchorTable.cofinite b large ⟨bad,other⟩
  · exact favorable b (by omega) ((phase (by omega : 195≤b)).mpr bad)

/-- All smaller third widths with the same parameter count inherit the result. -/
theorem below_114 (b n : ℕ) (large : 6293 ≤ b) (other : ¬FriedlandAnchorTable.Hard (b%120))
    (width : n≤third b+1) (count : 10*b*n ⌈/⌉ (10+b+n-2)=predicted b 1) :
    IsGenericRank [10,b,n] (predicted b 1) :=
  FriedlandPeriodCore.CriticalHigher.generic_rank_project width (by omega) count (cofinite_114 b large other)

theorem total_classes : ((List.range 120).filter (fun s=>decide (¬FriedlandAnchorTable.Hard s))).length=114 := by decide

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.phase
#print axioms FriedlandRaisedDonors.cofinite_114
#print axioms FriedlandRaisedDonors.below_114
#print axioms FriedlandRaisedDonors.total_classes
