import RaisedTwoWitnesses

/-! The small fourth-surplus correction uses the same pure rectangles.
Every finite cap here has a geometric proof. -/

namespace FriedlandMixedSplit

open FriedlandPeriodCore.CriticalAugmented FriedlandFinitePacking
open private add_cap from RaisedAnalyticFixtures

private theorem commonMarked : Aug 10 240 28 5 0 24 2145 :=
  of_fit (by decide)

private theorem five_one : Cap 4 5 1 := by
  have y : Aug 10 240 76 5 0 74 2145 :=
    add_cap (z:=2150) (p:=5) (q:=0) (β:=24) (β':=50) (by decide) commonMarked
      (of_fit (b:=240) (c:=48) (m:=0) (β:=50) (γ:=2150) (by decide))
  have tail : Aug 10 76 76 0 0 79 681 :=
    FriedlandCyclicRectangle.all_savings 10 76 76 3 3 (by decide) (by decide) (by decide) (by decide)
  exact split_second (a:=10) (b₁:=240) (b₂:=76) (c:=76) (r₁:=5) (r₂:=0)
    (α₁:=0) (α₂:=0) (β:=74) (γ₁:=2145) (γ₂:=681) y tail

private theorem seven_one : Cap 4 7 1 := by
  have y : Aug 10 240 124 5 0 124 2145 :=
    add_cap (z:=2150) (p:=5) (q:=0) (β:=24) (β':=100) (by decide) commonMarked
      (of_fit (b:=240) (c:=96) (m:=0) (β:=100) (γ:=2150) (by decide))
  have tail : Aug 10 124 124 0 0 129 1111 :=
    FriedlandCyclicRectangle.all_savings 10 124 124 5 5 (by decide) (by decide) (by decide) (by decide)
  exact split_second (a:=10) (b₁:=240) (b₂:=124) (c:=124) (r₁:=5) (r₂:=0)
    (α₁:=0) (α₂:=0) (β:=124) (γ₁:=2145) (γ₂:=1111) y tail

private theorem seven_two : Cap 4 7 2 := by
  have y : Aug 10 212 76 6 0 73 1893 :=
    add_cap (z:=1899) (p:=5) (q:=1) (β:=24) (β':=49) (by decide)
      (of_fit (b:=212) (c:=28) (m:=5) (β:=24) (γ:=1894) (by decide))
      (of_fit (b:=212) (c:=48) (m:=1) (β:=49) (γ:=1898) (by decide))
  have tail : Aug 10 152 76 0 0 79 1362 :=
    FriedlandCyclicRectangle.all_savings 10 152 76 6 3 (by decide) (by decide) (by decide) (by decide)
  exact split_second (a:=10) (b₁:=212) (b₂:=152) (c:=76) (r₁:=6) (r₂:=0)
    (α₁:=0) (α₂:=0) (β:=73) (γ₁:=1893) (γ₂:=1362) y tail

private theorem table : ∀ j a : Fin 8, Odd j.val → 1≤a.val → a.val≤j.val →
    Easy 4 j.val a.val ∨ (j.val=5 ∧ a.val=1) ∨ (j.val=7 ∧ (a.val=1 ∨ a.val=2 ∨ a.val=4)) := by decide

theorem all_four (j a : ℕ) (odd : Odd j) (pos : 1≤a) (within : a≤j) (bound : j≤7) :
    Cap 4 j a := by
  rcases table ⟨j,by omega⟩ ⟨a,by omega⟩ odd pos within with easy|⟨jj,aa⟩|⟨jj,aa|aa|aa⟩
  · exact cap_of_easy easy
  · change j=5 at jj;change a=1 at aa;simpa only [jj,aa] using five_one
  · change j=7 at jj;change a=1 at aa;simpa only [jj,aa] using seven_one
  · change j=7 at jj;change a=2 at aa;simpa only [jj,aa] using seven_two
  · change j=7 at jj;change a=4 at aa;subst j;subst a
    exact add_cap (z:=3261) (by decide) seven_two seven_two

end FriedlandMixedSplit

#print axioms FriedlandMixedSplit.all_four
