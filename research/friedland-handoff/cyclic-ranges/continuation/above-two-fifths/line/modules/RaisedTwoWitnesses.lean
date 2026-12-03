import RaisedAnalyticFixtures

/-! Two further exact mixed caps by splitting off a pure middle component before
splitting third coordinates. This reduces the two finite lists to one binary
witness apiece. -/

namespace FriedlandMixedSplit

open FriedlandPeriodCore.CriticalAugmented FriedlandFinitePacking
open private add_cap from RaisedAnalyticFixtures

private theorem one7_two : Cap 1 7 2 := by
  have y : Aug 10 238 123 5 0 123 2127 :=
    add_cap (z:=2132) (p:=4) (q:=1) (β:=24) (β':=99) (by decide)
      (of_fit (b:=238) (c:=27) (m:=4) (β:=24) (γ:=2128) (by decide))
      (of_fit (b:=238) (c:=96) (m:=1) (β:=99) (γ:=2131) (by decide))
  have pure : Aug 10 123 123 0 0 128 1102 :=
    FriedlandCyclicRectangle.all_savings 10 123 123 5 5 (by decide) (by decide) (by decide) (by decide)
  exact split_second (a:=10) (b₁:=238) (b₂:=123) (c:=123)
    (r₁:=5) (r₂:=0) (α₁:=0) (α₂:=0) (β:=123) (γ₁:=2127) (γ₂:=1102) y pure

private theorem one7_four : Cap 1 7 4 := by
  have y : Aug 10 207 77 9 0 71 1845 :=
    add_cap (z:=1854) (p:=0) (q:=9) (β:=24) (β':=47) (by decide)
      (of_fit (b:=207) (c:=23) (m:=0) (β:=24) (γ:=1854) (by decide))
      (of_fit (b:=207) (c:=54) (m:=9) (β:=47) (γ:=1845) (by decide))
  have pure : Aug 10 154 77 0 0 80 1380 :=
    FriedlandCyclicRectangle.all_savings 10 154 77 6 3 (by decide) (by decide) (by decide) (by decide)
  exact split_second (a:=10) (b₁:=207) (b₂:=154) (c:=77)
    (r₁:=9) (r₂:=0) (α₁:=0) (α₂:=0) (β:=71) (γ₁:=1845) (γ₂:=1380) y pure

/-- Forty-four exact cap statements follow from two finite binary witnesses. -/
theorem two_witnesses (one : Cap 1 7 1) (two : Cap 2 7 1) :
    (∀ j a : ℕ, 1≤a → a≤j → j≤7 → Cap 1 j a) ∧
    (∀ j a : ℕ, Odd j → 1≤a → a≤j → j≤7 → Cap 2 j a) :=
  ⟨all_one one one7_two one7_four,all_two two⟩

end FriedlandMixedSplit

#print axioms FriedlandMixedSplit.two_witnesses
