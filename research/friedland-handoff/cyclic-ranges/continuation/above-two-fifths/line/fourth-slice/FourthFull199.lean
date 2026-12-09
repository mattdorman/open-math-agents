import FriedlandThreeSliceBand

/-! Full marked packets at intercept 199. -/

namespace FriedlandFourthFull

open FriedlandRaisedFull (Full)
open private FriedlandFinitePacking.Found FriedlandFinitePacking.use_found from RaisedFlexibleFull

private theorem large199 (h : ℕ) (large : 1863 ≤ h) : Full 199 h := by
  let m := 181*h/207
  let A := 181*h%207
  let f := 7*h-8*m
  let l := 25*f+1-A
  have split := Nat.div_add_mod (181*h) 207
  change 207*m+A=181*h at split
  have am : A < 207 := Nat.mod_lt _ (by decide)
  exact FriedlandRaisedFull.grid h 7 f l A (by decide) (by decide) (by dsimp only [f]; omega)
    (by dsimp only [l,f]; omega) (by dsimp only [l,f]; omega) (by omega)
    (by dsimp only [l,f]; omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem finite199 : ∀ h : Fin 1863, 172<h.val → FriedlandFinitePacking.Found 7 h.val :=
  by decide +kernel

/-- Every height at intercept 199 is covered by the published unit caps and the unit grid. -/
theorem full199 (h : ℕ) : Full 199 h := by
  by_cases small : h ≤ 172
  · exact FriedlandRaisedFull.short_stride 199 h (by decide) (by decide) small
  by_cases large : 1863 ≤ h
  · exact large199 h large
  have caps := FriedlandMixedSplit.two_witnesses
    FriedlandFiniteJ7A1Cap.verified FriedlandFiniteD2J7A1Cap.verified
  exact FriedlandFinitePacking.use_found (k:=7) (by decide) caps.1 caps.2 FriedlandMixedSplit.all_four
    (finite199 ⟨h,by omega⟩ (by change 172<h; omega))

end FriedlandFourthFull

#print axioms FriedlandFourthFull.full199
