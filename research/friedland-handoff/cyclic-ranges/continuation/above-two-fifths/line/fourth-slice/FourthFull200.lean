import FourthEightPacking
import FourthEightSquare

/-! Full marked packets at intercept 200. -/

namespace FriedlandFourthFull

open FriedlandEightPacking (Square)

/-- Paired surplus-four squares supply every even saving. Beyond the eight small
cyclic squares, a labelled incidence design supplies every odd saving. -/
theorem square_eight (g : ℕ) : Square g := by
  by_cases short : g≤8
  · exact FriedlandEightPacking.small_square g short
  by_cases even : g%2=0
  · exact FriedlandEightPacking.even_square g (Nat.even_iff.mpr even)
  exact FriedlandFourthSquare.odd_square g (by omega) (by omega)

/-- At every height the complete marked packet at intercept 200 attains its budget. -/
theorem full200 (h : ℕ) : FriedlandRaisedFull.Full 200 h := by
  by_cases small : h≤172
  · exact FriedlandRaisedFull.short_stride 200 h (by decide) (by decide) small
  exact FriedlandEightPacking.of_squares h (by omega) (square_eight _) (square_eight _)

end FriedlandFourthFull

#print axioms FriedlandFourthFull.square_eight
#print axioms FriedlandFourthFull.full200
