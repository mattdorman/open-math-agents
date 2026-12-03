import FriedlandCompleteLine
import FriedlandBelowRange

/-! Including the two unbalanced regimes gives a formula at every middle
width on the same fixed ten-dimensional line. -/

namespace FriedlandCompleteLine

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)

/-- The low-width branches use the previously known unbalanced theorem.
At every critical width the rank is the secant dimension count. -/
theorem all_widths (b : ℕ) :
    IsGenericRank [10,b,third b] (if b ≤ 49 then 10*b else if b ≤ 192 then third b else price b) := by
  by_cases low : b ≤ 49
  · simpa only [if_pos low] using small_middle b low
  by_cases middle : b ≤ 192
  · simpa only [if_neg low, if_pos middle] using below_critical b (by omega) middle
  simpa only [if_neg low, if_neg middle] using critical b (by omega)

end FriedlandCompleteLine

#print axioms FriedlandCompleteLine.all_widths
