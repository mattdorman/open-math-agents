import FriedlandCompleteLine
import FriedlandSeventyOnePlateau
import FriedlandNinetyFivePlateau

/-! The full rank plateaus at the three last residue classes.
All statements use the checked mixed cap. -/

namespace FriedlandCompleteLine

open Arxiv.«0805.3777»

theorem plateau23 (n k : ℕ) (lo : 1032*n+2321 ≤ k) (hi : k ≤ 1032*n+2330) :
    IsGenericRank [10,120*n+263,k] (1075*n+2356) :=
  FriedlandTwentyThree.plateau FriedlandCap71.verified n k
    (by change 1032*n+2330-9 ≤ k; omega) hi

theorem plateau71 (n k : ℕ) (lo : 1032*n+1702 ≤ k) (hi : k ≤ 1032*n+1711) :
    IsGenericRank [10,120*n+191,k] (1075*n+1711) :=
  FriedlandSeventyOneMixed.plateau FriedlandCap71.verified n k
    (by change 1032*n+1711-9 ≤ k; omega) hi

theorem plateau95 (b k : ℕ) (critical : 193 ≤ b) (phase : b%120=95)
    (lo : FriedlandTwoFifths.third b - (if b=215 then 9 else 8) ≤ k)
    (hi : k ≤ FriedlandTwoFifths.third b) :
    IsGenericRank [10,b,k] (FriedlandTwoFifths.price b) :=
  FriedlandNinetyFiveMixed.all_class95_plateau FriedlandCap71.verified b k critical phase lo hi

end FriedlandCompleteLine

#print axioms FriedlandCompleteLine.plateau23
#print axioms FriedlandCompleteLine.plateau71
#print axioms FriedlandCompleteLine.plateau95
