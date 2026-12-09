import FriedlandRangeExtension
import Friedland670
import Friedland671
import Friedland695

/-! Generic complex ranks on 550 consecutive middle widths of the two-fifths line. -/

namespace FriedlandCyclicRanges

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)

theorem rounded_193_742 (b : ℕ) (lo : 193≤b) (hi : b≤742) :
    IsGenericRank [10,b,third b] (price b) :=
  rounded_to_742 Friedland670.rank Friedland671.rank Friedland695.rank b lo hi

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.rounded_193_742
