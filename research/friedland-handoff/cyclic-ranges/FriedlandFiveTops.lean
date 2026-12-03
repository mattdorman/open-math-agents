import FriedlandCyclicRanges
import Friedland464
import Friedland475
import Friedland507
import Friedland510
import Friedland511

/-! Complete top plateaus on the 2/5 line using five further cyclic certificates. -/

namespace FriedlandCyclicRanges

/-- For each of these 327 middle dimensions, the dimension-count rank is
the actual generic complex rank at the largest third width with that count
and at every smaller ordered width with the same count. -/
theorem plateaus_193_519 (b : ℕ) (lo : 193 ≤ b) (hi : b ≤ 519) : Plateau b :=
  top_to_519 Case430.Friedland430.rank Case431.Friedland431.rank
    Friedland464.rank Friedland475.rank Friedland507.rank Friedland510.rank Friedland511.rank b lo hi

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.plateaus_193_519
