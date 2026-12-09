import FriedlandRangeExtension
import Friedland520
import Friedland521
import Friedland522
import Friedland523
import Friedland524

/-! Generic complex ranks on 344 consecutive full plateaus of the two-fifths line. -/

namespace FriedlandCyclicRanges

theorem plateaus_193_536 (b : ℕ) (lo : 193≤b) (hi : b≤536) : Plateau b :=
  top_to_536 Friedland520.rank Friedland521.rank Friedland522.rank Friedland523.rank
    Friedland524.rank b lo hi

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.plateaus_193_536
