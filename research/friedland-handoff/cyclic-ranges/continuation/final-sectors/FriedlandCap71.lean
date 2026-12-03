import SectorStarCap
import Sector71Readbacks
import FriedlandSector71Ranks

/-! The checked mixed cap common to the final three residue sectors. -/

namespace FriedlandCap71

theorem verified : FriedlandPeriodCore.CriticalAugmented.Aug 10 240 191 149 0 45 2001 :=
  FriedlandSectorStar.class71 _ _ _ _ _
    (FriedlandSector71Logic.reduced FriedlandSector71Readbacks.verified
      FriedlandSector71Ranks.localKernel FriedlandSector71Ranks.globalKernel)

end FriedlandCap71

#print axioms FriedlandCap71.verified
