import Sector71Logic
import Sector71SimpleReads
import Sector71LocalKills

/-! All local and global scalar-table readbacks for the certified mixed star. -/

namespace FriedlandSector71Readbacks

theorem verified : FriedlandSector71Logic.Readbacks :=
  ⟨sampleBits,extraBits,groupBits,freeBound,basisFree,basisKills,columnBits,weightBits,charBits,commonBound⟩

end FriedlandSector71Readbacks

#print axioms FriedlandSector71Readbacks.verified
