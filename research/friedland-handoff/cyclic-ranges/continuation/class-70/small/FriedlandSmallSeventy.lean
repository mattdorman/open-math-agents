import FriedlandKnownUnbalanced

/-! The first positive middle width in the residue class comes from the known theorem above the critical range. -/

namespace FriedlandSmallSeventy

/-- At b=70 the third side exceeds the critical bound 621. -/
theorem rank : Arxiv.«0805.3777».IsGenericRank [10,70,670] 670 :=
  Critical.main (by decide) (by decide) (by decide : (10-1)*(70-1)<670)

end FriedlandSmallSeventy

#print axioms FriedlandSmallSeventy.rank
