import MixedCapLogic
import MixedCapReadbacks
import FriedlandMixedRanks
import MixedStarCap

/-! An explicit binary matrix certificate gives the spanning two-period mixed cap. -/

namespace FriedlandCapTwo

private theorem readback : FriedlandMixedLogic.Readbacks :=
  ⟨FriedlandMixedReadbacks.sampleBits, FriedlandMixedReadbacks.extraBits, FriedlandMixedReadbacks.groupBits,
   FriedlandMixedReadbacks.freeBound, FriedlandMixedReadbacks.basisFree, FriedlandMixedReadbacks.basisKills,
   FriedlandMixedReadbacks.columnBits, FriedlandMixedReadbacks.weightBits, FriedlandMixedReadbacks.charBits,
   FriedlandMixedReadbacks.commonBound⟩

theorem verified : FriedlandPeriodCore.CriticalAugmented.Aug 10 240 190 148 0 45 2002 :=
  FriedlandMixedStar.cap_of_reduced _ _ _ _ _
    (FriedlandMixedLogic.reduced readback FriedlandMixedRanks.localKernel FriedlandMixedRanks.globalKernel)

end FriedlandCapTwo

#print axioms FriedlandCapTwo.verified
