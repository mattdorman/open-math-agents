import RaisedFiniteCapJ7A1Reads
import RaisedFiniteCapJ7A1Ranks
import FriedlandPacketLogic

/-! The mixed binary chart gives the actual complex one-slice finite cap. -/

namespace FriedlandFiniteJ7A1Cap

theorem verified : FriedlandPeriodCore.CriticalAugmented.Aug 10 361 146 3 0 149 3231 :=
  FriedlandPacketChart.cap RaisedFiniteCapJ7A1.chart RaisedFiniteCapJ7A1.readbacks
    RaisedFiniteCapJ7A1Ranks.localKernel RaisedFiniteCapJ7A1Ranks.globalKernel (by decide) (by decide)

end FriedlandFiniteJ7A1Cap

#print axioms FriedlandFiniteJ7A1Cap.verified
