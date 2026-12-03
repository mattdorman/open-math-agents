import RaisedCapPacking
import FriedlandPacketLogic
import RaisedFiniteCapD2J7A1FastReads
import RaisedFiniteCapD2J7A1Ranks

/-! The finite degree-two base tangent needed for the odd height-seven cap. -/

namespace FriedlandFiniteD2J7A1Cap

theorem verified : FriedlandFinitePacking.Cap 2 7 1 :=
  FriedlandPacketChart.cap RaisedFiniteCapD2J7A1.chart RaisedFiniteCapD2J7A1.fastReadbacks
    RaisedFiniteCapD2J7A1Ranks.localKernel RaisedFiniteCapD2J7A1Ranks.globalKernel
      (c:=74) (γ:=3240) (by decide) (by decide)

end FriedlandFiniteD2J7A1Cap

#print axioms FriedlandFiniteD2J7A1Cap.verified
