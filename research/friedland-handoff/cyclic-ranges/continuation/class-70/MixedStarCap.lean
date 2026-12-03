import MixedStarGeometry
import MixedCapBridge

/-! The finite mixed-star scalar certificate closes the augmented cap over the complex numbers. -/

namespace FriedlandMixedStar

open FriedlandPeriodCore.CriticalAugmented

/-- The binary row system suffices for the complete augmented complex cap,
with its original 148 points, 45 middle fibres and 2002 last fibres. -/
theorem cap_of_reduced (wt : Matrix (Fin 3) Tag (ZMod 2)) (g : Fin 240 → Fin 9)
    (xi : Fin 230 → Fin 9 → ZMod 2) (eta : Fin 230 → Fin 240 → ZMod 2)
    (extraXi : Fin 45 → Fin 9 → ZMod 2) (good : Reduced wt g xi eta extraXi) :
    Aug 10 240 190 148 0 45 2002 := by
  apply FriedlandMixedCap.cap_two mark wt (X g xi) (Y eta) (extraX extraXi)
  · simp [Point]
  · exact of_reduced wt g xi eta extraXi good

end FriedlandMixedStar

#print axioms FriedlandMixedStar.cap_of_reduced
