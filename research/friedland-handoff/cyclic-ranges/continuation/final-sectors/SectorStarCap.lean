import SectorStarGeometry
import MixedCapBridge

/-! The binary scalar equations supply actual complex augmented witnesses for each cap size. -/

namespace FriedlandSectorStar

open FriedlandPeriodCore.CriticalAugmented

/-- Allocate the third-mode kernel frame, enumerate the exterior samples, and lift the binary witness. -/
theorem cap_of_reduced {b S o e w c γ : ℕ} (sample : Fin o ↪ Fin S) (wt : Matrix (Fin w) (Tag o e) (ZMod 2))
    (g : Fin b → Fin 9) (xi : Fin S → Fin 9 → ZMod 2) (eta : Fin S → Fin b → ZMod 2)
    (extraXi : Fin e → Fin 9 → ZMod 2) (points : b*8+S=o+γ) (room : c+w≤o+e)
    (good : Reduced sample wt g xi eta extraXi) : Aug 10 b c o 0 e γ := by
  apply FriedlandMixedCap.of_binary_kernel (mark (b := b) sample) wt (X g xi) (Y eta) (extraX extraXi)
  · simpa only [Point, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using points
  · exact room
  · exact of_reduced sample wt g xi eta extraXi good

/-- The 149-point mixed cap needed for class 71. -/
theorem class71 (wt : Matrix (Fin 3) (Tag 149 45) (ZMod 2)) (g : Fin 240 → Fin 9)
    (xi : Fin 230 → Fin 9 → ZMod 2) (eta : Fin 230 → Fin 240 → ZMod 2) (extraXi : Fin 45 → Fin 9 → ZMod 2)
    (good : Reduced (Fin.castLEEmb (by decide : 149 ≤ 230)) wt g xi eta extraXi) :
    Aug 10 240 191 149 0 45 2001 :=
  cap_of_reduced _ wt g xi eta extraXi (by decide) (by decide) good

end FriedlandSectorStar

#print axioms FriedlandSectorStar.cap_of_reduced
#print axioms FriedlandSectorStar.class71
