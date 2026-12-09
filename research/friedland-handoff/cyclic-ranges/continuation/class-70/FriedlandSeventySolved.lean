import FriedlandSeventyFrontier
import FriedlandCapTwo

/-! Sharp tensor ranks throughout the complete class-70 family and its
ten-width plateaus, leaving exactly three affine families on the ray. -/

namespace FriedlandSeventySolved

open Arxiv.«0805.3777»
open FriedlandSeventyMixed (B C Z)
open FriedlandAffineRemainder (onRay)

theorem rank (b : ℕ) (critical : 193≤b) (phase : b%120=70) : onRay b :=
  FriedlandSeventyMixed.all_class70 FriedlandCapTwo.verified b critical phase

theorem plateau (n k : ℕ) (lo : C n-9≤k) (hi : k≤C n) : IsGenericRank [10,B n,k] (Z n) :=
  FriedlandSeventyMixed.plateau FriedlandCapTwo.verified n k lo hi

theorem exact_117_classes (b : ℕ) (critical : 193≤b)
    (sector : b%120≠23 ∧ b%120≠71 ∧ b%120≠95) : onRay b :=
  FriedlandSeventyFrontier.exact_elsewhere FriedlandCapTwo.verified b critical sector

theorem classes_count : ((List.range 120).filter (fun s => decide (s≠23 ∧ s≠71 ∧ s≠95))).length=117 :=
  by decide

theorem remaining_iff : (∀ b : ℕ, 193≤b → onRay b) ↔ FriedlandSeventyFrontier.ThreeFamilies :=
  FriedlandSeventyFrontier.equivalence FriedlandCapTwo.verified

theorem rounded_193_790 (b : ℕ) (lo : 193≤b) (hi : b≤790) : onRay b :=
  FriedlandSeventyFrontier.through_790 FriedlandCapTwo.verified b lo hi

example : IsGenericRank [10,790,6862] 7077 := rank 790 (by decide) (by decide)

end FriedlandSeventySolved

#print axioms FriedlandSeventySolved.rank
#print axioms FriedlandSeventySolved.plateau
#print axioms FriedlandSeventySolved.exact_117_classes
#print axioms FriedlandSeventySolved.remaining_iff
#print axioms FriedlandSeventySolved.rounded_193_790
