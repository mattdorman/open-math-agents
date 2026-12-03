import FriedlandSeventyPlateau
import FriedlandExactSectors
import Batteries.Tactic.OpenPrivate

/-! Complete previous range results combined with the single class-70 cap. -/

namespace FriedlandSeventyFrontier

open Arxiv.«0805.3777» FriedlandSeventyMixed
open FriedlandAffineRemainder (onRay)
open private FriedlandAffineRemainder.initial from FriedlandAffineRemainder

/-- The previous four-family reduction becomes a three-family reduction. -/
def ThreeFamilies : Prop :=
  (∀ m : ℕ, 7 ≤ m → IsGenericRank [10,120*m+23,1032*m+266] (1075*m+206)) ∧
  (∀ m : ℕ, 6 ≤ m → IsGenericRank [10,120*m+71,1032*m+679] (1075*m+636)) ∧
  (∀ m : ℕ, 6 ≤ m → IsGenericRank [10,120*m+95,1032*m+885] (1075*m+851))

theorem equivalence (cap : Cap2) : (∀ b : ℕ, 193≤b → onRay b) ↔ ThreeFamilies := by
  rw [FriedlandExactSectors.final_frontier]
  constructor
  · rintro ⟨a,_,b,c⟩;exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    refine ⟨a,?_,b,c⟩
    intro m hm
    have r:=all_ranks cap (m-1)
    rwa [show B (m-1)=120*m+70 by unfold B;omega,
         show C (m-1)=1032*m+670 by unfold C;omega,
         show Z (m-1)=1075*m+627 by unfold Z;omega] at r

theorem exact_elsewhere (cap : Cap2) (b : ℕ) (critical : 193≤b)
    (sector : b%120≠23 ∧ b%120≠71 ∧ b%120≠95) : onRay b := by
  by_cases here : b%120=70
  · exact all_class70 cap b critical here
  · exact FriedlandExactSectors.all_nonnegative b critical ⟨sector.1,here,sector.2.1,sector.2.2⟩

/-- Through b=790 the only newly required endpoint is the proved class 70. -/
theorem through_790 (cap : Cap2) (b : ℕ) (lo : 193≤b) (hi : b≤790) : onRay b := by
  by_cases outside : b%120≠23 ∧ b%120≠71 ∧ b%120≠95
  · exact exact_elsewhere cap b lo outside
  · have low : FriedlandPeriod120.lowCharge (b%120) := by unfold FriedlandPeriod120.lowCharge;omega
    by_cases first : b<240
    · exact FriedlandTwoFifths.consecutive b lo (by omega)
    by_cases second : b<720
    · exact FriedlandAffineRemainder.initial Case430.Friedland430.rank Case431.Friedland431.rank
        Friedland670.rank Friedland671.rank Friedland695.rank (by omega) second low
    have at743 : b=743 := by omega
    subst b;exact Friedland743.rank

end FriedlandSeventyFrontier

#print axioms FriedlandSeventyFrontier.equivalence
#print axioms FriedlandSeventyFrontier.exact_elsewhere
#print axioms FriedlandSeventyFrontier.through_790
