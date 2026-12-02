import FriedlandAllHighClasses
import Friedland430Wrapped
import Friedland431Wrapped
import Friedland670
import Friedland671
import Friedland695
import Friedland743

/-! Exact rank for all nonnegative-charge critical widths of the two-fifths line;
the remaining four families are isolated without any pending finite exceptions. -/

namespace FriedlandExactSectors

open Arxiv.«0805.3777»
open FriedlandAffineRemainder (onRay FourFamilies)

/-- Full resolution of the two-fifths ray is now equivalent to four affine
rank families, each starting at m=6. The equivalence does not assume any
unproved numeric certificate. -/
theorem four_families :
    (∀ b : ℕ, 193 ≤ b → onRay b) ↔ FourFamilies :=
  FriedlandAffineRemainder.remaining_iff_of_centers Friedland1032.rank
    Case430.Friedland430.rank Case431.Friedland431.rank
    Friedland670.rank Friedland671.rank Friedland695.rank

/-- The first remaining candidate in residue 23 is already handled by
the cyclic proof at 743. The other three families still begin at m=6. -/
theorem final_frontier :
    (∀ b : ℕ, 193 ≤ b → onRay b) ↔
    (∀ m : ℕ, 7 ≤ m → IsGenericRank [10,120*m+23,1032*m+266] (1075*m+206)) ∧
    (∀ m : ℕ, 6 ≤ m → IsGenericRank [10,120*m+70,1032*m+670] (1075*m+627)) ∧
    (∀ m : ℕ, 6 ≤ m → IsGenericRank [10,120*m+71,1032*m+679] (1075*m+636)) ∧
    (∀ m : ℕ, 6 ≤ m → IsGenericRank [10,120*m+95,1032*m+885] (1075*m+851)) := by
  rw [four_families]
  constructor
  · intro all
    exact ⟨fun m hm => (all m (by omega)).1,fun m hm => (all m hm).2.1,
      fun m hm => (all m hm).2.2.1,fun m hm => (all m hm).2.2.2⟩
  · rintro ⟨one,two,three,four⟩ m hm
    refine ⟨?_,two m hm,three m hm,four m hm⟩
    by_cases six : m=6
    · subst m;exact Friedland743.rank
    · exact one m (by omega)

end FriedlandExactSectors

#print axioms FriedlandExactSectors.all_nonnegative
#print axioms FriedlandExactSectors.four_families
#print axioms FriedlandExactSectors.final_frontier
