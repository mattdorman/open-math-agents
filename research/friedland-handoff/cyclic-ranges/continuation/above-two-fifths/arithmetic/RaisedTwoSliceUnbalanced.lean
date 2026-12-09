import RaisedTwoSliceCoordinates
import FriedlandKnownUnbalanced

/-! All widths outside the critical range on either of the two raised lines. -/

namespace FriedlandRaisedTwo

open Arxiv.«0805.3777»

/-- The flattening fills the product of the first two dimensions exactly when
7b≤344+5d. At positive displacements one and two this ends at 49 and 50. -/
theorem flat_cut (b d : ℕ) : 10*b ≤ C b d ↔ 7*b ≤ 344+5*d := by
  unfold C FriedlandTwoFifths.third
  omega

theorem unbalanced (b d : ℕ) (levels : d=1 ∨ d=2) (small : ¬critical b d) :
    IsGenericRank [10,b,C b d] (min (C b d) (10*b)) := by
  by_cases flat : 10*b ≤ C b d
  · rw [Nat.min_eq_right flat]
    obtain ⟨U,op,den,lo⟩ := Critical.lower3 10 b (C b d) (10*b) flat le_rfl
    exact ⟨U,op,den,fun t ht => le_antisymm (Critical.cprank_le_mul t) (lo t ht)⟩
  · have high : 344+5*d < 7*b := by have cut:=flat_cut b d;omega
    have order : 10≤b := by omega
    have outside : (10-1)*(b-1) < C b d := by
      have orig:=critical_domain b d levels order
      omega
    exact Critical.main (m₁:=10) (m₂:=b) (m₃:=C b d) (by decide) order outside

theorem all_widths_of_critical
    (sharp : ∀ b d, (d=1 ∨ d=2) → critical b d → IsGenericRank [10,b,C b d] (R b d))
    (b d : ℕ) (levels : d=1 ∨ d=2) :
    IsGenericRank [10,b,C b d] (if b<cutoff d then min (C b d) (10*b) else R b d) := by
  by_cases inRange : critical b d
  · have ok : cutoff d≤b := inRange
    simpa only [if_neg (show ¬b<cutoff d by omega)] using sharp b d levels inRange
  · have lt : b<cutoff d := Nat.lt_of_not_ge inRange
    simpa only [if_pos lt] using unbalanced b d levels inRange

end FriedlandRaisedTwo

#print axioms FriedlandRaisedTwo.flat_cut
#print axioms FriedlandRaisedTwo.unbalanced
#print axioms FriedlandRaisedTwo.all_widths_of_critical
