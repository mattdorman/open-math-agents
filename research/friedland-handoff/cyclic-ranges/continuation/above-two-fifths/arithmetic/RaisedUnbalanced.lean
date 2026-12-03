import RaisedRayArithmetic
import FriedlandKnownUnbalanced

/-! The initial unbalanced widths of the first raised parallel. The generic
unbalanced theorem is the already accepted upstream mathematical dependency. -/

namespace FriedlandRaised

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)

theorem small_widths (b : ℕ) (small : b ≤ 49) :
    IsGenericRank [10,b,third b+1] (10*b) := by
  have fit : 10*b ≤ third b+1 := by unfold third;omega
  obtain ⟨U,op,den,lo⟩ := Critical.lower3 10 b (third b+1) (10*b) fit le_rfl
  exact ⟨U,op,den,fun T hT => le_antisymm (Critical.cprank_le_mul T) (lo T hT)⟩

theorem unbalanced_widths (b : ℕ) (left : 50 ≤ b) (right : b ≤ 194) :
    IsGenericRank [10,b,third b+1] (third b+1) := by
  have bound : (10-1)*(b-1)<third b+1 := by unfold third;omega
  have fit : third b+1≤10*b := by unfold third;omega
  simpa only [Nat.min_eq_left fit] using
    (Critical.main (m₁:=10) (m₂:=b) (m₃:=third b+1) (by decide) (by omega) bound)

end FriedlandRaised

#print axioms FriedlandRaised.small_widths
#print axioms FriedlandRaised.unbalanced_widths
