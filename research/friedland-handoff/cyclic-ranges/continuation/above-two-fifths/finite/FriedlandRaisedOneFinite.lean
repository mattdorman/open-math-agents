import FriedlandRaisedFiniteCore
import Friedland507

/-! Rank on the first integer displacement above the two-fifths line, through
middle width 577. The previous finite-field proof supplies one endpoint. -/

namespace FriedlandRaisedFinite
open Arxiv.«0805.3777»

theorem one_critical_iff (b : ℕ) : n b 1 ≤ 9*(b-1) ↔ 195 ≤ b := by
  unfold n T;omega

set_option maxRecDepth 26000 in
set_option maxHeartbeats 3000000 in
private theorem firstTable : ∀ j : Fin 383,
    let b:=195+j.val
    b=507 ∨ direct b (n b 1) (count b (n b 1)) := by
  unfold direct material level n T count CriticalRationalPackets.Fits
  decide

/-- Every critical middle width from 195 through 577 on the raised line. -/
theorem one_critical (b : ℕ) (lo : 195 ≤ b) (hi : b ≤ 577) :
    IsGenericRank [10,b,n b 1] (count b (n b 1)) := by
  have t:=firstTable ⟨b-195,by omega⟩
  dsimp only at t
  rw [show 195+(b-195)=b by omega] at t
  rcases t with rfl|p
  · exact Friedland507.rank
  · exact direct_rank p

/-- The two unbalanced cases include both endpoints before 195. -/
theorem one_all_to_577 (b : ℕ) (hi : b ≤ 577) :
    IsGenericRank [10,b,n b 1] (predicted b (n b 1)) := by
  by_cases inner : 195 ≤ b
  · have upper:=(one_critical_iff b).mpr inner
    simpa only [predicted,if_neg (by omega : ¬(10-1)*(b-1)<n b 1)] using one_critical b inner hi
  · have upper : 9*(b-1)<n b 1 := by have u:=one_critical_iff b;omega
    change (10-1)*(b-1)<n b 1 at upper
    rw [predicted,if_pos upper]
    by_cases early : b ≤ 192
    · exact small b 1 early
    · exact unbalanced b (n b 1) (by omega) upper

/-- The first strict change of the expected value in the new critical range
occurs at 215. Earlier changes to membership in the critical range are separate. -/
theorem first_new_price :
    (∀ b : ℕ,195 ≤ b → b < 215 → count b (n b 1)=count b (T b)) ∧
    n 215 1=1918 ∧ count 215 (T 215)=1926 ∧ count 215 (n 215 1)=1927 := by
  have same : ∀ j : Fin 20, let b:=195+j.val; count b (n b 1)=count b (T b) := by decide
  refine ⟨?_,by decide,by decide,by decide⟩
  intro b lo hi
  have eq:=same ⟨b-195,by omega⟩
  dsimp only at eq
  rwa [show 195+(b-195)=b by omega] at eq

end FriedlandRaisedFinite

#print axioms FriedlandRaisedFinite.one_critical
#print axioms FriedlandRaisedFinite.one_all_to_577
#print axioms FriedlandRaisedFinite.first_new_price
