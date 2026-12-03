import TwentyThreePreparation
import FriedlandSeventyOneMixed

/-! The shared class-71 cap closes the entire class 23 and each of its ten-coordinate plateaus. -/

namespace FriedlandTwentyThree

set_option maxRecDepth 12000

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented

/-- Move two periods along the class-23 family. The only finite certificate
used by the step is the common cap of dimensions 10 by 240 by 191. -/
theorem step (cap : FriedlandSeventyOneMixed.Cap) (n : ℕ) (old : Partial n) : Partial (n+2) := by
  have prior : Aug 10 (24*H n+191) (J n) (M n) 0 0 (215*H n+1711-M n) := by
    rwa [show 24*H n+191=B n by unfold H B;omega,show 215*H n+1711=Z n by unfold H Z;omega]
  have right:=fill_right n (FriedlandSeventyOneMixed.right_tiles cap (n+1))
  have extended:=FriedlandSeventyOneMixed.mixed_step (H n) (J n) (M n) (by unfold H M;omega) prior right
  rwa [show 24*(H n+10)+191=B (n+2) by unfold H B;omega,
    show J n+144=J (n+2) by unfold J;omega,
    show M n+150=M (n+2) by unfold M;omega,
    show 215*(H n+10)+1711=Z (n+2) by unfold H Z;omega] at extended

theorem partial_of_cap (cap : FriedlandSeventyOneMixed.Cap) (n : ℕ) : Partial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n=0 ∨ n=1 ∨ 2 ≤ n by omega) with z|o|beyond
    · subst n;exact starts.1
    · subst n;exact starts.2
    · have extend:=step cap (n-2) (ih (n-2) (by omega))
      simpa only [Nat.sub_add_cancel beyond] using extend

/-- The generic rank is 1075n+2356 at the rounded physical width. -/
theorem all_ranks (cap : FriedlandSeventyOneMixed.Cap) (n : ℕ) :
    IsGenericRank [10,B n,C n] (Z n) := by
  have full:=FriedlandSeventyOneMixed.full_packet_h (H n)
  rw [show 24*H n+191=B n by unfold H B;omega,
      show 24*H n+199=S n by unfold H S;omega,
      show 25*H n+199=D n by unfold H D;omega,
      show 215*H n+1711=Z n by unfold H Z;omega] at full
  exact finish n (partial_of_cap cap n) full

/-- The full ten-coordinate plateau has the same sharp generic rank. -/
theorem plateau (cap : FriedlandSeventyOneMixed.Cap) (n k : ℕ)
    (lower : C n-9 ≤ k) (upper : k ≤ C n) : IsGenericRank [10,B n,k] (Z n) :=
  CriticalHigher.generic_rank_project upper (by unfold B;omega)
    ((plateau_count n k).mpr ⟨lower,upper⟩) (all_ranks cap n)

/-- Every critical width congruent to 23 modulo 120 has the two-fifths rank. -/
theorem all_class23 (cap : FriedlandSeventyOneMixed.Cap) (b : ℕ)
    (critical : 193 ≤ b) (phase : b%120=23) :
    IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b) := by
  let n:=b/120-2
  have tally:=Nat.div_add_mod b 120
  have width : B n=b := by dsimp only [B,n];omega
  have rounded : FriedlandTwoFifths.third b=C n := by
    rw [←width];unfold FriedlandTwoFifths.third B C;omega
  have price : FriedlandTwoFifths.price b=Z n := by
    unfold FriedlandTwoFifths.price
    rw [rounded,←width]
    exact (plateau_count n (C n)).mpr ⟨Nat.sub_le _ _,le_rfl⟩
  rw [rounded,price,←width]
  exact all_ranks cap n

end FriedlandTwentyThree

#print axioms FriedlandTwentyThree.step
#print axioms FriedlandTwentyThree.partial_of_cap
#print axioms FriedlandTwentyThree.all_ranks
#print axioms FriedlandTwentyThree.plateau
#print axioms FriedlandTwentyThree.all_class23
