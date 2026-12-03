import Sector71PackedInverses
import Sector71PackedMatches
import FriedlandMixedRanks
import FriedlandPackedDiagonal

/-! Full binary rank of all local systems and the coupled system of the 71-sector cap. -/

namespace FriedlandSector71Ranks

open FriedlandSector71Data FriedlandSector71Packed FriedlandBinaryRows FriedlandPackedRows

private theorem promoted (v : Fin 240 → ZMod 2)
    (van : ∀ i : Fin 241, (∑ j : Fin 240, bit (localRow 148 i.val) j.val * v j)=0) : v=0 :=
  kernel_of_diagonal (localRow 148) freshSelectors (Nat.le_refl 240)
    freshBound freshMask freshPacked v van

/-- All ordinary and extra-middle charts. Promotion preserves 193 old local
systems, and one packed inverse verifies the additional ordinary chart. -/
theorem localKernel (t : Fin 194) (v : Fin 240 → ZMod 2)
    (van : ∀ i : Fin 241, (∑ j : Fin 240, bit (localRow t.val i.val) j.val * v j)=0) : v=0 := by
  by_cases newMark : t.val=148
  · apply promoted
    simpa only [newMark] using van
  · let old : Fin 193 := ⟨if t.val<148 then t.val else t.val-1,by split <;> omega⟩
    have back : promote old.val=t.val := by
      by_cases small : t.val<148
      · simp only [old,if_pos small,promote]
      · dsimp only [old,promote]
        rw [if_neg small,if_neg (by omega : ¬t.val-1<148)]
        omega
    apply FriedlandMixedRanks.localKernel old v
    intro i
    rw [← oldRows old i,back]
    exact van i

/-- The coupled relations kill all 748 local normal coefficients. -/
theorem globalKernel (v : Fin 748 → ZMod 2)
    (van : ∀ i : Fin 750, (∑ j : Fin 748, bit (globalRow i.val) j.val * v j)=0) : v=0 :=
  kernel_of_diagonal globalRow globalSelectors (Nat.le_refl 748) globalBound globalMask globalPacked v van

end FriedlandSector71Ranks

#print axioms FriedlandSector71Ranks.localKernel
#print axioms FriedlandSector71Ranks.globalKernel
