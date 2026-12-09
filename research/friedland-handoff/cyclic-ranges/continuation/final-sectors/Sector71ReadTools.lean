import Sector71Data
import FriedlandBinaryRows

/-! Small groups of independently checked numeric row comparisons. -/

namespace FriedlandSector71Readbacks
open FriedlandSector71Data FriedlandBinaryRows

def RowBlock (P : ℕ → Prop) (start length : ℕ) : Prop :=
  ∀ i : Fin length,P (start+i.val)

theorem rowBlock_append {P : ℕ → Prop} {s u v : ℕ} (h : RowBlock P s u)
    (t : RowBlock P (s+u) v) : RowBlock P s (u+v) := by
  intro i
  by_cases left : i.val<u
  · exact h ⟨i.val,left⟩
  · have off : s+u+(i.val-u)=s+i.val := by omega
    have ht := t ⟨i.val-u,by have := i.isLt;omega⟩
    simpa only [off] using ht



end FriedlandSector71Readbacks


