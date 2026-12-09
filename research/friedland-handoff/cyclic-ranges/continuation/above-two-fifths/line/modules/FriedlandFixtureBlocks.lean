import FriedlandSectorReflected

/-! Assemble kernel-reduced batches of independent finite readback tests. -/
namespace FriedlandFixtureBlocks

def Block (P : ℕ → Bool) (n k : ℕ) : Prop := ∀ i : Fin k, P (n+i.val)=true

theorem append (P : ℕ → Bool) (n k l : ℕ) (u : Block P n k) (v : Block P (n+k) l) :
    Block P n (k+l) := by
  intro i
  by_cases small : i.val < k
  · exact u ⟨i.val,small⟩
  · have offset : n+k+(i.val-k)=n+i.val := by omega
    have yes := v ⟨i.val-k,by have h:=i.isLt; omega⟩
    simpa only [offset] using yes

theorem zero_start (P : ℕ → Bool) (n : ℕ) (ok : Block P 0 n) :
    ∀ i : Fin n, P i.val=true := by
  intro i
  simpa only [Nat.zero_add] using ok i

end FriedlandFixtureBlocks
