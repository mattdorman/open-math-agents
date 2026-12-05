import QuartetNecessity
import Mathlib.Data.Finset.Sort

/-! # A finite certificate for forced four-point patterns in a convex seven

Each increasing triple can exclude a mask of possible later labels. A
kernel-checked exhaustion proves that any seven labels contain a marked
quartet. The application interprets a mark either as a nonconvex quartet
or as a required pattern on the opposite side.
-/
namespace E107WedgeSevenSearch
open Finset

private def blocked {n : ℕ} (row : Fin n → Fin n → Fin n → ℕ)
    (chosen : List (Fin n)) (u : Fin n) :=
  (chosen.flatMap fun i => chosen.map fun j => if i < j ∧ j < u then row i j u else 0).foldr (· ||| ·) 0

private theorem safe_bits {rows : List ℕ} {v : ℕ} (safe : ∀ r ∈ rows, r.testBit v = false) :
    (rows.foldr (· ||| ·) 0).testBit v = false := by
  induction rows with
  | nil => simp
  | cons a rest ih => simp [Nat.testBit_or,safe a (.head _),ih (fun b h => safe b (.tail _ h))]

def search {n : ℕ} (row : Fin n → Fin n → Fin n → ℕ) : ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, _, _ => true
  | k+1, chosen, pool => if k+1 ≤ pool.length then pool.any fun u =>
      let mask := blocked row chosen u
      search row k (u::chosen) (pool.filter (fun v => decide (u<v) && !mask.testBit v.val))
    else false

private theorem survives {n : ℕ} {row : Fin n → Fin n → Fin n → ℕ} {S : Finset (Fin n)}
    (valid : ∀ i∈S,∀ j∈S,∀ k∈S,∀ l∈S, i<j → j<k → k<l → (row i j k).testBit l.val = false) :
    ∀ (rest : List (Fin n)),rest.Pairwise (· < ·) → (∀ i∈rest,i∈S) →
      ∀ chosen pool, (∀ i∈chosen,i∈S) → (∀ i∈rest,i∈pool) → search row rest.length chosen pool=true := by
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons a rest ih =>
    intro sorted members chosen pool inside available
    have nodup : (a::rest).Nodup := sorted.imp (fun h => ne_of_lt h)
    have enough : rest.length+1 ≤ pool.length := nodup.length_le_of_subset (fun _ h => available _ h)
    rw [List.length_cons,search,if_pos enough]
    apply List.any_eq_true.mpr
    refine ⟨a,available _ (.head _),ih (List.pairwise_cons.mp sorted).2
      (fun _ h => members _ (.tail _ h)) _ _ ?_ ?_⟩
    · intro i hi
      exact (List.mem_cons.mp hi).elim (fun e => e ▸ members _ (.head _)) (inside i)
    · intro v hv
      have av := (List.pairwise_cons.mp sorted).1 _ hv
      apply List.mem_filter.mpr
      refine ⟨available _ (.tail _ hv),?_⟩
      simp only [av,decide_true,Bool.true_and,Bool.not_eq_true']
      apply safe_bits
      intro m hm
      obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      by_cases good : i<j ∧ j<a
      · rw [if_pos good]
        exact valid _ (inside _ hi) _ (inside _ hj) _ (members _ (.head _))
          _ (members _ (.tail _ hv)) good.1 good.2 av
      · simp [good]

theorem marked_quartet {n : ℕ} (row : Fin n → Fin n → Fin n → ℕ)
    (exhausted : search row 7 [] (List.finRange n)=false) (S : Finset (Fin n)) (size : S.card=7) :
    ∃ i∈S, ∃ j∈S, ∃ k∈S, ∃ l∈S, i<j ∧ j<k ∧ k<l ∧ (row i j k).testBit l.val=true := by
  by_contra! none
  have valid := fun i hi j hj k hk l hl ij jk kl => Bool.eq_false_iff.mpr (none i hi j hj k hk l hl ij jk kl)
  let sorted := S.sort (· ≤ ·)
  have length : sorted.length=7 := by simp [sorted,size]
  have found := survives valid sorted S.sortedLT_sort.pairwise (fun _ h => (mem_sort (·≤·)).mp h)
    [] (List.finRange n) (by simp) (fun i _ => List.mem_finRange i)
  rw [length,exhausted] at found
  contradiction

#print axioms marked_quartet
end E107WedgeSevenSearch
