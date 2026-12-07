import WindowCriterion
import MutationGeometry
import Mathlib.Tactic.Sat.FromLRAT

/-! # A thirteen-orientation test for a cyclic convex seven

Five comparisons from the first ray place all the others in one open
half-plane. The four remaining adjacent ray comparisons order all six rays.
Four consecutive turns along the opposite chain then determine all its
triple signs. The test uses the designated cyclic order and works for any
seven real planar points satisfying the strict comparisons.
-/
namespace E107HeptagonFan
open E107MutationSaturation (Point orient)

abbrev Slot := Fin 7
abbrev Triple := Slot × Slot × Slot

def rows : Fin 13 → Triple := ![
  (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6),
  (0,2,3), (0,3,4), (0,4,5), (0,5,6),
  (1,2,3), (2,3,4), (3,4,5), (4,5,6)]

def turn (v : Slot → Point) (t : Triple) := orient (v t.1) (v t.2.1) (v t.2.2)

private theorem ray_trans {o a b c d : Point}
    (ab : 0 < orient o a b) (ac : 0 < orient o a c) (ad : 0 < orient o a d)
    (bc : 0 < orient o b c) (cd : 0 < orient o c d) : 0 < orient o b d := by
  have eq : orient o a c * orient o b d = orient o a b * orient o c d +
      orient o a d * orient o b c := by unfold orient; ring
  exact (mul_pos_iff_of_pos_left ac).mp (eq.trans_gt (add_pos (mul_pos ab cd) (mul_pos ad bc)))

/-- Within an open half-plane, neighboring ray comparisons give the full order. -/
theorem angular_chain {n : ℕ} (o : Point) (p : Fin (n+1) → Point)
    (base : ∀ j, 0 < j → 0 < orient o (p 0) (p j))
    (near : ∀ i j, j.val=i.val+1 → 0 < orient o (p i) (p j)) :
    ∀ i j, i < j → 0 < orient o (p i) (p j) := by
  intro i j ij
  by_cases iz : i=0
  · subst i; exact base j ij
  have start : 0 < i := Fin.pos_iff_ne_zero.mpr iz
  suffices ∀ d, ∀j : Fin (n+1), j.val-i.val=d → i<j → 0 < orient o (p i) (p j) from this _ j rfl ij
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j span lt
    by_cases next : j.val=i.val+1
    · exact near i j next
    · let k : Fin (n+1) := ⟨j.val-1,by omega⟩
      have ik : i < k := by change i.val < j.val-1;omega
      have kj : j.val=k.val+1 := by dsimp [k];omega
      exact ray_trans (base _ start) (base _ (start.trans ik)) (base _ (start.trans lt))
        (ih (k.val-i.val) (by dsimp [k];omega) k rfl ik) (near k j kj)

/-- For a real sequence in angular order, consecutive positive turns
give positive turns for every increasing triple. -/
theorem positive_chain {n : ℕ} (o : Point) (p : Fin n → Point)
    (view : ∀ i j, i<j → 0 < orient o (p i) (p j))
    (near : ∀ i j k, j.val=i.val+1 → k.val=j.val+1 → 0 < orient (p i) (p j) (p k)) :
    ∀ i j k, i < j → j < k → 0 < orient (p i) (p j) (p k) := by
  intro i j k ij jk
  suffices ∀ d, ∀i j k : Fin n, k.val-i.val=d → i<j → j<k → 0 < orient (p i) (p j) (p k) from
    this _ i j k rfl ij jk
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j k span ij jk
    have ijv : i.val < j.val := ij
    have jkv : j.val < k.val := jk
    by_cases left : j.val=i.val+1
    · by_cases right : k.val=j.val+1
      · exact near _ _ _ left right
      · let u : Fin n := ⟨j.val+1,by omega⟩
        have ju : j < u := by change j.val < j.val+1;omega
        have uk : u < k := by change j.val+1 < k.val;omega
        have low := ih (u.val-i.val) (by dsimp [u];omega) i j u rfl ij ju
        have high := ih (k.val-j.val) (by omega) j u k rfl ju uk
        exact (E107WindowCriterion.interpolate_four o (p i) (p j) (p u) (p k)
          (view _ _ ju) (view _ _ jk) (view _ _ ij) (view _ _ uk) (view _ _ (ij.trans ju))
          low high).1
    · let u : Fin n := ⟨i.val+1,by omega⟩
      have iu : i < u := by change i.val < i.val+1;omega
      have uj : u < j := by change i.val+1 < j.val;omega
      have low := ih (j.val-i.val) (by omega) i u j rfl iu uj
      have high := ih (k.val-u.val) (by dsimp [u];omega) u j k rfl uj jk
      exact (E107WindowCriterion.interpolate_four o (p i) (p u) (p j) (p k)
        (view _ _ uj) (view _ _ (uj.trans jk)) (view _ _ iu) (view _ _ jk) (view _ _ ij)
        low high).2

private theorem row_coverage :
    (∀j : Fin 6, 0 < j → ∃t, rows t=(0,1,j.succ)) ∧
    (∀i j : Fin 6, j.val=i.val+1 → ∃t, rows t=(0,i.succ,j.succ)) ∧
    (∀i j k : Fin 6, j.val=i.val+1 → k.val=j.val+1 → ∃t, rows t=(i.succ,j.succ,k.succ)) ∧
    (∀t, (rows t).1 < (rows t).2.1 ∧ (rows t).2.1 < (rows t).2.2) := by decide +kernel

/-- Thirteen strict tests are equivalent to all 35 in the specified cyclic ordering. -/
theorem positive_iff (v : Slot → Point) :
    (∀ t, 0 < turn v (rows t)) ↔ ∀ i j k, i<j → j<k → 0 < orient (v i) (v j) (v k) := by
  constructor
  · intro checks
    let p (i : Fin 6) := v i.succ
    have yes {a b c : Slot} (hit : ∃ t,rows t=(a,b,c)) : 0 < orient (v a) (v b) (v c) := by
      obtain ⟨t,eq⟩:=hit
      have result := checks t
      rw [eq] at result
      exact result
    have view := angular_chain (v 0) p
      (fun j hj=>yes (row_coverage.1 j hj)) (fun i j next=>yes (row_coverage.2.1 i j next))
    have inside := positive_chain (v 0) p view
      (fun i j k one two=>yes (row_coverage.2.2.1 i j k one two))
    intro i j k ij jk
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      (try simp only [Fin.succ_lt_succ_iff] at *) <;>
      first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
        exact view _ _ jk | exact inside _ _ _ ij jk
  · intro all t
    exact all _ _ _ (row_coverage.2.2.2 t).1 (row_coverage.2.2.2 t).2

theorem convex (v : Slot → Point) (checks : ∀ t, 0 < turn v (rows t)) :
    ConvexIndependent ℝ v := E107MutationSaturation.convex_of_order ((positive_iff v).mp checks)

/-- Omit a row after its orientation has been certified as a positive
constant. Each remaining signed literal excludes its recorded orientation.
Thus a false clause would realize the entire positive fan. -/
def clause (encode : Fin 13 → Option Sat.Literal) : List Sat.Literal := (List.finRange 13).filterMap encode

theorem clause_of_failure {v : Sat.Valuation} (c : List Sat.Literal) :
    (¬∀ l∈c,v.neg l) → v.satisfies c := by
  induction c with
  | nil => exact fun bad=>False.elim (bad (by simp))
  | cons h tail ih =>
    intro fail here
    apply ih
    exact fun rest=>fail (by intro l hl; rcases List.mem_cons.mp hl with rfl|mem;exact here;exact rest l mem)

theorem valid_clause (v : Slot → Point) (avoid : ¬ConvexIndependent ℝ v)
    (valuation : Sat.Valuation) (encode : Fin 13 → Option Sat.Literal)
    (interpreted : ∀i, match encode i with
      | none => 0 < turn v (rows i)
      | some l => valuation.neg l → 0 < turn v (rows i)) :
    valuation.satisfies (clause encode) := by
  apply clause_of_failure
  intro falseLits
  apply avoid (convex v ?_)
  intro i
  have h:=interpreted i
  cases eq : encode i with
  | none => simpa only [eq] using h
  | some l =>
    simp only [eq] at h
    exact h (falseLits l (List.mem_filterMap.mpr ⟨i,List.mem_finRange i,eq⟩))

#print axioms angular_chain
#print axioms positive_chain
#print axioms positive_iff
#print axioms convex
#print axioms valid_clause
end E107HeptagonFan
