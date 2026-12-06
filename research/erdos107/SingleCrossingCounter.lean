import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Tactic

/-! # A bounded mismatch among 221 pairs of orientation signs

The first 4316 variables use the project's orientation order. For each
of seventeen flanks and thirteen old labels, four clauses equate a
fresh bit to the XOR of its two anchor comparisons. A sequential
counter permits at most one XOR. Every satisfying geometric assignment
with at most one mismatch has a deterministic extension. All indices
in this module are zero-based, as in `Sat.Literal`. -/

namespace E107SingleCrossingCounter

abbrev PairIndex := Fin 221
abbrev physicalCount := 4316

def leftIndex (i : ℕ) := 190*(i/17) + i%17 + 1
def rightIndex (i : ℕ) := leftIndex i + 18
def differenceIndex (i : ℕ) := 4316+i
def prefixIndex (i : ℕ) := 4537+i

def xorRows (i : PairIndex) : Sat.Fmla :=
  let a := leftIndex i.val
  let b := rightIndex i.val
  let d := differenceIndex i.val
  [[.neg a,.pos b,.pos d],[.pos a,.neg b,.pos d],[.neg a,.neg b,.neg d],[.pos a,.pos b,.neg d]]

def counterRows (i : PairIndex) : Sat.Fmla :=
  let d := differenceIndex i.val
  let s := prefixIndex i.val
  let prev := prefixIndex (i.val-1)
  (if i.val < 220 then [[.neg d,.pos s]] else []) ++
  (if 0 < i.val ∧ i.val < 220 then [[.neg prev,.pos s]] else []) ++
  (if 0 < i.val then [[.neg prev,.neg d]] else [])

def assumptions : Sat.Fmla :=
  (List.finRange 221).flatMap xorRows ++ (List.finRange 221).flatMap counterRows

set_option maxRecDepth 10000 in
theorem row_counts :
    ((List.finRange 221).flatMap xorRows).length=884 ∧
    ((List.finRange 221).flatMap counterRows).length=659 ∧ assumptions.length=1543 := by decide +kernel

def Different (v : Sat.Valuation) (i : ℕ) : Prop := ¬(v (leftIndex i) ↔ v (rightIndex i))
def Seen (v : Sat.Valuation) (i : ℕ) : Prop := ∃ j, j ≤ i ∧ Different v j
def AtMostOne (v : Sat.Valuation) : Prop :=
  ∀ i j : PairIndex, Different v i.val → Different v j.val → i=j

def extend (v : Sat.Valuation) : Sat.Valuation := fun k =>
  if k < physicalCount then v k
  else if k < 4537 then Different v (k-4316) else Seen v (k-4537)

theorem original_value (v : Sat.Valuation) {k : ℕ} (h : k < physicalCount) :
    extend v k ↔ v k := by simp [extend,h]

private theorem at_left (v : Sat.Valuation) (i : PairIndex) :
    extend v (leftIndex i.val) ↔ v (leftIndex i.val) := original_value _ (by unfold physicalCount leftIndex;omega)

private theorem at_right (v : Sat.Valuation) (i : PairIndex) :
    extend v (rightIndex i.val) ↔ v (rightIndex i.val) :=
  original_value _ (by unfold physicalCount rightIndex leftIndex;omega)

private theorem at_difference (v : Sat.Valuation) (i : PairIndex) :
    extend v (differenceIndex i.val) ↔ Different v i.val := by
  have cut : 4316+i.val < 4537 := by omega
  simp [extend,differenceIndex,cut]

private theorem at_prefix (v : Sat.Valuation) (i : ℕ) : extend v (prefixIndex i) ↔ Seen v i := by
  have a : ¬4537+i < physicalCount := by unfold physicalCount;omega
  have b : ¬4537+i < 4537 := by omega
  simp [extend,prefixIndex,a,b]

private theorem xor_sat (v : Sat.Valuation) (i : PairIndex) {c : Sat.Clause} (h : c ∈ xorRows i) :
    (extend v).satisfies c := by
  rcases (List.mem_cons.mp h).imp_right (fun hs => (List.mem_cons.mp hs).imp_right
    fun hs => (List.mem_cons.mp hs).imp_right List.mem_singleton.mp) with rfl|rfl|rfl|rfl <;>
    simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_left,at_right,at_difference,Different] <;> tauto

private theorem counter_sat (v : Sat.Valuation) (one : AtMostOne v) (i : PairIndex)
    {c : Sat.Clause} (h : c ∈ counterRows i) : (extend v).satisfies c := by
  rcases (List.mem_append.mp h).imp_left List.mem_append.mp with (h|h)|h
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_difference,at_prefix]
      exact fun hd no => no ⟨i.val,le_rfl,hd⟩
    · cases h
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_prefix]
      rintro ⟨j,hj,diff⟩ no
      exact no ⟨j,hj.trans (Nat.sub_le _ _),diff⟩
    · cases h
  · split at h
    · rename_i positive
      obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_prefix,at_difference]
      rintro ⟨j,le,diff⟩ current
      have earlier : j < i.val := by omega
      have same := congrArg Fin.val (one ⟨j,earlier.trans i.isLt⟩ i diff current)
      exact earlier.ne same
    · cases h

/-- The numerical at-most-one hypothesis block is sound at the physical valuation. -/
theorem extend_satisfies (v : Sat.Valuation) (one : AtMostOne v) :
    (extend v).satisfies_fmla assumptions := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp h
    exact xor_sat _ _ hc
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp h
    exact counter_sat _ one _ hc

def index : Sat.Literal → ℕ
  | .pos i => i
  | .neg i => i

/-- This test may be applied to just the geometric block of a source file. -/
def bounded (g : Sat.Fmla) : Bool :=
  g.all fun c => (c : List Sat.Literal).all fun l => decide (index l < physicalCount)

private theorem lift_clause (v : Sat.Valuation) (c : List Sat.Literal)
    (bound : ∀ l ∈ c, index l < physicalCount) :
    v.satisfies c → (extend v).satisfies c := by
  induction c with
  | nil => exact id
  | cons l rest ih =>
    have head := bound l (.head _)
    have tail := ih (fun x hx => bound x (.tail _ hx))
    intro yes no
    apply tail
    apply yes
    cases l with
    | pos i => exact fun hi => no ((original_value _ head).mpr hi)
    | neg i => exact (original_value _ head).mp no

/-- A refutation of the concatenation excludes an at-most-one assignment
to the geometric block, even though the auxiliary variables are absent
from that block. -/
theorem excludes {g : Sat.Fmla} (bound : bounded g=true)
    (checked : (g.and assumptions).proof Sat.Clause.nil) (v : Sat.Valuation)
    (one : AtMostOne v) : ¬v.satisfies_fmla g := by
  intro hg
  apply checked (extend v)
  refine ⟨fun c hc => ?_⟩
  rcases List.mem_append.mp hc with geom|aux
  · exact lift_clause v c (fun l hl => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp bound c geom) l hl)) (hg.prop c geom)
  · exact (extend_satisfies v one).prop c aux

#print axioms row_counts
#print axioms extend_satisfies
#print axioms excludes
end E107SingleCrossingCounter
