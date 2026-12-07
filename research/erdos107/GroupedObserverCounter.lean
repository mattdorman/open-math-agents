import SingleObserverCounter
import TwoCrossingInsertion
import Mathlib.Data.List.Sublists

/-! # Counting distinct observers marked by crossing comparisons

The first 442 clauses are the two existing implications for every
flank/observer pair. For a limit `t`, each increasing tuple of `t+1`
distinct observers contributes one clause negating all of its marker
variables. These clauses follow lexicographic order on observer slots.
One observer may be marked by any number of its seventeen flanks. -/
namespace E107GroupedObserverCounter
open Finset
open E107SingleCrossingCounter (PairIndex physicalCount Different leftIndex rightIndex bounded)
open E107SingleObserverCounter (observerIndex comparisonRows Active extend source_value)
open E107TwoCrossingCounter (mismatches)
open scoped Classical

abbrev Observer := Fin 13

def observerSlot (i : PairIndex) : Observer := ⟨i.val/17,by omega⟩
noncomputable def active (v : Sat.Valuation) : Finset Observer := (mismatches v).image observerSlot

theorem mem_active (v : Sat.Valuation) (z : Observer) :
    z∈active v ↔ Active v z.val := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact ⟨i,congrArg Fin.val eq,(mem_filter.mp hi).2⟩
  · rintro ⟨i,eq,hit⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hit⟩,Fin.ext eq⟩

/-- Reversing the library's skip-first enumeration puts selections with
the smallest first slot first, as in the DIMACS source. -/
def groups (limit : ℕ) : List (List Observer) :=
  (List.sublistsLen (limit+1) (List.finRange 13)).reverse

def negativeClause (s : List Observer) : Sat.Clause :=
  s.map fun i => Sat.Literal.neg (observerIndex i.val)
def exclusionRows (limit : ℕ) : Sat.Fmla := (groups limit).map negativeClause
def assumptions (limit : ℕ) : Sat.Fmla :=
  (List.finRange 221).flatMap comparisonRows ++ exclusionRows limit

theorem row_count (limit : ℕ) : (assumptions limit).length = 442 + Nat.choose 13 (limit+1) := by
  change ((List.finRange 221).flatMap comparisonRows ++ (groups limit).map negativeClause).length = _
  rw [List.length_append,E107SingleObserverCounter.row_counts.1]
  simp [groups]

theorem dimensions : (assumptions 2).length=728 ∧ (assumptions 3).length=1157 ∧
    observerIndex 12 + 1 = 4329 := by
  rw [row_count,row_count]
  decide +kernel

private theorem marker_value (v : Sat.Valuation) (z : ℕ) : extend v (observerIndex z) ↔ Active v z := by
  have big : ¬4316+z < physicalCount := by unfold physicalCount;omega
  simp [extend,observerIndex,big]

private theorem comparison_sat (v : Sat.Valuation) (i : PairIndex) {c : Sat.Clause}
    (h : c ∈ comparisonRows i) : (extend v).satisfies c := by
  have a : leftIndex i.val < physicalCount := by unfold leftIndex physicalCount;omega
  have b : rightIndex i.val < physicalCount := by unfold rightIndex leftIndex physicalCount;omega
  rcases (List.mem_cons.mp h).imp_right List.mem_singleton.mp with rfl|rfl
  · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,source_value v a,source_value v b,marker_value]
    exact fun ha hb no => no ⟨i,rfl,fun eq => hb (eq.mp ha)⟩
  · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,source_value v a,source_value v b,marker_value]
    exact fun ha hb no => no ⟨i,rfl,fun eq => ha (eq.mpr hb)⟩

private theorem negative_iff (v : Sat.Valuation) (s : List Observer) :
    v.satisfies (negativeClause s) ↔ ∃ i∈s, ¬v (observerIndex i.val) := by
  induction s with
  | nil => simp [negativeClause,Sat.Valuation.satisfies]
  | cons j rest ih =>
    change (v (observerIndex j.val) → v.satisfies (negativeClause rest)) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · intro imp
      by_cases hj : v (observerIndex j.val)
      · obtain ⟨i,hi,miss⟩ := imp hj
        exact ⟨i,Or.inr hi,miss⟩
      · exact ⟨j,Or.inl rfl,hj⟩
    · rintro ⟨i,rfl|hi,miss⟩ hj
      · exact (miss hj).elim
      · exact ⟨i,hi,miss⟩

/-- Mark exactly the observers at an actual mismatched pair. Any forbidden
tuple contains an unmarked observer when the physical budget holds. -/
theorem extend_satisfies (v : Sat.Valuation) (limit : ℕ) (few : (active v).card ≤ limit) :
    (extend v).satisfies_fmla (assumptions limit) := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with first|second
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp first
    exact comparison_sat v i h
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp second
    obtain ⟨sub,length⟩ := List.mem_sublistsLen.mp (List.mem_reverse.mp hs)
    have nodup := (List.nodup_finRange 13).sublist sub
    have missing : ∃ i∈s, i∉active v := by
      by_contra! all
      have inside : s.toFinset ⊆ active v := fun i hi => all i (List.mem_toFinset.mp hi)
      have enough := card_le_card inside
      rw [List.toFinset_card_of_nodup nodup,length] at enough
      omega
    obtain ⟨i,hi,absent⟩ := missing
    exact (negative_iff _ _).mpr ⟨i,hi,fun marked => absent ((mem_active v i).mpr ((marker_value v _).mp marked))⟩

private theorem marks_every (v : Sat.Valuation) {limit : ℕ} (hv : v.satisfies_fmla (assumptions limit))
    {i : PairIndex} (hit : Different v i.val) : v (observerIndex (observerSlot i).val) := by
  have yes {c} (h : c∈comparisonRows i) :=
    hv.prop c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩))
  have first := yes (List.Mem.head _)
  have second := yes (List.Mem.tail _ (List.Mem.head _))
  change v (leftIndex i.val) → ¬v (rightIndex i.val) → ¬v (observerIndex (i.val/17)) → False at first
  change ¬v (leftIndex i.val) → v (rightIndex i.val) → ¬v (observerIndex (i.val/17)) → False at second
  change v (observerIndex (i.val/17))
  unfold Different at hit
  tauto

/-- Conversely, a satisfying valuation can never hide a genuinely active
observer. The exclusion for any `limit+1` of them rules out excess activity. -/
theorem bound_of_satisfies (v : Sat.Valuation) {limit : ℕ} (hv : v.satisfies_fmla (assumptions limit)) :
    (active v).card ≤ limit := by
  by_contra! large
  obtain ⟨S,within,size⟩ := exists_subset_card_eq (show limit+1 ≤ (active v).card by omega)
  let s := (List.finRange 13).filter (fun z => decide (z∈S))
  have sub : s.Sublist (List.finRange 13) := List.filter_sublist
  have same : s.toFinset=S := by ext z; simp [s]
  have length : s.length=limit+1 := (List.toFinset_card_of_nodup ((List.nodup_finRange 13).sublist sub)).symm.trans
    ((congrArg Finset.card same).trans size)
  have chosen : s ∈ groups limit := List.mem_reverse.mpr (List.mem_sublistsLen.mpr ⟨sub,length⟩)
  have row := hv.prop (negativeClause s) (List.mem_append_right _ (List.mem_map.mpr ⟨s,chosen,rfl⟩))
  obtain ⟨z,hz,off⟩ := (negative_iff v s).mp row
  obtain ⟨i,hi,eq⟩ := mem_image.mp (within (show z∈S from same ▸ List.mem_toFinset.mpr hz))
  exact off (eq ▸ marks_every v hv (mem_filter.mp hi).2)

#print axioms mem_active
#print axioms row_count
#print axioms dimensions
#print axioms extend_satisfies
#print axioms bound_of_satisfies
end E107GroupedObserverCounter
