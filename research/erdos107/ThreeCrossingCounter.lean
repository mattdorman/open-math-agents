import UnqueriedCrossingPairs

/-! # Three crossings outside eleven exempt angular ranks

There are 221 comparisons. At an exempt rank the difference variable is
false regardless of the two anchor signs. At each other rank it is their
exclusive-or. Three prefix flags record thresholds one, two and three
among the counted differences. All Lean variable indices are zero-based. -/
namespace E107ThreeCrossingCounter
open Finset
open E107SingleCrossingCounter (PairIndex physicalCount Different leftIndex rightIndex differenceIndex prefixIndex
  xorRows bounded)
open E107TwoCrossingCounter (secondIndex mismatches)
open E107UnqueriedCrossingPairs (exceptions)
open scoped Classical

def thirdIndex (i : ℕ) := 4977+i

def comparisonRows (i : PairIndex) : Sat.Fmla :=
  if i ∈ exceptions then [[.neg (differenceIndex i.val)]] else xorRows i

def counterRows (i : PairIndex) : Sat.Fmla :=
  let d := differenceIndex i.val
  let p := prefixIndex i.val
  let q := secondIndex i.val
  let r := thirdIndex i.val
  let prevP := prefixIndex (i.val-1)
  let prevQ := secondIndex (i.val-1)
  let prevR := thirdIndex (i.val-1)
  (if i.val < 220 then [[.neg d,.pos p]] else []) ++
  (if 0 < i.val ∧ i.val < 220 then
    [[.neg prevP,.pos p],[.neg prevQ,.pos q],[.neg prevP,.neg d,.pos q],
     [.neg prevR,.pos r],[.neg prevQ,.neg d,.pos r]] else []) ++
  (if 0 < i.val then [[.neg prevR,.neg d]] else [])

def assumptions : Sat.Fmla :=
  (List.finRange 221).flatMap comparisonRows ++ (List.finRange 221).flatMap counterRows

set_option maxRecDepth 10000 in
theorem dimensions : ((List.finRange 221).flatMap comparisonRows).length=851 ∧
    ((List.finRange 221).flatMap counterRows).length=1535 ∧ assumptions.length=2386 ∧
    thirdIndex 219 + 1 = 5197 := by decide +kernel

noncomputable def counted (v : Sat.Valuation) : Finset PairIndex := mismatches v \ exceptions
def AtMostThree (v : Sat.Valuation) : Prop := (counted v).card ≤ 3

noncomputable def tally (v : Sat.Valuation) (i : ℕ) : ℕ :=
  ((counted v).filter fun j => j.val ≤ i).card

/-- Assign a difference bit precisely to counted crossings. Assign each
prefix bit according to the actual cardinality of that prefix. -/
def extend (v : Sat.Valuation) : Sat.Valuation := fun k =>
  if k < physicalCount then v k
  else if k < 4537 then ∃ i : PairIndex, i.val=k-4316 ∧ i∈counted v
  else if k < 4757 then 1 ≤ tally v (k-4537)
  else if k < 4977 then 2 ≤ tally v (k-4757)
  else 3 ≤ tally v (k-4977)

theorem original_value (v : Sat.Valuation) {k : ℕ} (h : k < physicalCount) :
    extend v k ↔ v k := by simp [extend,h]

private theorem at_left (v : Sat.Valuation) (i : PairIndex) :
    extend v (leftIndex i.val) ↔ v (leftIndex i.val) :=
  original_value _ (by unfold physicalCount leftIndex;omega)

private theorem at_right (v : Sat.Valuation) (i : PairIndex) :
    extend v (rightIndex i.val) ↔ v (rightIndex i.val) :=
  original_value _ (by unfold physicalCount rightIndex leftIndex;omega)

private theorem at_difference (v : Sat.Valuation) (i : PairIndex) :
    extend v (differenceIndex i.val) ↔ i ∈ counted v := by
  have h : 4316+i.val < 4537 := by omega
  dsimp only [extend,differenceIndex]
  rw [if_neg (by unfold physicalCount;omega),if_pos h]
  simp only [Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨j,eq,mem⟩
    exact Fin.ext eq ▸ mem
  · exact fun mem => ⟨i,rfl,mem⟩

private theorem at_first (v : Sat.Valuation) (i : ℕ) (h : i < 220) :
    extend v (prefixIndex i) ↔ 1 ≤ tally v i := by
  have a : ¬4537+i < physicalCount := by unfold physicalCount;omega
  have b : ¬4537+i < 4537 := by omega
  have c : 4537+i < 4757 := by omega
  simp [extend,prefixIndex,a,b,c]

private theorem at_second (v : Sat.Valuation) (i : ℕ) (h : i < 220) :
    extend v (secondIndex i) ↔ 2 ≤ tally v i := by
  have a : ¬4757+i < physicalCount := by unfold physicalCount;omega
  have b : ¬4757+i < 4537 := by omega
  have c : ¬4757+i < 4757 := by omega
  have d : 4757+i < 4977 := by omega
  simp [extend,secondIndex,a,b,c,d]

private theorem at_third (v : Sat.Valuation) (i : ℕ) :
    extend v (thirdIndex i) ↔ 3 ≤ tally v i := by
  have a : ¬4977+i < physicalCount := by unfold physicalCount;omega
  have b : ¬4977+i < 4537 := by omega
  have c : ¬4977+i < 4757 := by omega
  have d : ¬4977+i < 4977 := by omega
  simp [extend,thirdIndex,a,b,c,d]

private theorem comparison_sat (v : Sat.Valuation) (i : PairIndex) {c : Sat.Clause}
    (hc : c ∈ comparisonRows i) : (extend v).satisfies c := by
  by_cases ex : i∈exceptions
  · rw [comparisonRows,if_pos ex] at hc
    obtain rfl := List.mem_singleton.mp hc
    exact fun h => (mem_sdiff.mp ((at_difference v i).mp h)).2 ex
  rw [comparisonRows,if_neg ex] at hc
  have d : i∈counted v ↔ Different v i.val := by simp [counted,mismatches,ex]
  rcases (List.mem_cons.mp hc).imp_right (fun hs => (List.mem_cons.mp hs).imp_right
    fun hs => (List.mem_cons.mp hs).imp_right List.mem_singleton.mp) with rfl|rfl|rfl|rfl <;>
    simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_left,at_right,at_difference,d,Different] <;> tauto

private theorem tally_mono (v : Sat.Valuation) {a b : ℕ} (h : a≤b) : tally v a ≤ tally v b :=
  card_le_card (fun _ mem => mem_filter.mpr ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2.trans h⟩)

private theorem tally_add (v : Sat.Valuation) (i : PairIndex) (positive : 0 < i.val)
    (hit : i∈counted v) : tally v i.val = tally v (i.val-1)+1 := by
  let prev := (counted v).filter (fun j => j.val ≤ i.val-1)
  have fresh : i∉prev := fun h => (by omega : ¬i.val ≤ i.val-1) (mem_filter.mp h).2
  have eq : (counted v).filter (fun j => j.val ≤ i.val) = insert i prev := by
    ext j
    constructor
    · intro mem
      obtain ⟨inSet,le⟩ := mem_filter.mp mem
      by_cases same : j.val=i.val
      · exact mem_insert.mpr (Or.inl (Fin.ext same))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨inSet,by omega⟩)
    · intro mem
      rcases mem_insert.mp mem with rfl|earlier
      · exact mem_filter.mpr ⟨hit,le_rfl⟩
      · obtain ⟨inSet,le⟩ := mem_filter.mp earlier
        exact mem_filter.mpr ⟨inSet,le.trans (Nat.sub_le _ _)⟩
  exact (congrArg Finset.card eq).trans (card_insert_of_notMem fresh)

private theorem counter_sat (v : Sat.Valuation) (three : AtMostThree v) (i : PairIndex)
    {c : Sat.Clause} (h : c ∈ counterRows i) : (extend v).satisfies c := by
  rcases (List.mem_append.mp h).imp_left List.mem_append.mp with (h|h)|h
  · split at h
    · rename_i small
      obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_difference,at_first v i.val small]
      exact fun hit denied => denied (card_pos.mpr ⟨i,mem_filter.mpr ⟨hit,le_rfl⟩⟩)
    · cases h
  · split at h
    · rename_i middle
      have prev : i.val-1 < 220 := by omega
      have mono := tally_mono v (Nat.sub_le i.val 1)
      rcases (List.mem_cons.mp h).imp_right (fun h => (List.mem_cons.mp h).imp_right
        fun h => (List.mem_cons.mp h).imp_right fun h => (List.mem_cons.mp h).imp_right
        List.mem_singleton.mp) with rfl|rfl|rfl|rfl|rfl
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_first v _ prev,at_first v _ middle.2]
        exact fun a denied => denied (a.trans mono)
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_second v _ prev,at_second v _ middle.2]
        exact fun a denied => denied (a.trans mono)
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_first v _ prev,at_second v _ middle.2,at_difference]
        exact fun a hit denied => denied (by rw [tally_add v i middle.1 hit];omega)
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_third]
        exact fun a denied => denied (a.trans mono)
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_second v _ prev,at_third,at_difference]
        exact fun a hit denied => denied (by rw [tally_add v i middle.1 hit];omega)
    · cases h
  · split at h
    · rename_i positive
      obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_third,at_difference]
      intro a hit
      have total : tally v i.val ≤ (counted v).card := card_le_card (filter_subset _ _)
      rw [tally_add v i positive hit] at total
      unfold AtMostThree at three
      omega
    · cases h

theorem extend_satisfies (v : Sat.Valuation) (three : AtMostThree v) :
    (extend v).satisfies_fmla assumptions := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp h
    exact comparison_sat _ _ row
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp h
    exact counter_sat _ three _ row

theorem excludes {g : Sat.Fmla} (bound : bounded g=true)
    (refutation : (g.and assumptions).proof Sat.Clause.nil) (v : Sat.Valuation)
    (three : AtMostThree v) : ¬v.satisfies_fmla g := by
  intro geom
  apply refutation (extend v)
  constructor
  intro c hc
  rcases List.mem_append.mp hc with a|a
  · exact (E107SingleObserverCounter.preserve_bounded bound (fun i hi => (original_value v hi).symm) geom).prop c a
  · exact (extend_satisfies v three).prop c a

#print axioms dimensions
#print axioms extend_satisfies
#print axioms excludes
end E107ThreeCrossingCounter
