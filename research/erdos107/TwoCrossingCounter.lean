import SingleObserverCounter

/-! # A sequential counter for at most two of the 221 crossings

Retain the 4,316 orientation variables, the 221 XOR variables and the
first-prefix indices of the one-crossing test. A second flag for each
of the first 220 prefixes records whether at least two distinct
mismatches have occurred. All Lean variable indices are zero-based. -/
namespace E107TwoCrossingCounter
open E107SingleCrossingCounter (PairIndex physicalCount leftIndex rightIndex differenceIndex prefixIndex
  Different Seen xorRows bounded)
open Finset
open scoped Classical

/-- The second prefix flags have DIMACS indices 4758 through 4977. -/
def secondIndex (i : ℕ) := 4757+i

def counterRows (i : PairIndex) : Sat.Fmla :=
  let d := differenceIndex i.val
  let p := prefixIndex i.val
  let prev := prefixIndex (i.val-1)
  let q := secondIndex i.val
  let earlier := secondIndex (i.val-1)
  (if i.val < 220 then [[.neg d,.pos p]] else []) ++
  (if 0 < i.val ∧ i.val < 220 then
    [[.neg prev,.pos p],[.neg earlier,.pos q],[.neg prev,.neg d,.pos q]] else []) ++
  (if 0 < i.val then [[.neg earlier,.neg d]] else [])

def assumptions : Sat.Fmla :=
  (List.finRange 221).flatMap xorRows ++ (List.finRange 221).flatMap counterRows

set_option maxRecDepth 10000 in
theorem dimensions : ((List.finRange 221).flatMap xorRows).length=884 ∧
    ((List.finRange 221).flatMap counterRows).length=1097 ∧ assumptions.length=1981 ∧
    secondIndex 219+1=4977 := by decide +kernel

noncomputable def mismatches (v : Sat.Valuation) : Finset PairIndex :=
  univ.filter fun i => Different v i.val

def AtMostTwo (v : Sat.Valuation) : Prop := (mismatches v).card ≤ 2

def SeenTwo (v : Sat.Valuation) (i : ℕ) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ i ∧ Different v a ∧ Different v b

/-- Assign true to the second prefix if and only if it contains two
distinct mismatch indices. The other three variable ranges retain
their physical signs or their original XOR/first-prefix meaning. -/
def extend (v : Sat.Valuation) : Sat.Valuation := fun k =>
  if k < physicalCount then v k
  else if k < 4537 then Different v (k-4316)
  else if k < 4757 then Seen v (k-4537) else SeenTwo v (k-4757)

theorem original_value (v : Sat.Valuation) {k : ℕ} (h : k < physicalCount) :
    extend v k ↔ v k := by simp [extend,h]

private theorem at_left (v : Sat.Valuation) (i : PairIndex) :
    extend v (leftIndex i.val) ↔ v (leftIndex i.val) :=
  original_value _ (by unfold physicalCount leftIndex;omega)

private theorem at_right (v : Sat.Valuation) (i : PairIndex) :
    extend v (rightIndex i.val) ↔ v (rightIndex i.val) :=
  original_value _ (by unfold physicalCount rightIndex leftIndex;omega)

private theorem at_difference (v : Sat.Valuation) (i : PairIndex) :
    extend v (differenceIndex i.val) ↔ Different v i.val := by
  have cut : 4316+i.val < 4537 := by omega
  simp [extend,differenceIndex,cut]

private theorem at_prefix (v : Sat.Valuation) (i : ℕ) (h : i < 220) :
    extend v (prefixIndex i) ↔ Seen v i := by
  have a : ¬4537+i < physicalCount := by unfold physicalCount;omega
  have b : ¬4537+i < 4537 := by omega
  have c : 4537+i < 4757 := by omega
  simp [extend,prefixIndex,a,b,c]

private theorem at_second (v : Sat.Valuation) (i : ℕ) :
    extend v (secondIndex i) ↔ SeenTwo v i := by
  have a : ¬4757+i < physicalCount := by unfold physicalCount;omega
  have b : ¬4757+i < 4537 := by omega
  have c : ¬4757+i < 4757 := by omega
  simp [extend,secondIndex,a,b,c]

private theorem xor_sat (v : Sat.Valuation) (i : PairIndex) {c : Sat.Clause} (h : c ∈ xorRows i) :
    (extend v).satisfies c := by
  rcases (List.mem_cons.mp h).imp_right (fun hs => (List.mem_cons.mp hs).imp_right
    fun hs => (List.mem_cons.mp hs).imp_right List.mem_singleton.mp) with rfl|rfl|rfl|rfl <;>
    simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_left,at_right,at_difference,Different] <;> tauto

private theorem three_le {v : Sat.Valuation} {i j k : PairIndex} (ij : i<j) (jk : j<k)
    (a : Different v i.val) (b : Different v j.val) (c : Different v k.val) :
    3 ≤ (mismatches v).card := by
  have sub : ({i,j,k} : Finset PairIndex) ⊆ mismatches v := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_filter.mpr ⟨mem_univ _,a⟩
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_filter.mpr ⟨mem_univ _,b⟩
    obtain rfl := mem_singleton.mp hu
    exact mem_filter.mpr ⟨mem_univ _,c⟩
  simpa [ij.ne,jk.ne,(ij.trans jk).ne] using card_le_card sub

private theorem counter_sat (v : Sat.Valuation) (two : AtMostTwo v) (i : PairIndex)
    {c : Sat.Clause} (h : c ∈ counterRows i) : (extend v).satisfies c := by
  rcases (List.mem_append.mp h).imp_left List.mem_append.mp with (h|h)|h
  · split at h
    · rename_i small
      obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_difference,at_prefix v i.val small]
      exact fun hd no => no ⟨i.val,le_rfl,hd⟩
    · cases h
  · split at h
    · rename_i middle
      have prev : i.val-1 < 220 := by omega
      rcases (List.mem_cons.mp h).imp_right (fun rest => (List.mem_cons.mp rest).imp_right
        List.mem_singleton.mp) with rfl|rfl|rfl
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_prefix v _ prev,at_prefix v _ middle.2]
        rintro ⟨a,h,d⟩ no
        exact no ⟨a,h.trans (Nat.sub_le _ _),d⟩
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_second]
        rintro ⟨a,b,ab,h,da,db⟩ no
        exact no ⟨a,b,ab,h.trans (Nat.sub_le _ _),da,db⟩
      · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_prefix v _ prev,at_difference,at_second]
        rintro ⟨a,h,d⟩ current no
        exact no ⟨a,i.val,by omega,le_rfl,d,current⟩
    · cases h
  · split at h
    · rename_i positive
      obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,at_second,at_difference]
      rintro ⟨a,b,ab,h,da,db⟩ current
      have bi : b < i.val := by omega
      have imposs := three_le (i:=⟨a,by omega⟩) (j:=⟨b,by omega⟩) (k:=i) ab bi da db current
      exact (by decide : ¬(3≤2)) (imposs.trans two)
    · cases h

/-- The actual signs and their two prefix counts satisfy every input
counter clause when at most two of the 221 comparisons differ. -/
theorem extend_satisfies (v : Sat.Valuation) (two : AtMostTwo v) :
    (extend v).satisfies_fmla assumptions := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp h
    exact xor_sat _ _ hc
  · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp h
    exact counter_sat _ two _ hc

/-- A global contradiction with this suffix excludes an at-most-two
valuation of the geometric clauses. -/
theorem excludes {g : Sat.Fmla} (bound : bounded g=true)
    (refutation : (g.and assumptions).proof Sat.Clause.nil) (v : Sat.Valuation)
    (two : AtMostTwo v) : ¬v.satisfies_fmla g := by
  intro hg
  apply refutation (extend v)
  constructor
  intro c hc
  rcases List.mem_append.mp hc with geo|counter
  · exact (E107SingleObserverCounter.preserve_bounded bound (fun i hi => (original_value v hi).symm) hg).prop c geo
  · exact (extend_satisfies v two).prop c counter

#print axioms dimensions
#print axioms extend_satisfies
#print axioms excludes
end E107TwoCrossingCounter
