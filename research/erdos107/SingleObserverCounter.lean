import InsertionFormulaMatch
import SingleCrossingInsertion

/-! # Crossings confined to one opposite-side observer

All thirteen old points retain their order at anchor 0. Two implications
per flank-to-old pair mark its observer when its anchor signs disagree.
Pairwise exclusions permit only one marked observer. -/
namespace E107SingleObserverCounter
open E107SingleCrossingCounter (PairIndex physicalCount leftIndex rightIndex Different bounded)
open E107SingleCrossingInsertion (wing old Grid gridCheck values)
open E107ZeroCrossing (Label Wing Extra Ordinary Above Below)
open E107MutationSaturation (Point orient)
open E107NormalizedInsertion (actual)
open E107ManyWedgeCertificate (Atoms atom)
open E107InsertionFormulaMatch (sameRows)
open scoped Classical

def observerIndex (z : ℕ) := 4316+z

def comparisonRows (i : PairIndex) : Sat.Fmla :=
  let a := leftIndex i.val
  let b := rightIndex i.val
  let e := observerIndex (i.val/17)
  [[.neg a,.pos b,.pos e],[.pos a,.neg b,.pos e]]

def exclusionRows : Sat.Fmla := do
  let i ← List.finRange 13
  let j ← List.finRange 13
  if i < j then [[.neg (observerIndex i.val),.neg (observerIndex j.val)]] else []

def assumptions : Sat.Fmla := (List.finRange 221).flatMap comparisonRows ++ exclusionRows

set_option maxRecDepth 10000 in
theorem row_counts : ((List.finRange 221).flatMap comparisonRows).length=442 ∧
    exclusionRows.length=78 ∧ assumptions.length=520 := by decide +kernel

def Active (v : Sat.Valuation) (j : ℕ) : Prop :=
  ∃ i : PairIndex, i.val/17=j ∧ Different v i.val

def AtMostOneActive (v : Sat.Valuation) : Prop :=
  ∀ i j : PairIndex, Different v i.val → Different v j.val → i.val/17=j.val/17

def extend (v : Sat.Valuation) : Sat.Valuation := fun k =>
  if k < physicalCount then v k else Active v (k-4316)

theorem source_value (v : Sat.Valuation) {k : ℕ} (small : k < physicalCount) :
    extend v k ↔ v k := by simp [extend,small]

private theorem left_value (v : Sat.Valuation) (i : PairIndex) :
    extend v (leftIndex i.val) ↔ v (leftIndex i.val) :=
  source_value _ (by unfold leftIndex physicalCount;omega)

private theorem right_value (v : Sat.Valuation) (i : PairIndex) :
    extend v (rightIndex i.val) ↔ v (rightIndex i.val) :=
  source_value _ (by unfold rightIndex leftIndex physicalCount;omega)

private theorem observer_value (v : Sat.Valuation) (z : ℕ) :
    extend v (observerIndex z) ↔ Active v z := by
  have big : ¬4316+z < physicalCount := by unfold physicalCount;omega
  simp [extend,observerIndex,big]

theorem extend_satisfies (v : Sat.Valuation) (one : AtMostOneActive v) :
    (extend v).satisfies_fmla assumptions := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with cmp|pair
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp cmp
    rcases (List.mem_cons.mp h).imp_right List.mem_singleton.mp with rfl|rfl
    · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,left_value,right_value,observer_value]
      exact fun ha hb no => no ⟨i,rfl,fun eq => hb (eq.mp ha)⟩
    · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,left_value,right_value,observer_value]
      exact fun ha hb no => no ⟨i,rfl,fun eq => ha (eq.mpr hb)⟩
  · obtain ⟨j,_,h⟩ := List.mem_flatMap.mp pair
    obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i lt
      obtain rfl := List.mem_singleton.mp h
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,observer_value]
      rintro ⟨i,ij,di⟩ ⟨l,lk,dl⟩
      exact (ne_of_lt lt) (Fin.ext ((ij.symm.trans (one i l di dl)).trans lk))
    · cases h

/-- A geometric prefix only depends on the values of its orientation variables. -/
theorem preserve_bounded {u v : Sat.Valuation} {f : Sat.Fmla} (bound : bounded f=true)
    (agree : ∀ i, i < physicalCount → (u i ↔ v i)) (sat : u.satisfies_fmla f) :
    v.satisfies_fmla f := by
  have sameClause (c : List Sat.Literal) (small : ∀ l∈c,E107SingleCrossingCounter.index l < physicalCount) :
      u.satisfies c → v.satisfies c := by
    induction c with
    | nil => exact id
    | cons l tail ih =>
      have head := small l (.head _)
      intro yes no
      apply ih (fun x hx => small x (.tail _ hx))
      apply yes
      cases l with
      | pos i => exact fun hi => no ((agree _ head).mp hi)
      | neg i => exact (agree _ head).mpr no
  constructor
  exact fun c hc => sameClause c (fun l hl => of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp bound c hc) l hl)) (sat.prop c hc)

def UniqueActiveOld (p : Label → Point) : Prop := ∀ r z s w : Label,
  Wing r → Extra z → ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) →
  Wing s → Extra w → ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p s) (p w)) → z=w

/-- Only the anchor--flank--old triples need be noncollinear for the
crossing flag interpretation. -/
theorem physical_one {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : ∀ r z, Wing r → Extra z → orient (p 0) (p r) (p z)≠0)
    (hi : Above p) (lo : Below p) (one : UniqueActiveOld p) : AtMostOneActive (values vars (actual p)) := by
  have wmem (i : PairIndex) : Wing (wing i) := by unfold Wing wing;dsimp;omega
  have zmem (i : PairIndex) : Extra (old i) := by unfold Extra old;dsimp;omega
  have hit (i : PairIndex) (d : Different (values vars (actual p)) i.val) :
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p (wing i)) (p (old i))) := by
    intro dis
    have eq := (E107ZeroCrossing.zero_crossing_iff (hi _ (wmem i)) (lo _ (zmem i))
      (regular _ _ (wmem i) (zmem i))).mp dis
    apply d
    change (actual p (atom vars (leftIndex i.val))=true ↔ actual p (atom vars (rightIndex i.val))=true)
    rw [(grid i).1,(grid i).2]
    exact ⟨fun h => decide_eq_true (eq.mp (of_decide_eq_true h)),
      fun h => decide_eq_true (eq.mpr (of_decide_eq_true h))⟩
  intro i j a b
  have eq := congrArg Fin.val (one _ _ _ _ (wmem i) (zmem i) (hit i a) (wmem j) (zmem j) (hit j b))
  dsimp [old] at eq
  omega

/-- Attach the one-active-observer block to any verified geometric
prefix. The supplied conclusion can require a stationary witness. -/
theorem force_any_checked {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matchRows : sameRows full (geometry.and assumptions)=true) (grid : gridCheck vars=true)
    (bound : bounded geometry=true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p) (one : UniqueActiveOld p)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  let v := values vars (actual p)
  have regular (r z : Label) (w : Wing r) (e : Extra z) : orient (p 0) (p r) (p z)≠0 :=
    gp 0 r z (by rintro rfl;exact (by decide : ¬Wing 0) w)
      (by rintro rfl;exact (by decide : ¬Extra 0) e)
      (by rintro rfl; have := w.2;unfold Extra at e;omega)
  have active := physical_one (E107SingleCrossingInsertion.grid_of_check grid) p regular hi lo one
  apply E107InsertionFormulaMatch.refutation_from_match matchRows refutation (extend v)
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact (preserve_bounded bound (fun k hk => (source_value v hk).symm) (source absent)).prop c h
  · exact (extend_satisfies v active).prop c h

#print axioms row_counts
#print axioms extend_satisfies
#print axioms preserve_bounded
#print axioms physical_one
#print axioms force_any_checked
end E107SingleObserverCounter
