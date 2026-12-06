import SingleObserverCounter
import OneOldColumn
import FlankAgreement

/-! # Crossings supported on one named flank and one old observer

The old points are sorted at anchor zero. Every flank other than 4 can cross only
at a single, shared old observer. Crossings at 4 require no restriction. -/

namespace E107FourColumn
open Finset E107ZeroCrossing E107OneCrossing
open E107JointInsertion (Rule)
open E107MutationSaturation (Point orient)
open E107SingleCrossingCounter (PairIndex physicalCount leftIndex rightIndex bounded)
open E107SingleCrossingInsertion (Grid gridCheck values wing old)
open E107SingleObserverCounter (observerIndex exclusionRows preserve_bounded)
open E107ManyWedgeCertificate (Atoms atom)
open E107NormalizedInsertion (actual)
open scoped Classical

def Cover {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Label → V) : Prop :=
  ∃ e, Extra e ∧ ∀ r z, Wing r → Extra z → r≠4 → Crosses p r z → z=e

def pairRows (i : PairIndex) : Sat.Fmla :=
  let a := leftIndex i.val
  let b := rightIndex i.val
  [.neg a,.pos b] :: (if wing i=4 then [] else
    [[.pos a,.neg b,.pos (observerIndex (i.val/17))]])

def assumptions : Sat.Fmla := (List.finRange 221).flatMap pairRows ++ exclusionRows

set_option maxRecDepth 12000 in
theorem row_count : assumptions.length=507 := by decide +kernel

def extend (v : Sat.Valuation) (e : ℕ) : Sat.Valuation := fun k =>
  if k<physicalCount then v k else k=observerIndex e

private theorem physical_value (v : Sat.Valuation) (e : ℕ) {k : ℕ} (small : k<physicalCount) :
    extend v e k ↔ v k := by simp [extend,small]

private theorem marker (v : Sat.Valuation) (e j : ℕ) :
    extend v e (observerIndex j) ↔ j=e := by
  simp [extend,observerIndex]

private theorem extends_rows (v : Sat.Valuation) (e : ℕ)
    (gap : ∀ i : PairIndex,v (leftIndex i.val) → v (rightIndex i.val))
    (marked : ∀ i : PairIndex, wing i≠4 → ¬v (leftIndex i.val) → v (rightIndex i.val) → i.val/17=e) :
    (extend v e).satisfies_fmla assumptions := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with hp|he
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp hp
    have al : extend v e (leftIndex i.val) ↔ v (leftIndex i.val) :=
      physical_value _ _ (by unfold leftIndex physicalCount;omega)
    have bl : extend v e (rightIndex i.val) ↔ v (rightIndex i.val) :=
      physical_value _ _ (by unfold rightIndex leftIndex physicalCount;omega)
    rcases List.mem_cons.mp member with rfl|rest
    · simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,al,bl]
      exact fun a notB => notB (gap i a)
    · split at rest
      · cases rest
      · rename_i outside
        obtain rfl := List.mem_singleton.mp rest
        simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,al,bl,marker]
        exact fun notA b no => no (marked i outside notA b)
  · obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,member⟩ := List.mem_flatMap.mp rest
    split at member
    · rename_i lt
      obtain rfl := List.mem_singleton.mp member
      simp only [Sat.Valuation.satisfies,Sat.Valuation.neg,marker]
      intro l r
      exact (ne_of_lt lt) (Fin.ext (l.trans r.symm))
    · cases member

private theorem physical_rows {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (gp : Ordinary p) (hi : Above p) (lo : Below p) {e : Label} (ee : Extra e)
    (cover : ∀ r z, Wing r → Extra z → r≠4 → Crosses p r z → z=e) :
    (extend (values vars (actual p)) (e.val-20)).satisfies_fmla assumptions := by
  have wr (i : PairIndex) : Wing (wing i) := by unfold Wing wing;dsimp;omega
  have ez (i : PairIndex) : Extra (old i) := by unfold Extra old;dsimp;omega
  apply extends_rows
  · intro i left
    change actual p (atom vars (leftIndex i.val))=true at left
    change actual p (atom vars (rightIndex i.val))=true
    rw [(grid i).1] at left
    rw [(grid i).2]; apply decide_eq_true
    have pos : 0<orient (p 0) (p (wing i)) (p (old i)) := of_decide_eq_true left
    have above := hi (wing i) (wr i)
    have below := lo (old i) (ez i)
    have delta : orient (p 1) (p (wing i)) (p (old i)) - orient (p 0) (p (wing i)) (p (old i)) =
      orient (p 0) (p 1) (p (wing i)) - orient (p 0) (p 1) (p (old i)) := by unfold orient;ring
    change 0<orient (p 1) (p (wing i)) (p (old i))
    linarith
  · intro i outside left right
    have hit : Crosses p (wing i) (old i) := by
      by_contra missing
      have eq := agrees_away gp hi lo (wr i) (ez i) missing
      apply left
      change actual p (atom vars (rightIndex i.val))=true at right
      change actual p (atom vars (leftIndex i.val))=true
      rw [(grid i).2] at right
      rw [(grid i).1]
      exact decide_eq_true (eq.mpr (of_decide_eq_true right))
    have same := congrArg Fin.val (cover _ _ (wr i) (ez i) outside hit)
    dsimp [old] at same
    omega

theorem force_any {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (shape : E107InsertionFormulaMatch.sameRows full (geometry.and assumptions)=true) (grid : gridCheck vars=true)
    (bound : bounded geometry=true) (unsat : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p) (only : Cover p)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  obtain ⟨e,ee,cover⟩ := only
  let v := values vars (actual p)
  apply E107InsertionFormulaMatch.refutation_from_match shape unsat (extend v (e.val-20))
  constructor
  intro c hc
  rcases List.mem_append.mp hc with hg|ha
  · exact (preserve_bounded bound (fun i h => (physical_value v _ h).symm) (source absent)).prop c hg
  · exact (physical_rows (E107SingleCrossingInsertion.grid_of_check grid) p gp hi lo ee cover).prop c ha

theorem cover_comp {p : Label → Point} (π : Equiv.Perm Label) (fixes : FixesSeed π)
    (only : Cover p) : Cover (p ∘ π) := by
  obtain ⟨e,ee,off⟩ := only
  refine ⟨π.symm e,(old_iff fixes _).mp (by simpa using ee),?_⟩
  intro r z wr ez ne hit
  apply π.injective
  rw [π.apply_symm_apply]
  apply off r (π z) wr ((old_iff fixes _).mpr ez) ne
  simpa only [Crosses,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
    fixes r (lt_trans wr.2 (by decide))] using hit

/-- Thirteen places in the flank row and seventeen in the old column
share their one intersection. -/
theorem capacity {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Label → V)
    (only : Cover p) : (crossings p).card ≤ 29 := by
  obtain ⟨e,ee,off⟩ := only
  let row := ({4} : Finset Label) ×ˢ ((univ.filter Extra).erase e)
  let column := (univ.filter Wing) ×ˢ ({e} : Finset Label)
  have inner : crossings p ⊆ row ∪ column := by
    rintro ⟨r,z⟩ hit
    obtain ⟨wr,ez,cross⟩ := mem_crossings.mp hit
    by_cases ze : z=e
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,wr⟩,mem_singleton.mpr ze⟩)
    · have rf : r=4 := Classical.byContradiction fun outside => ze (off r z wr ez outside cross)
      exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr rf,mem_erase.mpr
        ⟨ze,mem_filter.mpr ⟨mem_univ _,ez⟩⟩⟩)
  have oldCount : (univ.filter Extra).card=13 := by decide +kernel
  have flankCount : (univ.filter Wing).card=17 := by decide +kernel
  have nr : row.card=12 := by
    simp only [row,card_product,card_singleton,one_mul,card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,ee⟩),oldCount]
  have nc : column.card=17 := by simp [column,flankCount]
  exact (card_le_card inner).trans (by simpa only [nr,nc] using card_union_le row column)

#print axioms capacity
#print axioms row_count
#print axioms force_any
#print axioms cover_comp
end E107FourColumn
