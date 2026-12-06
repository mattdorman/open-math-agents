import TwoCrossingFourObservers
import FiniteQuartetExclusion
import ZeroCrossingSegments

/-! The two-crossing stationary conclusion is sharp on the same four
observers. With three crossing segments even retaining all of the original
ten observers can leave every stationary seven nonconvex. -/
namespace E107ThreeCrossingSharp
open Lean Elab Term Finset
open E107MutationSaturation (Point orient)
open E107WedgeTen (I ZPoint afterPoint pt plane zdet wingLabel)
open E107TwoCrossingCones (crossingFlanks)
open scoped Classical

def inserted : ZPoint := (21245254994457449*10^39,7081751664820778*10^39)
noncomputable def newPoint : Point := plane inserted

abbrev L := Fin 30
def retained : Fin 29 → I := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,26,27,28,29,30,31]
def reference : L → ZPoint := Fin.snoc (afterPoint ∘ retained) inserted
elab "threeCrossingCoordinates%" : term => return toExpr (Array.ofFn reference)
private def compact : Array ZPoint := threeCrossingCoordinates%
def coords (i : L) : ZPoint := compact[i.val]!
theorem coordinates_match : ∀ i : L, coords i=reference i := by decide +kernel
noncomputable def stationary (i : L) := plane (coords i)
theorem retained_coordinates (i : Fin 29) : stationary i.castSucc=pt (retained i) := by
  simp only [stationary,coordinates_match,reference,Fin.snoc_castSucc,Function.comp_apply,pt]

theorem inserted_coordinate : stationary (Fin.last 29)=newPoint := by
  simp only [stationary,coordinates_match,reference,Fin.snoc_last,newPoint]

private def tr (i j k : L) := zdet (coords i) (coords j) (coords k)
private def quad (i j k l : L) := tr i j k*tr i j l*tr i k l*tr j k l

private def key (i j : ℕ) := j*(j-1)/2+i
private def positiveRows : Array ℕ := Id.run do
  let mut rs:=#[]
  for j in [:30] do
    for i in [:j] do
      let mut bits:=0
      for k in [j+1:30] do
        if 0<zdet compact[i]! compact[j]! compact[k]! then bits:=bits ||| (1 <<< k)
      rs:=rs.push bits
  return rs
elab "threeCrossingSigns%" : term => return toExpr positiveRows
private def signs : Array ℕ := threeCrossingSigns%
private def bits (i j : L) := signs[key i.val j.val]!
private def flag (i j k : L) := (bits i j).testBit k.val
private def row (i j k : L) : ℕ :=
  let xor := bits i j ^^^ bits i k ^^^ bits j k
  if flag i j k then (2^30-1) ^^^ xor else xor

set_option maxHeartbeats 0 in
private theorem positives : ∀ i j : L, i<j → ∀ k, j<k →
    flag i j k=decide (0 < tr i j k) ∧ tr i j k≠0 := by decide +kernel
private theorem allSet : ∀i : L, (2^30-1 : ℕ).testBit i.val=true := by decide +kernel

private theorem parity {a b c d : ℤ} (A : a ≠ 0) (B : b ≠ 0) (C : c ≠ 0) (D : d ≠ 0) :
    ((decide (0<a) ^^ decide (0<b) ^^ decide (0<c) ^^ decide (0<d)) = false) ↔ 0 ≤ a*b*c*d := by
  have sg (v : ℤ) (nz : v ≠ 0) : SignType.sign v = if 0 < v then 1 else -1 := by
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sign_neg h,h.not_gt]
    · simp [sign_pos h,h]
  rw [←not_lt,←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ A,sg _ B,sg _ C,sg _ D]
  by_cases ha : 0<a <;> by_cases hb : 0<b <;> by_cases hc : 0<c <;> by_cases hd : 0<d <;>
    simp [ha,hb,hc,hd]

private theorem rowBit (i j k l : L) :
    (row i j k).testBit l.val = (flag i j k ^^ flag i j l ^^ flag i k l ^^ flag j k l) := by
  by_cases t : flag i j k = true
  · rw [row,if_pos t,t,Nat.testBit_xor,allSet,Nat.testBit_xor,Nat.testBit_xor]
    change (true ^^ ((flag i j l ^^ flag i k l) ^^ flag j k l)) =
      (true ^^ flag i j l ^^ flag i k l ^^ flag j k l)
    cases flag i j l <;> cases flag i k l <;> cases flag j k l <;> rfl
  · have f := Bool.eq_false_iff.mpr t
    rw [row,if_neg t,f,Nat.testBit_xor,Nat.testBit_xor]
    change ((flag i j l ^^ flag i k l) ^^ flag j k l) =
      (false ^^ flag i j l ^^ flag i k l ^^ flag j k l)
    cases flag i j l <;> cases flag i k l <;> cases flag j k l <;> rfl

private theorem checks (i j : L) (ij : i<j) (k : L) (jk : j<k) (l : L) (kl : k<l)
    (marked : (row i j k).testBit l.val=true) : quad i j k l<0 := by
  obtain ⟨u,U⟩ := positives i j ij k jk
  obtain ⟨v,V⟩ := positives i j ij l (lt_trans jk kl)
  obtain ⟨w,W⟩ := positives i k (lt_trans ij jk) l kl
  obtain ⟨x,X⟩ := positives j k jk l kl
  by_contra! nonneg
  have even := (parity U V W X).mpr nonneg
  rw [←u,←v,←w,←x,←rowBit,marked] at even
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem complete : E107FiniteQuartetExclusion.search row 7 [] (List.finRange 30)=false := by decide +kernel

private theorem injective : Function.Injective stationary := by
  have num : ∀ i j : L, (coords i).1=(coords j).1 → i=j := by decide +kernel
  intro i j eq
  apply num i j
  have h := congrArg Prod.fst eq
  change ((coords i).1 : ℝ)=((coords j).1 : ℝ) at h
  exact_mod_cast h

theorem no_stationary_seven : ¬E107OldChainCriterion.HasSeven (univ.image stationary) := by
  apply E107FiniteQuartetExclusion.no_seven injective (bad:=row) ?_ complete
  intro i j k l ij jk kl marked
  have neg := checks i j ij k jk l kl marked
  unfold E107QuartetNecessity.four stationary
  simp only [E107WedgeTen.cast_det]
  exact_mod_cast neg

private theorem numeric_cross : ∀ i : Fin 17,
    (zdet (afterPoint 0) (afterPoint (wingLabel i)) inserted < 0 ∧
      0 < zdet (afterPoint 1) (afterPoint (wingLabel i)) inserted) ↔ i∈({0,1,2} : Finset (Fin 17)) := by
  decide +kernel

theorem exactly_three : crossingFlanks newPoint = {0,1,2} := by
  ext i
  simp only [crossingFlanks,mem_filter,mem_univ,true_and,newPoint,pt,E107WedgeTen.cast_det]
  exact_mod_cast numeric_cross i

theorem ordinary_insertion :
    orient (pt 0) (pt 1) newPoint < 0 ∧
    (∀ i j : Fin 29, i<j → orient (pt (retained i)) (pt (retained j)) newPoint ≠ 0) := by
  have checked : zdet (afterPoint 0) (afterPoint 1) inserted<0 ∧
    (∀ i j : Fin 29, i<j → zdet (afterPoint (retained i)) (afterPoint (retained j)) inserted ≠ 0) := by decide +kernel
  simp only [newPoint,pt,E107WedgeTen.cast_det]
  refine ⟨by exact_mod_cast checked.1,fun i j ij=>?_⟩
  exact_mod_cast checked.2 i j ij

/-- The geometric crossing test in both the positive theorem and the sharp example. -/
theorem crossing_iff_segment (z : Point) (below : orient (pt 0) (pt 1) z<0) (i : Fin 17) :
    i∈crossingFlanks z ↔ ¬Disjoint (openSegment ℝ (pt 0) (pt 1)) (openSegment ℝ (pt (wingLabel i)) z) := by
  have above : 0<orient (pt 0) (pt 1) (pt (wingLabel i)) := by
    rw [E107WedgeTen.cast_turn]
    exact_mod_cast E107WedgeTen.angular_data.1 i
  simp only [crossingFlanks,mem_filter,mem_univ,true_and]
  exact (E107ZeroCrossing.segments_meet_iff above below).symm

#print axioms no_stationary_seven
#print axioms exactly_three
end E107ThreeCrossingSharp
