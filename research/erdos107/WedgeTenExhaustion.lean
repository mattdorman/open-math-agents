import WedgeTenData
import WedgeSevenSearch

/-! # What every remaining heptagon must contain

Mark a sorted quartet if it is nonconvex, or if its old indices belong
to the three prescribed classes in multiplicities two, one and one.
The finite search checks that every seven labels contain a mark. A convex
seven cannot use the first kind, so it must contain the second.
-/
namespace E107WedgeTen
open Lean Elab Term Finset
open E107MutationSaturation (Point orient)
open scoped Classical

abbrev ClassPattern (i j k l : I) : Prop :=
  19 ≤ i.val ∧ j.val < 23 ∧ 23 ≤ k.val ∧ k.val < 26 ∧ 26 ≤ l.val ∧ l.val < 32

private def tailMask : ℕ := 2^32-2^26

private def positiveRows : Array ℕ := Id.run do
  let points := Array.ofFn afterPoint
  let mut table := #[]
  for j in [:33] do
    for i in [:j] do
      let mut r := 0
      for k in [j+1:33] do
        if 0 < zdet points[i]! points[j]! points[k]! then r:=r ||| (1 <<< k)
      table:=table.push r
  return table

private def triangular (n : ℕ) := n*(n-1)/2

private def rejectLayers : Array ℕ := Id.run do
  let ps := positiveRows
  let mut table := #[]
  for k in [:33] do
    for j in [:k] do
      let mut layer := 0
      for i in [:j] do
        let ij:=ps[triangular j+i]!
        let ik:=ps[triangular k+i]!
        let jk:=ps[triangular k+j]!
        let parity:=ij ^^^ ik ^^^ jk
        let exclude:=if ij.testBit k then (2^33-1) ^^^ parity else parity
        let row:=if 19 ≤ i ∧ j < 23 ∧ 23 ≤ k ∧ k < 26 then exclude ||| tailMask else exclude
        layer:=layer ||| (row <<< (33*i))
      table:=table.push layer
  return table

elab "wedgeTenPositive%" : term => return toExpr positiveRows
elab "wedgeTenReject%" : term => return toExpr rejectLayers
private def signs : Array ℕ := wedgeTenPositive%
private def layers : Array ℕ := wedgeTenReject%
private def signRow (i j : I) := signs[triangular j.val+i.val]!
private def flag (i j k : I) := (signRow i j).testBit k.val
private def row (i j k : I) := (layers[triangular k.val+j.val]! >>> (33*i.val)) % 2^33

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem signs_correct : ∀ i j : I, i < j → ∀ k, j < k →
    flag i j k = decide (0 < turn i j k) ∧ turn i j k ≠ 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem marks_correct : ∀ i j : I, i < j → ∀ k, j < k → ∀ l, k < l →
    (row i j k).testBit l.val = true → ClassPattern i j k l ∨
      (flag i j k ^^ flag i j l ^^ flag i k l ^^ flag j k l) = true := by decide +kernel

private theorem parity {a b c d : ℤ} (A : a ≠ 0) (B : b ≠ 0) (C : c ≠ 0) (D : d ≠ 0) :
    ((decide (0<a) ^^ decide (0<b) ^^ decide (0<c) ^^ decide (0<d)) = false) ↔ 0 ≤ a*b*c*d := by
  have sg (v : ℤ) (nz : v ≠ 0) : SignType.sign v = if 0 < v then 1 else -1 := by
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sign_neg h,h.not_gt]
    · simp [sign_pos h,h]
  rw [←not_lt,←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ A,sg _ B,sg _ C,sg _ D]
  by_cases ha : 0<a <;> by_cases hb : 0<b <;> by_cases hc : 0<c <;> by_cases hd : 0<d <;>
    simp [ha,hb,hc,hd]

private theorem pattern_of_mark (i j k l : I) (ij : i < j) (jk : j < k) (kl : k < l)
    (mark : (row i j k).testBit l.val=true)
    (convex : 0 ≤ E107QuartetNecessity.four (pt i) (pt j) (pt k) (pt l)) : ClassPattern i j k l := by
  rcases marks_correct i j ij k jk l kl mark with pattern | odd
  · exact pattern
  unfold E107QuartetNecessity.four at convex
  simp only [cast_turn] at convex
  have good : 0 ≤ turn i j k*turn i j l*turn i k l*turn j k l := by exact_mod_cast convex
  obtain ⟨a,A⟩ := signs_correct i j ij k jk
  obtain ⟨b,B⟩ := signs_correct i j ij l (jk.trans kl)
  obtain ⟨c,C⟩ := signs_correct i k (ij.trans jk) l kl
  obtain ⟨d,D⟩ := signs_correct j k jk l kl
  rw [a,b,c,d,(parity A B C D).mpr good] at odd
  contradiction

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem exhausted : E107WedgeSevenSearch.search row 7 [] (List.finRange 33)=false := by
  decide +kernel

/-- A convex seven in the final drawing contains two labels in 19..22,
one in 23..25 and one in 26..31. -/
theorem required_quartet (S : Finset I) (size : S.card=7)
    (ind : ConvexIndependent ℝ ((↑) : ↥(S.image pt : Set Point) → Point)) :
    ∃ i∈S,∃ j∈S,∃ k∈S,∃ l∈S, i<j ∧ j<k ∧ k<l ∧ ClassPattern i j k l := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,mark⟩:=E107WedgeSevenSearch.marked_quartet row exhausted S size
  have good := E107QuartetNecessity.nonnegative ind (mem_image_of_mem pt hi) (mem_image_of_mem pt hj)
    (mem_image_of_mem pt hk) (mem_image_of_mem pt hl)
  exact ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,pattern_of_mark _ _ _ _ ij jk kl mark good⟩

#print axioms required_quartet
end E107WedgeTen
