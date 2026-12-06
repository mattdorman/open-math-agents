import WedgeTenWall

/-! # Exact flank and observer supports at the concentrated wedge

The strong block consists of side labels 2, 3, 5, ..., 18. Every final
heptagon uses a positive triple in this order and a quota-satisfying old
quartet. Every such pair of choices gives a convex seven. The criterion
therefore covers simultaneous deletion of arbitrary flank and old labels.
-/
namespace E107WedgeTen
open Finset Lean Elab Term E107OldChainCriterion E107OpposedTriples
open E107MutationSaturation (Point orient)
open scoped Classical
noncomputable section

def Strong (i : I) : Prop := 2 ≤ i.val ∧ i.val < 19 ∧ i ≠ 4
private instance (i : I) : Decidable (Strong i) := by unfold Strong;infer_instance

def HasFlank (S : Finset I) : Prop :=
  ∃ i∈S,∃ j∈S,∃ k∈S, i<j ∧ j<k ∧ Strong i ∧ Strong j ∧ Strong k ∧ 0<turn i j k

private def quadInteger (i j k l : I) := turn i j k*turn i j l*turn i k l*turn j k l

private def strongRows (points : Array ZPoint) : Array ℕ := Id.run do
  let n:=points.size
  let mut signs:=#[]
  for j in [:n] do
    for i in [:j] do
      let mut mask:=0
      for l in [j+1:n] do
        if 0<zdet points[i]! points[j]! points[l]! then mask:=mask ||| (1 <<< l)
      signs:=signs.push mask
  let mut result := #[]
  for k in [:n] do
    for j in [:k] do
      let mut layer:=0
      for i in [:j] do
        let ij:=signs[j*(j-1)/2+i]!
        let parity:=ij ^^^ signs[k*(k-1)/2+i]! ^^^ signs[k*(k-1)/2+j]!
        let marked:=if ij.testBit k then (2^33-1) ^^^ parity else parity
        let hit:=decide (2 ≤ i ∧ k < 19 ∧ i≠4 ∧ j≠4 ∧ k≠4) && ij.testBit k
        let whole:=if hit then marked ||| (2^32-2^19) else marked
        layer:=layer ||| (whole <<< (33*i))
      result:=result.push layer
  return result

elab "strongFlankRows%" : term => return toExpr (strongRows (Array.ofFn afterPoint))
private def record : Array ℕ := strongFlankRows%
private def row (i j k : I) := (record[k.val*(k.val-1)/2+j.val]! >>> (33*i.val))%2^33

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def positiveMasks (points : Array ZPoint) : Array ℕ := Id.run do
  let mut rows := #[]
  for j in [:points.size] do
    for i in [:j] do
      let mut mask := 0
      for k in [j+1:points.size] do
        if 0 < zdet points[i]! points[j]! points[k]! then mask:=mask ||| (1 <<< k)
      rows:=rows.push mask
  return rows

elab "strongFlankSigns%" : term => return toExpr (positiveMasks (Array.ofFn afterPoint))
private def signs : Array ℕ := strongFlankSigns%
private def flag (i j k : I) := (signs[j.val*(j.val-1)/2+i.val]!).testBit k.val

set_option maxHeartbeats 0 in
private theorem signs_correct : ∀ i j : I, i<j → ∀ k, j<k →
    flag i j k=decide (0<turn i j k) ∧ turn i j k≠0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem marks_correct : ∀ i j : I, i<j → ∀ k,j<k → ∀ l,k<l →
    (row i j k).testBit l.val=true →
    (Strong i ∧ Strong j ∧ Strong k ∧ flag i j k=true) ∨
      (flag i j k ^^ flag i j l ^^ flag i k l ^^ flag j k l)=true := by decide +kernel

private theorem parity {a b c d : ℤ} (A : a≠0) (B : b≠0) (C : c≠0) (D : d≠0) :
    ((decide (0<a) ^^ decide (0<b) ^^ decide (0<c) ^^ decide (0<d))=false) ↔ 0≤a*b*c*d := by
  have sg (v : ℤ) (nz : v≠0) : SignType.sign v = if 0<v then 1 else -1 := by
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sign_neg h,h.not_gt]
    · simp [sign_pos h,h]
  rw [←not_lt,←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ A,sg _ B,sg _ C,sg _ D]
  by_cases ha : 0<a <;> by_cases hb : 0<b <;> by_cases hc : 0<c <;> by_cases hd : 0<d <;>
    simp [ha,hb,hc,hd]

private theorem source_bits (i j : I) (ij : i<j) (k : I) (jk : j<k) (l : I) (kl:k<l)
    (hit:(row i j k).testBit l.val=true) :
    (Strong i ∧ Strong j ∧ Strong k ∧ 0<turn i j k) ∨ quadInteger i j k l<0 := by
  obtain ⟨a,A⟩:=signs_correct i j ij k jk
  rcases marks_correct i j ij k jk l kl hit with pos|odd
  · exact Or.inl ⟨pos.1,pos.2.1,pos.2.2.1,of_decide_eq_true (a ▸ pos.2.2.2)⟩
  right
  obtain ⟨b,B⟩:=signs_correct i j ij l (jk.trans kl)
  obtain ⟨c,C⟩:=signs_correct i k (ij.trans jk) l kl
  obtain ⟨d,D⟩:=signs_correct j k jk l kl
  apply lt_of_not_ge
  intro nonneg
  rw [a,b,c,d,(parity A B C D).mpr nonneg] at odd
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem complete_search : E107WedgeSevenSearch.search row 7 [] (List.finRange 33)=false := by
  decide +kernel

theorem required_flank (S : Finset I) (seven : S.card=7)
    (ind : ConvexIndependent ℝ ((↑) : ↥(S.image pt : Set Point) → Point)) : HasFlank S := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,marked⟩:=E107WedgeSevenSearch.marked_quartet row complete_search S seven
  rcases source_bits i j ij k jk l kl marked with h|bad
  · exact ⟨i,hi,j,hj,k,hk,ij,jk,h⟩
  have test:=E107QuartetNecessity.nonnegative ind (mem_image_of_mem pt hi) (mem_image_of_mem pt hj)
    (mem_image_of_mem pt hk) (mem_image_of_mem pt hl)
  simp only [E107QuartetNecessity.four,cast_turn] at test
  exact False.elim (bad.not_ge (by exact_mod_cast test))

#print axioms required_flank
end
end E107WedgeTen
