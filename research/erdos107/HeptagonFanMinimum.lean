import HeptagonFan
import QuartetNecessity

/-! # Lower bound for positive increasing-triple tests on seven labeled points

Four actual integer configurations and their cyclic or reflected relabelings
rule out every test with at most twelve signs. A failed test is witnessed
by seven points in general position with one point strictly inside a triangle.
Even convex independence in an unspecified order therefore requires thirteen.
-/
namespace E107HeptagonFan.Minimum
open E107MutationSaturation (Point orient)
open E107HeptagonFan (Slot Triple turn)

abbrev Index := Fin 35

/-- The 35 increasing triples in lexicographic order. -/
def triple : Index → Triple := ![
  (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5), (1,3,6), (1,4,5), (1,4,6), (1,5,6), (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6), (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)]

theorem names_increasing :
    (∀ i, (triple i).1 < (triple i).2.1 ∧ (triple i).2.1 < (triple i).2.2) ∧
    (∀ i j : Index, triple i = triple j → i = j) ∧
    (∀ a b c : Slot, a<b → b<c → ∃i, triple i=(a,b,c)) := by decide +kernel

private abbrev ZPoint := ℤ × ℤ

private def drawings : Fin 4 → Slot → ZPoint := ![
  ![(0,0), (2,5), (4,8), (6,18), (8,32), (10,50), (12,72)],
  ![(-25,-12), (11,1), (-2,1), (28,-27), (31,-19), (15,27), (11,31)],
  ![(-7,22), (9,-15), (24,-1), (17,-6), (-5,-23), (-4,-27), (31,-3)],
  ![(-8,-8), (-12,-11), (28,-9), (1,24), (-18,31), (-24,-7), (-18,-22)]]

private structure Witness where
  drawing : Fin 4
  shift : Slot
  reversed : Bool
  quartet : Slot × Slot × Slot × Slot
  defects : List Index

/-- Each row names one drawing, a dihedral relabeling, a nonconvex quartet,
and all negative increasing-triple indices after that relabeling. -/
private def witnesses : List Witness := [
  ⟨0,0,false,(0,1,2,3),[0]⟩,
  ⟨0,1,true,(0,1,2,6),[4]⟩,
  ⟨0,0,true,(0,1,5,6),[14]⟩,
  ⟨0,1,false,(0,1,2,3),[15]⟩,
  ⟨0,2,false,(0,2,3,4),[25]⟩,
  ⟨0,3,false,(0,3,4,5),[31]⟩,
  ⟨0,4,false,(0,4,5,6),[34]⟩,
  ⟨3,0,false,(0,1,2,3),[1,2,3,8,18]⟩,
  ⟨3,1,false,(0,1,2,4),[1,5,16,17,18]⟩,
  ⟨3,0,true,(0,1,2,5),[3,8,11,13,24]⟩,
  ⟨3,2,false,(0,1,2,3),[5,16,19,26,27]⟩,
  ⟨3,3,false,(0,2,3,4),[9,19,26,28,32]⟩,
  ⟨3,5,false,(0,1,4,5),[12,13,24,30,33]⟩,
  ⟨3,4,false,(0,3,4,5),[12,22,28,32,33]⟩,
  ⟨1,0,false,(0,1,2,5),[1,2,5,6,17,18]⟩,
  ⟨1,2,true,(0,1,2,3),[1,2,7,8,17,18]⟩,
  ⟨1,3,true,(0,1,2,4),[1,5,16,17,21,27]⟩,
  ⟨1,6,false,(0,1,2,4),[2,3,8,11,18,21]⟩,
  ⟨1,1,true,(0,1,2,4),[2,3,8,11,23,24]⟩,
  ⟨1,5,false,(0,1,3,5),[3,7,11,13,24,30]⟩,
  ⟨1,1,false,(0,1,2,3),[5,16,17,19,20,27]⟩,
  ⟨1,4,true,(0,2,3,5),[6,9,16,19,26,27]⟩,
  ⟨1,3,false,(0,1,3,4),[9,10,22,28,32,33]⟩,
  ⟨1,2,false,(0,2,3,4),[9,19,26,27,28,29]⟩,
  ⟨1,5,true,(0,1,3,4),[9,20,22,26,28,32]⟩,
  ⟨1,0,true,(0,1,3,5),[10,11,12,13,24,30]⟩,
  ⟨1,4,false,(0,2,4,5),[12,13,22,23,30,33]⟩,
  ⟨1,6,true,(0,2,4,5),[12,22,29,30,32,33]⟩,
  ⟨2,1,true,(0,1,2,3),[1,2,7,8,20,21,22,23,24]⟩,
  ⟨2,2,true,(0,1,2,3),[1,6,7,8,16,17,21,29,30]⟩,
  ⟨2,3,true,(0,1,2,3),[1,6,10,11,16,20,21,26,27]⟩,
  ⟨2,0,false,(0,1,2,3),[2,3,5,6,7,9,10,18,21]⟩,
  ⟨2,4,true,(0,1,2,4),[2,6,9,16,20,23,26,29,32]⟩,
  ⟨2,4,false,(0,1,3,4),[2,6,10,13,22,23,28,29,33]⟩,
  ⟨2,5,false,(0,1,2,5),[3,7,10,13,17,20,23,30,33]⟩,
  ⟨2,6,false,(0,1,2,6),[3,7,11,13,18,21,23,27,29]⟩,
  ⟨2,2,false,(0,1,2,3),[5,6,7,19,20,27,28,29,30]⟩,
  ⟨2,1,false,(0,1,2,3),[5,6,17,18,19,20,21,22,23]⟩,
  ⟨2,0,true,(0,1,2,4),[6,7,8,9,10,11,12,23,24]⟩,
  ⟨2,5,true,(0,2,3,5),[7,10,12,17,20,22,26,29,32]⟩,
  ⟨2,3,false,(0,2,3,4),[9,10,11,19,20,21,28,29,33]⟩,
  ⟨2,6,true,(0,1,3,5),[10,12,21,23,24,27,29,30,32]⟩]

private def coordinates (w : Witness) (i : Slot) : ZPoint :=
  let p := drawings w.drawing (if w.reversed then w.shift - i else i - w.shift)
  (p.1, if w.reversed then -p.2 else p.2)

private def zturn (p : Slot → ZPoint) (t : Triple) :=
  let a := p t.1
  let b := p t.2.1
  let c := p t.2.2
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private def realPoints (p : Slot → ZPoint) (i : Slot) : Point := ((p i).1,(p i).2)

private theorem cast_turn (p : Slot → ZPoint) (t : Triple) :
    turn (realPoints p) t = (zturn p t : ℝ) := by
  simp [turn,orient,zturn,realPoints]

private def zfour (p : Slot → ZPoint) (q : Slot × Slot × Slot × Slot) :=
  let (a,b,c,d) := q
  zturn p (a,b,c) * zturn p (a,b,d) * zturn p (a,c,d) * zturn p (b,c,d)

private def Valid (w : Witness) : Prop :=
  (∀i, zturn (coordinates w) (triple i) ≠ 0 ∧
    (i ∈ w.defects ↔ zturn (coordinates w) (triple i) < 0)) ∧
  zfour (coordinates w) w.quartet < 0

private instance (w : Witness) : Decidable (Valid w) := by unfold Valid; infer_instance

set_option maxHeartbeats 3000000 in
private theorem checked_witnesses : witnesses.all (fun w=>decide (Valid w)) = true := by decide +kernel

private theorem not_convex {p : Slot → ZPoint} {q : Slot × Slot × Slot × Slot}
    (neg : zfour p q < 0) : ¬ConvexIndependent ℝ (realPoints p) := by
  intro convex
  obtain ⟨a,b,c,d⟩ := q
  have mem (i : Slot) : realPoints p i ∈ Set.range (realPoints p) := ⟨i,rfl⟩
  have nonnegative := E107QuartetNecessity.nonnegative convex.range (mem a) (mem b) (mem c) (mem d)
  change 0 ≤ turn (realPoints p) (a,b,c) * turn (realPoints p) (a,b,d) *
    turn (realPoints p) (a,c,d) * turn (realPoints p) (b,c,d) at nonnegative
  simp only [cast_turn,←Int.cast_mul] at nonnegative
  have n : (0:ℤ) ≤ zfour p (a,b,c,d) := by exact_mod_cast nonnegative
  exact neg.not_ge n

/-- Branch on a member of the first unhit row. -/
private def canHit : ℕ → List (List Index) → Bool
  | _, [] => true
  | 0, _::_ => false
  | k+1, r::rs => r.any (fun i=>canHit k (rs.filter fun s=>decide (i∉s)))

private theorem search_complete {k : ℕ} {T : Finset Index} {rs : List (List Index)}
    (size : T.card ≤ k) (hits : ∀r∈rs,∃i∈T,i∈r) : canHit k rs = true := by
  induction k generalizing T rs with
  | zero =>
    have empty : T=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst T
    cases rs with
    | nil => rfl
    | cons r tail => simpa using hits r (by simp)
  | succ k ih =>
    cases rs with
    | nil => rfl
    | cons r tail =>
      obtain ⟨i,used,first⟩ := hits r (by simp)
      apply List.any_eq_true.mpr
      refine ⟨i,first,ih (T:=T.erase i) ?_ ?_⟩
      · rw [Finset.card_erase_of_mem used]; omega
      · intro s hs
        have info := List.mem_filter.mp hs
        obtain ⟨j,hj,js⟩ := hits s (List.mem_cons_of_mem r info.1)
        have ni : i∉s := of_decide_eq_true info.2
        exact ⟨j,Finset.mem_erase.mpr ⟨fun eq=>ni (eq ▸ js),hj⟩,js⟩

set_option maxHeartbeats 3000000 in
private theorem no_twelve : canHit 12 (witnesses.map Witness.defects) = false := by decide +kernel

/-- Any twelve positive tests, even if they only need to imply convexity
in some order, admit an explicit nonconvex general-position realization. -/
theorem short_counterexample (T : Finset Index) (small : T.card ≤ 12) :
    ∃v : Slot → Point, (∀i, turn v (triple i) ≠ 0) ∧
      (∀i∈T, 0 < turn v (triple i)) ∧ ¬ConvexIndependent ℝ v := by
  classical
  have exists_w : ∃w∈witnesses, ∀i∈T,i∉w.defects := by
    by_contra bad
    have hits : ∀r∈witnesses.map Witness.defects,∃i∈T,i∈r := by
      intro r hr
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
      by_contra! misses
      exact bad ⟨w,hw,misses⟩
    have h := search_complete small hits
    rw [no_twelve] at h
    contradiction
  obtain ⟨w,hw,misses⟩ := exists_w
  have valid : Valid w := of_decide_eq_true (List.all_eq_true.mp checked_witnesses _ hw)
  refine ⟨realPoints (coordinates w),?_,?_,not_convex valid.2⟩
  · intro i
    rw [cast_turn]
    exact_mod_cast (valid.1 i).1
  · intro i hi
    have n := lt_of_le_of_ne (le_of_not_gt (fun bad=>misses i hi ((valid.1 i).2.mpr bad))) (valid.1 i).1.symm
    rw [cast_turn]
    exact_mod_cast n

/-- Lower bound for tests over the complete universe of 35 strict signs. -/
theorem minimum (T : Finset Index)
    (sound : ∀v : Slot → Point, (∀i, turn v (triple i) ≠ 0) →
        (∀i∈T, 0 < turn v (triple i)) → ConvexIndependent ℝ v) : 13 ≤ T.card := by
  by_contra! short
  obtain ⟨v,gp,passes,bad⟩ := short_counterexample T (by omega)
  exact bad (sound v gp passes)

/-- A positive test for affine general-position inputs, without prescribing
the output cyclic order. -/
def Sufficient (T : Finset Index) : Prop :=
  ∀v : Slot → Point, (∀i, turn v (triple i) ≠ 0) →
    (∀i∈T, 0 < turn v (triple i)) → ConvexIndependent ℝ v

private def canonicalTest : Finset Index := {0,1,2,3,4,5,9,12,14,15,25,31,34}

private theorem canonical_rows : canonicalTest.card = 13 ∧
    ∀t,∃i∈canonicalTest, triple i = E107HeptagonFan.rows t := by decide +kernel

/-- The fan attains the minimum within the same positive-sign test model
used by the nonconvex controls. -/
theorem sharp : IsLeast {k : ℕ | ∃T : Finset Index, T.card=k ∧ Sufficient T} 13 := by
  constructor
  · refine ⟨canonicalTest,canonical_rows.1,?_⟩
    intro v _ passes
    apply E107HeptagonFan.convex
    intro t
    obtain ⟨i,hi,eq⟩ := canonical_rows.2 t
    rw [←eq]
    exact passes i hi
  · rintro _ ⟨T,rfl,sound⟩
    exact minimum T sound

#print axioms sharp

#print axioms names_increasing
#print axioms short_counterexample
#print axioms minimum
end E107HeptagonFan.Minimum
