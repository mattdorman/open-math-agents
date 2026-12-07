import DeletedFlankCrossings

/-! # A 31-point example with ten crossings and two charged incidences

Only the 31 actual coordinates and the exhibited cyclic seven are read.
The ordinary-position, seed-order, angular-order, and incidence claims
are independently checked by integer determinants on these points.
-/
namespace E107DeletedExample
open Lean Elab Term Finset E107DeletedFlank
open E107MutationSaturation (Point orient convex_of_order)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open scoped Classical

private meta def readInput : TermElabM (Array (ℤ×ℤ) × Array Nat) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok d := Json.parse (←IO.FS.readFile (dir / "deleted_flank_eight_example.json")) | throwError "invalid integer example"
  let .ok p := d.getObjValAs? (Array (List Int)) "points" | throwError "missing coordinate list"
  let .ok c := d.getObjValAs? (Array Nat) "cycle" | throwError "missing seven labels"
  unless p.size=31 && p.all (fun x=>x.length=2) && c.size=7 && c.all (· < 31) do
    throwError "expected 31 integer points and seven legal labels"
  return (p.map (fun x=>(x[0]!,x[1]!)),c)

elab "deletedFlankExample%" : term => return toExpr (←readInput)
private def input : Array (ℤ×ℤ) × Array Nat := deletedFlankExample%
private def coord (i : I) := input.1[i.val]!
noncomputable def point (i : I) : Point := (((coord i).1 : ℝ),((coord i).2 : ℝ))
def cycle (i : Fin 7) : I := ⟨input.2[i.val]!%31,by omega⟩
private def D (i j k : I) :=
  ((coord j).1-(coord i).1)*((coord k).2-(coord i).2) -
    ((coord j).2-(coord i).2)*((coord k).1-(coord i).1)

private theorem castD (i j k) : orient (point i) (point j) (point k)=(D i j k : ℝ) := by
  simp only [orient,point,D,Int.cast_mul,Int.cast_sub]

set_option maxHeartbeats 0 in
private theorem general_data : ∀ i j k : I, i≠j → i≠k → j≠k → D i j k≠0 := by
  intro i; fin_cases i <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
private theorem seed_data : ∀ i j k : I, i.val<18 → j.val<18 → k.val<18 →
    referenceTurn coords (full i) (full j) (full k)≠0 →
    0<referenceTurn coords (full i) (full j) (full k) * D i j k := by
  intro i; fin_cases i <;> as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
private theorem order_data :
    (∀ z : I, Old z → D 0 1 z<0) ∧ (∀ r : I, Flank r → 0<D 0 1 r) ∧
    (∀ i j : I, Old i → i<j → 0<D 0 i j) ∧
    (∀ i j k : Fin 7, i<j → j<k → 0<D (cycle i) (cycle j) (cycle k)) ∧
    (∃ j : Fin 7, Old (cycle j)) := by decide +kernel

theorem configuration : Matches point ∧ General point ∧ Opposite point ∧ Sorted point := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k hi hj hk nz; rw [castD]; exact_mod_cast seed_data i j k hi hj hk nz
  · intro i j k ij ik jk; rw [castD]; exact_mod_cast general_data i j k ij ik jk
  · intro z ez; rw [castD]; exact_mod_cast order_data.1 z ez
  · intro i j oi ij; rw [castD]; exact_mod_cast order_data.2.2.1 i j oi ij

private def hits : Finset (I × I) :=
  {(10,18),(11,18),(12,29),(13,29),(14,25),(14,28),(14,29),(14,30),(15,29),(15,30)}

set_option maxHeartbeats 0 in
private theorem hit_data : ∀ r z : I, (r,z)∈hits ↔ Flank r ∧ Old z ∧ D 0 r z<0 ∧ 0<D 1 r z := by
  decide +kernel

private theorem hit_set : crossingPairs point=hits := by
  ext ⟨r,z⟩
  rw [member,hit_data]
  refine and_congr_right (fun fl => and_congr_right fun old => ?_)
  have up : 0<orient (point 0) (point 1) (point r) := by rw [castD]; exact_mod_cast order_data.2.1 r fl
  rw [Cross,E107ZeroCrossing.segments_meet_iff up (configuration.2.2.1 z old)]
  change (orient (point 0) (point r) (point z)<0 ∧ 0<orient (point 1) (point r) (point z)) ↔ _
  rw [castD,castD]
  exact_mod_cast Iff.rfl

/-- The two nonexceptional pairs are listed in the compact 31-point numbering. -/
theorem ten_with_two_charged : (crossingPairs point).card=10 ∧
    crossingPairs point \ exceptions = {(11,18),(13,29)} ∧ (crossingPairs point \ exceptions).card=2 := by
  rw [hit_set]; decide +kernel

theorem exhibited_seven : (∃ j : Fin 7, Old (cycle j)) ∧ ConvexIndependent ℝ (point ∘ cycle) := by
  refine ⟨order_data.2.2.2.2,convex_of_order ?_⟩
  intro i j k ij jk
  change 0<orient (point (cycle i)) (point (cycle j)) (point (cycle k))
  rw [castD]; exact_mod_cast order_data.2.2.2.1 i j k ij jk

#print axioms configuration
#print axioms ten_with_two_charged
#print axioms exhibited_seven
end E107DeletedExample
