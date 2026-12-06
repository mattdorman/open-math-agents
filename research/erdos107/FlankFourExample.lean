import FlankFourCapacity

/-! # A 169-crossing placement satisfying the one-flank condition -/
namespace E107FlankFourExample
open Finset Lean Elab Term
open E107ZeroCrossing (Label Wing Extra Ordinary Above Below)
open E107OneCrossing (Crosses crossings mem_crossings FlankOrders otherRank)
open E107MutationSaturation (Point orient)
open E107FlankAgreement (Clear)

private meta def readOld : TermElabM Expr := do
  let d := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok obj := Json.parse (←IO.FS.readFile (d / "wing4_example.json")) | throwError "invalid drawing"
  let .ok rows := obj.getObjValAs? (Array (List Int)) "old" | throwError "old points absent"
  unless rows.size=13 && rows.all (fun p => p.length==2) do throwError "incorrect old points"
  return toExpr (rows.map fun p => (p[0]!,p[1]!))
elab "flankFourOld%" : term => readOld
private def oldPoints : Array (ℤ×ℤ) := flankFourOld%
noncomputable def integerPoint (i : Label) : ℤ×ℤ := if i.val<20 then E107ZeroCrossingSources.coords[i.val]! else oldPoints[i.val-20]!
noncomputable def p (i : Label) : Point := ((integerPoint i).1,(integerPoint i).2)
private noncomputable def D (i j k : Label) : ℤ := ((integerPoint j).1-(integerPoint i).1)*((integerPoint k).2-(integerPoint i).2) -
  ((integerPoint j).2-(integerPoint i).2)*((integerPoint k).1-(integerPoint i).1)
private theorem castD (i j k : Label) : orient (p i) (p j) (p k) = (D i j k : ℝ) := by
  simp only [D,orient,p,Int.cast_sub,Int.cast_mul]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem test : (∀ r : Label, Wing r → 0<D 0 1 r) ∧
    (∀ z : Label, Extra z → D 0 1 z<0) ∧ (∀ r z : Label, Wing r → Extra z →
    ((D 0 r z<0 ∧ 0<D 1 r z) ↔ 6≤r.val)) := by decide +kernel

theorem crossing_iff (r z : Label) (wr : Wing r) (ez : Extra z) : Crosses p r z ↔ 6≤r.val := by
  have up : 0<orient (p 0) (p 1) (p r) := by rw [castD];exact_mod_cast test.1 r wr
  have lo : orient (p 0) (p 1) (p z)<0 := by rw [castD];exact_mod_cast test.2.1 z ez
  rw [Crosses,E107ZeroCrossing.segments_meet_iff up lo]
  change (orient (p 0) (p r) (p z)<0 ∧ 0<orient (p 1) (p r) (p z)) ↔ 6≤r.val
  rw [castD,castD];exact_mod_cast test.2.2 r z wr ez

theorem clear : Clear 4 p := by
  intro z ez
  exact Classical.byContradiction fun hit => (by decide : ¬6≤(4:Label).val)
    ((crossing_iff 4 z (by decide) ez).mp hit)

private def positions : Finset (Label×Label) := univ.filter fun q => 6≤q.1.val ∧ q.1.val<19 ∧ Extra q.2

theorem crossing_count : (crossings p).card = 169 := by
  have positions_eq : crossings p=positions := by
    ext ⟨r,z⟩
    rw [mem_crossings,positions,mem_filter]
    simp only [mem_univ,true_and]
    constructor
    · rintro ⟨wr,ez,hit⟩
      exact ⟨(crossing_iff r z wr ez).mp hit,wr.2,ez⟩
    · rintro ⟨lower,upper,ext⟩
      have wr : Wing r := ⟨by omega,upper⟩
      exact ⟨wr,ext,(crossing_iff r z wr ext).mpr lower⟩
  rw [positions_eq];decide +kernel
private theorem ordinaryZ : ∀ i j k : Label, i≠j → i≠k → j≠k → D i j k≠0 := by decide +kernel
private theorem orderZ : ∀ i j : Label, Wing i → Wing j →
    (i<j → 0<D 0 i j) ∧ (otherRank i<otherRank j → 0<D 1 i j) := by decide +kernel

theorem achieves_capacity : Ordinary p ∧ Above p ∧ Below p ∧ FlankOrders p ∧ Clear 4 p ∧ (crossings p).card=169 := by
  refine ⟨?_,?_,?_,?_,clear,crossing_count⟩
  · intro i j k ij ik jk
    rw [castD];exact_mod_cast ordinaryZ i j k ij ik jk
  · intro r wr
    rw [castD];exact_mod_cast test.1 r wr
  · intro z ez
    rw [castD];exact_mod_cast test.2.1 z ez
  · intro i j wi wj
    constructor
    · intro ij
      rw [castD];exact_mod_cast (orderZ i j wi wj).1 ij
    · intro ij
      rw [castD];exact_mod_cast (orderZ i j wi wj).2 ij

#print axioms achieves_capacity
#print axioms clear
#print axioms crossing_count
end E107FlankFourExample
