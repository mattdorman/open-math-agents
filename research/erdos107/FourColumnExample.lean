import FourColumnGate

/-! # A wall attaining the row-and-column maximum

Labels 20 through 31 reach only flank 4. Label 32 reaches every flank.
The displayed stationary cycle contains three old vertices. -/

namespace E107FourColumnExample
open Lean Elab Term Finset E107FourColumn E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient convex_of_order)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open scoped Classical

private meta def readDrawing : TermElabM (Array (ℤ×ℤ) × (ℤ×ℤ)) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok obj := Json.parse (← IO.FS.readFile (dir / "row_column_example.json")) | throwError "invalid row-and-column drawing"
  let .ok points := obj.getObjValAs? (Array (List Int)) "points" | throwError "missing stationary points"
  let .ok moved := obj.getObjValAs? (List Int) "new_middle" | throwError "missing moved point"
  unless points.size=33 && points.all (fun point => point.length=2) && moved.length=2 do throwError "incorrect dimensions"
  return (points.map fun point => (point[0]!,point[1]!),moved[0]!,moved[1]!)

elab "rowColumnExampleData%" : term => return toExpr (← readDrawing)
private def data : Array (ℤ×ℤ) × (ℤ×ℤ) := rowColumnExampleData%
private def raw (i : Label) := data.1[i.val]!
private def shifted (i : Label) := if i=19 then data.2 else raw i
private def det (q : Label → ℤ×ℤ) (i j k : Label) : ℤ :=
  ((q j).1-(q i).1)*((q k).2-(q i).2) - ((q j).2-(q i).2)*((q k).1-(q i).1)

noncomputable def p (i : Label) : Point := ((raw i).1,(raw i).2)
private theorem castD (i j k : Label) : orient (p i) (p j) (p k)=(det raw i j k:ℝ) := by
  simp only [orient,p,det,Int.cast_sub,Int.cast_mul]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The moving point keeps its abscissa and rises past the open anchor segment. -/
theorem vertical_move :
    (raw 1).1 < (raw 19).1 ∧ (raw 19).1 < (raw 0).1 ∧ (raw 19).1=data.2.1 ∧
    (raw 19).2 < data.2.2 ∧ 0 < det raw 1 19 0 ∧
    ∀ i j : Label, i≠j → (raw i).1≠(raw j).1 := by decide +kernel

/-- The ascending triple comparison covers every unordered triple exactly once. -/
theorem single_change : ∀ i j k : Label, i<j → j<k →
    if i=0 ∧ j=1 ∧ k=19 then det raw i j k*det shifted i j k<0
    else 0<det raw i j k*det shifted i j k := by
  intro i
  fin_cases i <;> as_aux_lemma => decide +kernel

private theorem seed_products : ∀ i j k : Label, i.val<19 → j.val<19 → k.val<19 → referenceTurn coords i j k≠0 →
    0<referenceTurn coords i j k * det raw i j k := by
  intro i
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem matches_seed : E107ZeroCrossingSeed.MatchesSeed p := by
  intro i j k hi hj hk nz
  rw [castD]
  exact_mod_cast seed_products i j k hi hj hk nz

private theorem integer_counts :
    (∀r : Label, Wing r → 0<det raw 0 1 r) ∧ (∀z : Label, Extra z → det raw 0 1 z<0) ∧
    ∀r z : Label, Wing r → Extra z → (det raw 0 r z<0 ∧ 0<det raw 1 r z ↔ r=4 ∨ z=32) := by decide +kernel

theorem hits (r z : Label) (wr : Wing r) (ez : Extra z) : Crosses p r z ↔ r=4 ∨ z=32 := by
  have high : 0<orient (p 0) (p 1) (p r) := by rw [castD]; exact_mod_cast integer_counts.1 r wr
  have low : orient (p 0) (p 1) (p z)<0 := by rw [castD]; exact_mod_cast integer_counts.2.1 z ez
  rw [Crosses,segments_meet_iff high low]
  change orient (p 0) (p r) (p z)<0 ∧ 0<orient (p 1) (p r) (p z) ↔ _
  rw [castD,castD]
  exact_mod_cast integer_counts.2.2 r z wr ez

private def positions : Finset (Label×Label) := univ.filter
  (fun q => Wing q.1 ∧ Extra q.2 ∧ (q.1=4 ∨ q.2=32))

theorem all_twenty_nine : (crossings p).card=29 ∧ Cover p := by
  have equal : crossings p=positions := by
    ext ⟨r,z⟩
    rw [mem_crossings]
    simp only [positions,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨wr,ez,h⟩;exact ⟨wr,ez,(hits r z wr ez).mp h⟩
    · rintro ⟨wr,ez,h⟩;exact ⟨wr,ez,(hits r z wr ez).mpr h⟩
  refine ⟨equal ▸ (by decide +kernel : positions.card=29),32,by decide,?_⟩
  intro r z wr ez off h
  exact ((hits r z wr ez).mp h).resolve_left off

def cycle : Fin 7 → Label := ![2,3,4,0,23,21,20]
theorem displayed_heptagon : ConvexIndependent ℝ (p ∘ cycle) := by
  apply convex_of_order
  have nums : ∀ i j k : Fin 7, i<j → j<k → 0<det raw (cycle i) (cycle j) (cycle k) := by decide +kernel
  intro i j k ij jk
  change 0<orient (p _) (p _) (p _)
  rw [castD]; exact_mod_cast nums i j k ij jk

#print axioms matches_seed
#print axioms vertical_move
#print axioms single_change
#print axioms all_twenty_nine
#print axioms displayed_heptagon
end E107FourColumnExample
