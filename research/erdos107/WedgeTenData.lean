import CommonSixObservers
import ThinObserverExample
import OpposedTriples

/-! # A legal angular swap with a single occupied six-cap wedge

The first nineteen vertices are the stationary seed in the published
zero-crossing control. The thirteen new observers and the moving point
are read from the accompanying integer file. All numerical facts below
are reduced on those coordinates in the Lean kernel.
-/
namespace E107WedgeTen
open Lean Elab Term Finset
open E107MutationSaturation (Point orient convex_of_order)
open scoped Classical

abbrev I := Fin 33
abbrev ZPoint := ℤ × ℤ

private meta def readInput : TermElabM (Array ZPoint × ZPoint) := do
  let folder := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok base := Json.parse (←IO.FS.readFile (folder / "thin_observer_points.json")) | throwError "invalid seed"
  let .ok sample := Json.parse (←IO.FS.readFile (folder / "wedge_ten_observers.json")) | throwError "invalid observers"
  let .ok seed := base.getObjValAs? (Array (List Int)) "stationary" | throwError "missing seed"
  let .ok old := sample.getObjValAs? (Array (List Int)) "old" | throwError "missing old points"
  let .ok up := sample.getObjValAs? (List Int) "after_middle" | throwError "missing final point"
  let .ok low := sample.getObjValAs? (List Int) "before_middle" | throwError "missing initial point"
  unless seed.size=32 && old.size=13 && seed.all (fun row=>row.length==2) &&
    old.all (fun row=>row.length==2) && up.length=2 && low.length=2 do
    throwError "unexpected coordinate dimensions"
  let pts := ((seed.extract 0 19 ++ old).push up).map fun row => (row[0]!,row[1]!)
  return (pts,(low[0]!,low[1]!))

elab "wedgeTenDrawing%" : term => return toExpr (←readInput)
private def input : Array ZPoint × ZPoint := wedgeTenDrawing%

def afterPoint (i : I) : ZPoint := input.1[i.val]!
def beforePoint (i : I) : ZPoint := if i=32 then input.2 else afterPoint i
def zdet (a b c : ZPoint) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def turn (i j k : I) := zdet (afterPoint i) (afterPoint j) (afterPoint k)
def beforeTurn (i j k : I) := zdet (beforePoint i) (beforePoint j) (beforePoint k)
def oldLabel (i : Fin 13) : I := ⟨19+i.val,by omega⟩
def wingLabel (i : Fin 17) : I := ⟨2+i.val,by omega⟩
def capLabel (i : Fin 6) : I := ⟨13+i.val,by omega⟩
noncomputable def plane (p : ZPoint) : Point := ((p.1 : ℝ), (p.2 : ℝ))
noncomputable def pt (i : I) := plane (afterPoint i)
noncomputable def priorPt (i : I) := plane (beforePoint i)
noncomputable def commonCap := pt ∘ capLabel
noncomputable def old := pt ∘ oldLabel

theorem cast_det (a b c : ZPoint) : orient (plane a) (plane b) (plane c) = (zdet a b c : ℝ) := by
  simp [plane,orient,zdet]

theorem cast_turn (i j k : I) : orient (pt i) (pt j) (pt k)=(turn i j k : ℝ) :=
  cast_det _ _ _

set_option maxHeartbeats 0 in
private theorem numeric_wedge :
    (∀i j k : Fin 6, i<j → j<k → turn (capLabel i) (capLabel j) (capLabel k)<0) ∧
    (∀i : Fin 6, turn 0 1 (capLabel 5)≤turn 0 1 (capLabel i)) ∧
    (∀i : Fin 13, 0<turn (capLabel 3) (capLabel 4) (oldLabel i) ∧
      0<turn (capLabel 4) (capLabel 5) (oldLabel i) ∧ turn 0 1 (oldLabel i)<0) := by decide +kernel

/-- All thirteen, including the failing ten, occupy the wedge with first
edge 3 at the minimum of the very same clockwise cap. -/
theorem common_wedge :
    E107StationaryChains.Negative commonCap ∧
    (∀ i, orient (pt 0) (pt 1) (commonCap 5) ≤ orient (pt 0) (pt 1) (commonCap i)) ∧
    ∀ j, E107CommonSixCap.InWedge commonCap 5 0 (old j) ∧ orient (pt 0) (pt 1) (old j)<0 := by
  obtain ⟨shape,lowest,out⟩:=numeric_wedge
  refine ⟨?_,?_,?_⟩
  · intro i j k ij jk
    change orient (pt _) (pt _) (pt _) < 0
    rw [cast_turn];exact_mod_cast shape i j k ij jk
  · intro i
    change orient (pt _) (pt _) (pt _) ≤ orient (pt _) (pt _) (pt _)
    rw [cast_turn,cast_turn]; exact_mod_cast lowest i
  · intro j
    change (0<orient (pt (capLabel 3)) (pt (capLabel 4)) (pt (oldLabel j)) ∧
      0<orient (pt (capLabel 4)) (pt (capLabel 5)) (pt (oldLabel j))) ∧ _
    simp only [old,Function.comp_apply,cast_turn]
    exact_mod_cast (And.intro (And.intro (out j).1 (out j).2.1) (out j).2.2)

set_option maxHeartbeats 0 in
theorem angular_data :
    (∀i, 0<turn 0 1 (wingLabel i)) ∧
    (∀i j, i<j → 0<turn 0 (wingLabel i) (wingLabel j)) ∧
    (∀i j, i<j → 0<turn 1 (wingLabel (Equiv.swap (2:Fin 17) 3 i))
      (wingLabel (Equiv.swap (2:Fin 17) 3 j))) ∧
    (∀ i : Fin 6, capLabel i≠wingLabel 2 ∧ capLabel i≠wingLabel 3) ∧
    (∀ i : Fin 13,∀j : Fin 17, ¬(turn 0 (wingLabel j) (oldLabel i)<0 ∧
      0<turn 1 (wingLabel j) (oldLabel i))) := by decide +kernel

set_option maxHeartbeats 0 in
theorem vertical_data :
    (∀i j : I,(afterPoint i).1=(afterPoint j).1 → i=j) ∧
    (beforePoint 32).1=(afterPoint 32).1 ∧ (beforePoint 32).2<(afterPoint 32).2 ∧
    (afterPoint 1).1 < (afterPoint 32).1 ∧ (afterPoint 32).1 < (afterPoint 0).1 ∧
    (∀i j k : I,i<j → j<k →
      if i=0 ∧ j=1 ∧ k=32 then beforeTurn i j k*turn i j k<0
      else 0<beforeTurn i j k*turn i j k) := by decide +kernel

def beforeSeven : Fin 7 → I := ![0,19,20,21,22,1,32]
set_option maxHeartbeats 0 in
private theorem old_positive : ∀ i j k : Fin 7,i<j → j<k →
    0 < beforeTurn (beforeSeven i) (beforeSeven j) (beforeSeven k) := by decide +kernel

/-- This disappearing set already belongs to the five-observer restriction. -/
theorem old_heptagon : ConvexIndependent ℝ (priorPt ∘ beforeSeven) := by
  apply convex_of_order
  intro i j k ij jk
  change 0 < orient (plane _) (plane _) (plane _)
  rw [cast_det]; exact_mod_cast old_positive i j k ij jk

theorem points_injective : Function.Injective pt := by
  intro i j eq
  apply vertical_data.1
  have same := congrArg Prod.fst eq
  change ((afterPoint i).1 : ℝ)=((afterPoint j).1 : ℝ) at same
  exact_mod_cast same

#print axioms common_wedge
#print axioms angular_data
#print axioms vertical_data
#print axioms old_heptagon
end E107WedgeTen
