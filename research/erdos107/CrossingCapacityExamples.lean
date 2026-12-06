import UnqueriedCrossingPairs
import OneCrossingWall

/-! # Attainment of the twelve- and ten-crossing bounds

Two integral 33-point walls share their anchors, seventeen flanks and
moving point. Their sorted old labels 20 through 32 are independent
choices for the two drawings. Exactly three crossing pairs lie outside
the eleven unused ranks in each. Twelve segments cross in the general
example. Ten cross in the example with an active first twin. The same
explicit seven-label cycle is convex at both endpoints in both examples.
-/
namespace E107CrossingCapacityExamples
open Finset Lean Meta Elab Term
open E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient convex_of_order)
open E107UnqueriedCrossingPairs (exceptionPairs)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open scoped Classical
abbrev ZPoint := ℤ × ℤ

private meta def getPoints (j : Json) (key : String) (n : Nat) : TermElabM (Array ZPoint) := do
  let .ok raw := j.getObjValAs? (Array (List Int)) key | throwError "missing coordinates"
  unless raw.size=n && raw.all (fun p=>p.length==2) do throwError "invalid point count"
  return raw.map fun p=>(p[0]!,p[1]!)

private meta def readPoints (key : String) (n : Nat) : TermElabM (Array ZPoint) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok j := Json.parse (←IO.FS.readFile (dir / "crossing_capacity_walls.json")) | throwError "invalid data"
  if key="10" || key="12" then
    let .ok recd := j.getObjVal? key | throwError "missing example"
    getPoints recd "old" n
  else getPoints j key n

elab "capacityPoints%" key:str n:num : term => do return toExpr (←readPoints key.getString n.getNat)
private def seed : Array ZPoint := capacityPoints% "seed" 19
private def mover : Array ZPoint := capacityPoints% "mover" 2
private def firstOld : Array ZPoint := capacityPoints% "10" 13
private def secondOld : Array ZPoint := capacityPoints% "12" 13

/-- The Boolean case is true for ten and false for twelve crossings. -/
def raw (ten moved : Bool) (i : Label) : ZPoint :=
  if i.val<19 then seed[i.val]!
  else if i=19 then mover[if moved then 1 else 0]!
  else (if ten then firstOld else secondOld)[i.val-20]!

noncomputable def point (ten moved : Bool) (i : Label) : Point := ((raw ten moved i).1,(raw ten moved i).2)
private def det (a b c : ZPoint) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def D (ten moved : Bool) (i j k : Label) : ℤ := det (raw ten moved i) (raw ten moved j) (raw ten moved k)
private theorem castD (ten moved : Bool) (i j k : Label) :
    orient (point ten moved i) (point ten moved j) (point ten moved k)=(D ten moved i j k:ℝ) := by
  simp only [orient,point,D,det,Int.cast_mul,Int.cast_sub]

def seven : Fin 7 → Label := ![0,27,28,29,4,6,7]
def hits (ten : Bool) : Finset (Label × Label) :=
  {(15,27),(15,30),(13,31),(14,31),(15,31),(16,31),(15,32),(16,32)} ∪
  (if ten then {(3,20),(4,20)} else {(11,20),(12,20),(13,20),(14,20)})

private def hitTest (ten : Bool) (r z : Label) : Prop :=
  Wing r ∧ Extra z ∧ D ten false 0 r z<0 ∧ 0<D ten false 1 r z
private instance (ten : Bool) (r z : Label) : Decidable (hitTest ten r z) := by
  unfold hitTest Wing Extra;infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem signs (ten : Bool) :
    (∀ r : Label, Wing r → 0<D ten false 0 1 r) ∧
    (∀ z : Label, Extra z → D ten false 0 1 z<0) ∧
    (∀ z w : Label, Extra z → z<w → 0<D ten false 0 z w) ∧
    (∀ r z, ((r,z)∈hits ten ↔ hitTest ten r z)) := by cases ten <;> decide +kernel

private theorem seed_check : ∀ i : Label, i.val<19 → ∀ j : Label, j.val<19 → ∀ k : Label, k.val<19 →
    referenceTurn coords i j k≠0 → 0<referenceTurn coords i j k * det seed[i.val]! seed[j.val]! seed[k.val]! := by
  decide +kernel

/-- All fixed stationary comparisons agree with the reference order type. -/
theorem matches_seed (ten moved : Bool) : E107ZeroCrossingSeed.MatchesSeed (point ten moved) := by
  intro i j k hi hj hk h
  rw [castD]
  change 0 < (referenceTurn coords i j k : ℝ) * (↑(det (raw ten moved i) (raw ten moved j) (raw ten moved k)):ℝ)
  simp only [raw,if_pos hi,if_pos hj,if_pos hk]
  exact_mod_cast seed_check i hi j hj k hk h

theorem stationary_side (ten : Bool) :
    Above (point ten false) ∧ Below (point ten false) ∧ Ordered (point ten false) := by
  obtain ⟨hi,lo,ranks,_⟩:=signs ten
  refine ⟨?_,?_,?_⟩
  · intro r wr; rw [castD]; exact_mod_cast hi r wr
  · intro z ez; rw [castD]; exact_mod_cast lo z ez
  · intro z w ez zw; rw [castD]; exact_mod_cast ranks z w ez zw

theorem crossing_table (ten : Bool) : crossings (point ten false)=hits ten := by
  ext ⟨r,z⟩
  rw [mem_crossings,(signs ten).2.2.2 r z]
  change (Wing r ∧ Extra z ∧ Crosses (point ten false) r z) ↔
        Wing r ∧ Extra z ∧ D ten false 0 r z<0 ∧ 0<D ten false 1 r z
  constructor
  · rintro ⟨wr,ez,hit⟩
    have h := (segments_meet_iff ((stationary_side ten).1 r wr) ((stationary_side ten).2.1 z ez)).mp hit
    change orient _ _ _<0 ∧ 0<orient _ _ _ at h
    simp only [castD,Int.cast_lt_zero,Int.cast_pos] at h
    exact ⟨wr,ez,h⟩
  · rintro ⟨wr,ez,hit⟩
    refine ⟨wr,ez,(segments_meet_iff ((stationary_side ten).1 r wr) ((stationary_side ten).2.1 z ez)).mpr ?_⟩
    simpa only [E107RealIntervalCoverage.Reaches,castD,Int.cast_lt_zero,Int.cast_pos] using hit

theorem attained (ten : Bool) :
    (crossings (point ten false)).card=(if ten then 10 else 12) ∧
    (crossings (point ten false) \ exceptionPairs).card=3 := by
  rw [crossing_table];cases ten <;> decide +kernel

theorem first_twin_active : Crosses (point true false) 4 20 := by
  have h : ((4:Label),(20:Label))∈crossings (point true false) := by rw [crossing_table];decide +kernel
  exact (mem_crossings.mp h).2.2

private theorem cycle_check : ∀ ten moved i j k, i<j → j<k → 0<D ten moved (seven i) (seven j) (seven k) := by
  decide +kernel

/-- A convex seven at each wall state with three of the thirteen old points. -/
theorem common_cycle (ten moved : Bool) : ConvexIndependent ℝ (point ten moved ∘ seven) := by
  apply convex_of_order
  intro i j k ij jk
  change 0<orient (point ten moved (seven i)) (point ten moved (seven j)) (point ten moved (seven k))
  rw [castD];exact_mod_cast cycle_check ten moved i j k ij jk

#print axioms matches_seed
#print axioms stationary_side
#print axioms crossing_table
#print axioms attained
#print axioms first_twin_active
#print axioms common_cycle
end E107CrossingCapacityExamples
