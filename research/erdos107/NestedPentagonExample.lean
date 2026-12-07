import NestedAnchorObstruction
import OneCrossingWall

/-! # An intermediate-crossing configuration with no anchored heptagon

The stationary seed has residual signature zero. Its thirteen opposite
vertices and the post-wall mover form a strictly nested sequence of
triangles on the anchor segment. A positive seven uses three old points,
and every convex seven omits at least one of the anchors.
-/
namespace E107NestedPentagonExample
open Finset Lean Elab Term
open E107MutationSaturation (Point orient convex_of_order)
open E107SeedFamily (I)
open E107SeedRepair (Fits)
open E107SeedGuardCensus (decode encode)
open E107ZeroCrossing (Label Wing Extra)
open E107OneCrossing (Crosses crossings mem_crossings)
open E107OldChainCriterion (HasSeven)
open E107QuartetNecessity (four)
open scoped Classical

private meta def readFixture : TermElabM (Array (ℤ×ℤ) × (ℤ×ℤ)) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok j := Json.parse (←IO.FS.readFile (dir / "nested_pentagon_wall.json"))
    | throwError "invalid nested wall"
  let .ok coords := j.getObjValAs? (Array (List Int)) "points" | throwError "missing vertices"
  let .ok low := j.getObjValAs? (List Int) "before" | throwError "missing moving point"
  unless coords.size=33 && coords.all (fun p=>p.length=2) && low.length=2 do throwError "invalid point dimensions"
  return (coords.map (fun v=>(v[0]!,v[1]!)),(low[0]!,low[1]!))

elab "nestedWall%" : term => do return toExpr (←readFixture)
private def input : Array (ℤ×ℤ) × (ℤ×ℤ) := nestedWall%
def raw (moved : Bool) (i : Label) : ℤ×ℤ := if moved=false ∧ i=19 then input.2 else input.1[i.val]!
noncomputable def point (moved : Bool) (i : Label) : Point := ((raw moved i).1,(raw moved i).2)
def seedLabel (i : I) : Label := Fin.castAdd 14 i
def extraLabel (i : Fin 14) : Label := Fin.natAdd 19 i
noncomputable def seed : I→Point := point true ∘ seedLabel
noncomputable def extras := Set.range (point true ∘ extraLabel)

def D (moved : Bool) (i j k : Label) := E107GuardedModels.zdet (raw moved i) (raw moved j) (raw moved k)
theorem castD (moved : Bool) (i j k : Label) :
    orient (point moved i) (point moved j) (point moved k)=(D moved i j k:ℝ) := by
  simp only [orient,point,D,E107GuardedModels.zdet,Int.cast_mul,Int.cast_sub]

private def scale : ℤ := 115387473755066834843431158205618320993971655483402934209368665106410947338121383434553502502671730620704280964759552

private theorem scaled : ∀ i : I, raw true (seedLabel i) =
    (scale*(E107GuardedModels.integerSeed 0 i).1,scale*(E107GuardedModels.integerSeed 0 i).2) := by decide +kernel

private theorem seed_at (i : I) : seed i =
    ((scale:ℝ)*(E107GuardedModels.plane 0 i).1,(scale:ℝ)*(E107GuardedModels.plane 0 i).2) := by
  simp only [seed,Function.comp_apply,point,scaled,E107GuardedModels.plane,Int.cast_mul]

theorem fits_zero : Fits seed (decode 0) := by
  have code : E107GuardedModels.code 0=0 := by decide +kernel
  have fixedFit := E107GuardedModels.fits 0
  rw [code] at fixedFit
  intro i j k nz
  have s:=fixedFit i j k nz
  have eq : orient (seed i) (seed j) (seed k) = (scale:ℝ)^2 *
      orient (E107GuardedModels.plane 0 i) (E107GuardedModels.plane 0 j) (E107GuardedModels.plane 0 k) := by
    rw [seed_at,seed_at,seed_at];unfold orient;ring
  have pos : 0 < (scale:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast (show (0:ℤ)<scale by decide))
  rw [eq]
  cases e : E107SeedRepair.expected (decode 0) i j k
  · rw [e] at s;exact mul_neg_of_pos_of_neg pos s
  · rw [e] at s;exact mul_pos pos s

theorem residual : encode (decode 0) ∈ E107ChordCensus.noHexCodes := by decide +kernel

theorem no_seed_hex : ¬E107ChordCensus.AnchoredHex seed :=
  ((E107ChordCensus.both_absent_iff fits_zero).mpr residual).2

def seven : Fin 7→Label := ![2,3,5,1,20,21,22]
def crossedFlanks : Finset Label := insert 4 (univ.filter fun (i : Label) => 6 ≤ i.val ∧ i.val < 19)

private def insideZ (i j : Fin 14) : Prop :=
  0 < D true 1 0 (extraLabel i) ∧ 0 < D true 0 (extraLabel j) (extraLabel i) ∧
  0 < D true (extraLabel j) 1 (extraLabel i)
private instance (i j : Fin 14) : Decidable (insideZ i j) := by unfold insideZ;infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

private theorem numeric :
    (∀ i : Fin 14, D true 0 1 (extraLabel i)<0) ∧
    (∀ i j : Fin 14, i<j → insideZ i j) ∧
    (∀ moved i j k, i<j → j<k → 0 < D moved (seven i) (seven j) (seven k)) ∧
    (∀ r : Label, Wing r → 0 < D true 0 1 r) ∧
    (∀ r z, Wing r → Extra z → ((D true 0 r z<0 ∧ 0<D true 1 r z) ↔ r∈crossedFlanks)) ∧
    (∀ r∈crossedFlanks, Wing r) := by decide +kernel

/-- For increasing extra labels the earlier point is strictly inside the
triangle on the two anchors and the later point. Label 19 is the mover. -/
theorem nested (i j : Fin 14) (ij : i<j) :
    0<orient (point true 1) (point true 0) (point true (extraLabel i)) ∧
    0<orient (point true 0) (point true (extraLabel j)) (point true (extraLabel i)) ∧
    0<orient (point true (extraLabel j)) (point true 1) (point true (extraLabel i)) := by
  simp only [castD,Int.cast_pos]
  exact numeric.2.1 i j ij

private theorem negative_lt (i j : Fin 14) (ij : i<j) :
    four (seed 0) (seed 1) (point true (extraLabel j)) (point true (extraLabel i))<0 := by
  have lo (k : Fin 14) : orient (seed 0) (seed 1) (point true (extraLabel k))<0 := by
    change orient (point true 0) (point true 1) _<0
    rw [castD];exact_mod_cast numeric.1 k
  obtain ⟨_,c,a⟩:=nested i j ij
  have neg : orient (seed 1) (point true (extraLabel j)) (point true (extraLabel i))<0 := by
    rw [show orient (seed 1) (point true (extraLabel j)) (point true (extraLabel i)) =
      -orient (point true (extraLabel j)) (seed 1) (point true (extraLabel i)) by unfold orient;ring]
    exact neg_neg_of_pos a
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg (lo j) (lo i)) c) neg

private theorem negatives : ∀ x∈extras, ∀ y∈extras, x≠y → four (seed 0) (seed 1) x y<0 := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  have different : i≠j := fun h => ne (congrArg (point true ∘ extraLabel) h)
  rcases lt_or_gt_of_ne different with fwd | back
  · rw [show four (seed 0) (seed 1) ((point true ∘ extraLabel) i) ((point true ∘ extraLabel) j)=
      four (seed 0) (seed 1) ((point true ∘ extraLabel) j) ((point true ∘ extraLabel) i) by unfold four orient;ring]
    exact negative_lt i j fwd
  · exact negative_lt j i back

theorem common_cycle (moved : Bool) : ConvexIndependent ℝ (point moved ∘ seven) := by
  apply convex_of_order
  intro i j k ij jk
  change 0<orient (point moved (seven i)) (point moved (seven j)) (point moved (seven k))
  rw [castD];exact_mod_cast numeric.2.2.1 moved i j k ij jk

theorem has_seven (moved : Bool) : HasSeven (univ.image (point moved)) := by
  have ind:=common_cycle moved
  refine ⟨univ.image (point moved ∘ seven),?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    exact mem_image_of_mem _ (mem_univ (seven i))
  · rw [card_image_of_injective _ ind.injective,card_univ,Fintype.card_fin]
  · have ranges : (univ.image (point moved ∘ seven) : Set Point) = Set.range (point moved ∘ seven) := by simp [Function.comp_def]
    rw [ranges];exact ind.range

private theorem partition (i : Label) : point true i ∈ Set.range seed ∪ extras := by
  exact Fin.addCases (m:=19) (n:=14) (motive:=fun i=>point true i∈Set.range seed ∪ extras)
    (fun j=>Or.inl ⟨j,rfl⟩) (fun j=>Or.inr ⟨j,rfl⟩) i

private theorem distinct_anchors : seed 0≠seed 1 := by
  intro eq
  have diff : (raw true 0).1≠(raw true 1).1 := by decide +kernel
  have h:=congrArg Prod.fst eq
  change ((raw true 0).1:ℝ)=((raw true 1).1:ℝ) at h
  exact diff (by exact_mod_cast h)

/-- This actual 33-point endpoint contains a convex seven, and every such
seven omits at least one anchor. -/
theorem post_obstruction : HasSeven (univ.image (point true)) ∧
    ∀ H⊆univ.image (point true), H.card=7 →
      ConvexIndependent ℝ ((↑) : ↥(H : Set Point)→Point) → ¬(point true 0∈H ∧ point true 1∈H) := by
  refine ⟨has_seven true,?_⟩
  intro H subset size ind
  apply E107NestedAnchor.no_both_in_set distinct_anchors no_seed_hex negatives size _ ind
  intro a ha
  obtain ⟨i,_,rfl⟩:=mem_image.mp (subset ha)
  exact partition i

theorem crossing_count : (crossings (point true)).card=182 := by
  have rows : crossings (point true)=crossedFlanks ×ˢ (univ.filter Extra) := by
    ext ⟨r,z⟩
    simp only [mem_crossings,mem_product,mem_filter,mem_univ,true_and]
    have criterion (wr : Wing r) (ez : Extra z) : Crosses (point true) r z ↔ r∈crossedFlanks := by
      have hi : 0<orient (point true 0) (point true 1) (point true r) := by
        rw [castD];exact_mod_cast numeric.2.2.2.1 r wr
      have ej : ∃ i : Fin 14, extraLabel i=z := by
        exact (by decide +kernel : ∀ (z : Label), Extra z → ∃ i : Fin 14, extraLabel i=z) z ez
      obtain ⟨i,rfl⟩:=ej
      have lo : orient (point true 0) (point true 1) (point true (extraLabel i))<0 := by
        rw [castD];exact_mod_cast numeric.1 i
      rw [Crosses,E107ZeroCrossing.segments_meet_iff hi lo]
      simp only [E107RealIntervalCoverage.Reaches,castD,Int.cast_lt_zero,Int.cast_pos]
      exact numeric.2.2.2.2.1 r _ wr ez
    constructor
    · rintro ⟨wr,ez,hit⟩;exact ⟨(criterion wr ez).mp hit,ez⟩
    · rintro ⟨h,ez⟩
      have wr:=numeric.2.2.2.2.2 r h
      exact ⟨wr,ez,(criterion wr ez).mpr h⟩
  rw [rows,card_product];decide +kernel

#print axioms fits_zero
#print axioms residual
#print axioms no_seed_hex
#print axioms nested
#print axioms common_cycle
#print axioms post_obstruction
#print axioms crossing_count
end E107NestedPentagonExample
