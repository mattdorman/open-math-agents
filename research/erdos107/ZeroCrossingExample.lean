import ZeroCrossingData
import ZeroCrossingGeometry
import WedgeTenWall

/-! # An ordinary real wall realizing the zero-crossing seed

The endpoints are the published integer drawings of the thirteen
concentrated observers. Relabel the moving point as 19 and place the
labels in increasing horizontal rank to obtain a real single wall.
-/
namespace E107ZeroCrossingExample
open Finset E107ZeroCrossing E107WallInterpolation E107RationalWall E107RealWallEdge
open E107MutationSaturation (Point orient)
open E107ManyWedgeCertificate (coordinate referenceTurn)
open E107WedgeTen (beforePoint afterPoint beforeTurn zdet pt priorPt plane)
open scoped Classical

/-- Certificate labels in the original 33-point drawing. -/
def original (i : Label) : Label :=
  if i.val<19 then i else if i=19 then 32 else ⟨i.val-1,by have := i.isLt; omega⟩

private def rawAt (i : Label) : Label :=
  ![2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18,1,32,0,19,20,21,22,23,24,25,26,27,28,29,30,31] i

private def slot (i : Label) : Label :=
  ![19,17,0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31,32] i

set_option maxHeartbeats 0 in
private theorem indices :
    (∀ i j : Label, slot i=slot j → i=j) ∧ (∀ i j : Label, rawAt i=rawAt j → i=j) ∧
    (∀ i, rawAt (slot i)=original i) ∧ (∀ i j : Label, i<j → (afterPoint (rawAt i)).1<(afterPoint (rawAt j)).1)
    := by decide +kernel

def embed : Label ↪ Label := ⟨slot,fun _ _ => indices.1 _ _⟩
private def ranks : Label ↪ Label := ⟨rawAt,fun _ _ => indices.2.1 _ _⟩
noncomputable def x (i : Label) : ℝ := ((afterPoint (rawAt i)).1 : ℝ)
noncomputable def y (i : Label) : ℝ := ((beforePoint (rawAt i)).2 : ℝ)
noncomputable def v : ℝ := ((afterPoint 32).2 : ℝ)

private theorem oldX (i : Label) : (beforePoint i).1=(afterPoint i).1 := by
  by_cases eq : i=32
  · exact eq ▸ E107WedgeTen.vertical_data.2.1
  · simp [beforePoint,eq]

private theorem oldAt (i : Label) : place x y i=priorPt (rawAt i) := by
  apply Prod.ext
  · change ((afterPoint (rawAt i)).1 : ℝ) = ((beforePoint (rawAt i)).1 : ℝ)
    exact_mod_cast (oldX _).symm
  · rfl

private theorem newAt (i : Label) : place x (height (embed 19) true (x,y,v)) i=pt (rawAt i) := by
  apply Prod.ext
  · rfl
  · by_cases eq : i=embed 19
    · subst i
      simp only [place,height,and_self,if_true,pt,plane,v,show rawAt (embed 19)=32 by decide +kernel]
    · have diff : rawAt i≠32 := fun bad => eq (indices.2.1 _ _ (bad.trans
          (show rawAt (embed 19)=32 by decide +kernel).symm))
      simp [place,height,eq,pt,plane,y,beforePoint,diff]

private theorem preCast (i j k : Label) :
    orient (priorPt i) (priorPt j) (priorPt k) = (beforeTurn i j k : ℝ) := E107WedgeTen.cast_det _ _ _

private def productTurn (i j k : Label) := beforeTurn i j k * E107WedgeTen.turn i j k

private def correct (i j k : Label) : Prop :=
  if ({i,j,k} : Finset Label)={1,32,0} then productTurn i j k<0 else 0<productTurn i j k

set_option maxHeartbeats 0 in
private theorem sorted_triple : ∀ i j k : Label, i<j → j<k →
    (({i,j,k} : Finset Label)={1,32,0} ↔ i=0 ∧ j=1 ∧ k=32) := by decide +kernel

private theorem in_order {i j k : Label} (ij : i<j) (jk : j<k) : correct i j k := by
  have eq := sorted_triple i j k ij jk
  simpa only [correct,productTurn,eq] using E107WedgeTen.vertical_data.2.2.2.2.2 i j k ij jk

private theorem swap_first (i j k : Label) : correct i j k ↔ correct j i k := by
  have eq : productTurn i j k=productTurn j i k := by unfold productTurn beforeTurn E107WedgeTen.turn zdet; ring
  simp only [correct,insert_comm i j,eq]

private theorem swap_last (i j k : Label) : correct i j k ↔ correct i k j := by
  have eq : productTurn i j k=productTurn i k j := by unfold productTurn beforeTurn E107WedgeTen.turn zdet; ring
  have setEq : ({i,j,k}:Finset Label)={i,k,j} := by ext w; simp only [mem_insert,mem_singleton]; tauto
  simp only [correct,setEq,eq]

private theorem all_orders (i j k : Label) (ij : i≠j) (ik : i≠k) (jk : j≠k) : correct i j k := by
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with l|l
    · exact in_order h l
    · rcases lt_or_gt_of_ne ik with t|t
      · exact (swap_last ..).mpr (in_order t l)
      · exact (swap_last ..).mpr ((swap_first ..).mpr (in_order t h))
  · rcases lt_or_gt_of_ne ik with l|l
    · exact (swap_first ..).mpr (in_order h l)
    · rcases lt_or_gt_of_ne jk with t|t
      · exact (swap_first ..).mpr ((swap_last ..).mpr (in_order t l))
      · exact (swap_first ..).mpr ((swap_last ..).mpr ((swap_first ..).mpr (in_order t h)))

private theorem marked (i j k : Label) :
    ({i,j,k}:Finset Label)={embed 1,embed 19,embed 0} ↔
      ({rawAt i,rawAt j,rawAt k}:Finset Label)={1,32,0} := by
  have eq : ({embed 1,embed 19,embed 0}:Finset Label).map ranks={1,32,0} := by decide +kernel
  rw [←eq,←map_inj (f:=ranks)]
  simp only [map_insert,map_singleton]
  rfl

theorem single : Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} := by
  intro i j k ij ik jk
  have table := all_orders (rawAt i) (rawAt j) (rawAt k) (ranks.injective.ne ij)
    (ranks.injective.ne ik) (ranks.injective.ne jk)
  dsimp only at *
  simp only [old_turn,new_turn,oldAt,newAt,preCast,E107WedgeTen.cast_turn,←Int.cast_mul]
  change (if _ then (productTurn _ _ _ : ℝ)<0 else 0<(productTurn _ _ _ : ℝ))
  unfold correct at table
  by_cases eq : ({i,j,k} : Finset Label)={embed 1,embed 19,embed 0}
  · rw [if_pos eq]
    rw [if_pos ((marked i j k).mp eq)] at table
    exact_mod_cast table
  · rw [if_neg eq]
    rw [if_neg (mt (marked i j k).mpr eq)] at table
    exact_mod_cast table

private def D (i j k : Label) := beforeTurn (original i) (original j) (original k)

set_option maxHeartbeats 0 in
private theorem angular :
    (∀ r, Wing r → 0<D 0 1 r) ∧ (∀ z, Extra z → D 0 1 z<0) ∧
    (∀ r z, Wing r → Extra z → ¬(D 0 r z<0 ∧ 0<D 1 r z)) ∧
    0<D 1 19 0 ∧ 0<D 0 4 5 ∧ D 1 4 5<0 := by decide +kernel

theorem initial_coordinates (i : Label) : (place x y ∘ embed) i=priorPt (original i) :=
  (oldAt _).trans (congrArg priorPt (indices.2.2.1 i))

theorem final_coordinates (i : Label) : (place x (height (embed 19) true (x,y,v)) ∘ embed) i=pt (original i) :=
  (newAt _).trans (congrArg pt (indices.2.2.1 i))

private theorem castD (i j k : Label) : orient ((place x y ∘ embed) i) ((place x y ∘ embed) j)
    ((place x y ∘ embed) k)=(D i j k : ℝ) := by simp only [initial_coordinates,preCast,D]

theorem example_wall :
    StrictMono x ∧ embed 1 < embed 19 ∧ embed 19 < embed 0 ∧ y (embed 19)<v ∧
    0<turn (embed 19) false (x,y,v) (embed 1) (embed 19) (embed 0) ∧
    Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} ∧
    Above (place x y ∘ embed) ∧ Below (place x y ∘ embed) ∧ NoCross (place x y ∘ embed) := by
  have up : Above (place x y ∘ embed) := by
    intro r wr; rw [castD]; exact_mod_cast angular.1 r wr
  have lo : Below (place x y ∘ embed) := by
    intro z ez; rw [castD]; exact_mod_cast angular.2.1 z ez
  refine ⟨?_,by decide +kernel,by decide +kernel,?_,?_,single,up,lo,?_⟩
  · intro i j ij
    change ((afterPoint (rawAt i)).1 : ℝ) < ((afterPoint (rawAt j)).1 : ℝ)
    exact_mod_cast indices.2.2.2 i j ij
  · change ((beforePoint (rawAt (embed 19))).2 : ℝ) < ((afterPoint 32).2 : ℝ)
    rw [show rawAt (embed 19)=32 by decide +kernel]
    exact_mod_cast E107WedgeTen.vertical_data.2.2.1
  · rw [old_turn]
    exact (castD 1 19 0).trans_gt (by exact_mod_cast angular.2.2.2.1)
  · apply (no_cross_iff_no_reaches up lo).mpr
    intro r z wr ez
    rintro ⟨right,left⟩
    change orient ((place x y ∘ embed) 0) ((place x y ∘ embed) r) ((place x y ∘ embed) z)<0 at right
    change 0<orient ((place x y ∘ embed) 1) ((place x y ∘ embed) r) ((place x y ∘ embed) z) at left
    rw [castD] at right left
    exact angular.2.2.1 r z wr ez ⟨by exact_mod_cast right, by exact_mod_cast left⟩

open E107ZeroCrossingSources (coords rules) in
set_option maxHeartbeats 0 in
theorem data_match : ∀ i : Label, i.val<19 → coordinate coords i=beforePoint (original i) := by decide +kernel

open E107ZeroCrossingSources (coords) in
set_option maxHeartbeats 0 in
theorem data_match_post : ∀ i : Label, i.val<20 → coordinate coords i=afterPoint (original i) := by decide +kernel

open E107ZeroCrossingSources (coords) in
/-- The realized wall has the complete stationary reference order type. -/
theorem example_order : ∀ i j k : Label, i.val<19 → j.val<19 → k.val<19 → referenceTurn coords i j k≠0 →
    0 < (referenceTurn coords i j k : ℝ) * orient ((place x y ∘ embed) i)
      ((place x y ∘ embed) j) ((place x y ∘ embed) k) := by
  intro i j k hi hj hk nz
  rw [castD]
  have same : referenceTurn E107ZeroCrossingSources.coords i j k=D i j k := by
    simp only [referenceTurn,data_match i hi,data_match j hj,data_match k hk,D,beforeTurn,zdet]
  rw [←same]
  exact mul_self_pos.mpr (by exact_mod_cast nz)

theorem example_pattern {rules : List (E107JointInsertion.Rule 33)}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19 (referenceTurn E107ZeroCrossingSources.coords) 20 rules) :
    E107ManyWedgeWall.MatchesStationary 0 1 19 20 rules (place x y ∘ embed) :=
  E107ManyWedgeWall.matches_stationary_of_type checked _ example_order

/-- Omitting the three middle-class observers leaves ten old points and
retains the same seventeen flanks, both anchors, and the moving point. -/
def lowerLabels : Finset Label := univ.filter (fun i => i.val<24 ∨ 27 ≤ i.val)

set_option maxHeartbeats 0 in
private theorem lower_indices : lowerLabels.card=30 ∧ (lowerLabels.filter Extra).card=10 ∧
    lowerLabels.image original=E107WedgeTen.drawingLabels E107WedgeTen.ten := by decide +kernel

/-- Ten freely placed old points can lose the last heptagon in this
same zero-crossing seed. -/
theorem ten_old_can_lose : lowerLabels.card=30 ∧ (lowerLabels.filter Extra).card=10 ∧
    E107OldChainCriterion.HasSeven (lowerLabels.image (place x y ∘ embed)) ∧
    ¬E107OldChainCriterion.HasSeven (lowerLabels.image (place x (height (embed 19) true (x,y,v)) ∘ embed)) := by
  refine ⟨lower_indices.1,lower_indices.2.1,?_⟩
  have eqP : place x y ∘ embed = priorPt ∘ original := funext initial_coordinates
  have eqQ : place x (height (embed 19) true (x,y,v)) ∘ embed = pt ∘ original := funext final_coordinates
  rw [eqP,eqQ,←image_image,←image_image,lower_indices.2.2]
  exact E107WedgeTen.ten_lose.2.2

#print axioms single
#print axioms example_wall
#print axioms data_match
#print axioms data_match_post
#print axioms example_order
#print axioms example_pattern
#print axioms ten_old_can_lose
end E107ZeroCrossingExample
