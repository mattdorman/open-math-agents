import FlankFourExample
import FlankFourSurvival

/-! # The 169-crossing control is an actual ordinary wall

The old and new ordinates of the moving label are −1 and 1. Sorting the
33 integer points horizontally gives an embedding into the real-wall theorem.
The only triple whose turn changes sign is the moving point with the anchors.
-/
namespace E107FlankFourWallExample
open Finset E107ZeroCrossing E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107MutationSaturation (Point orient)
open E107FlankFourExample (integerPoint)
open E107FlankAgreement (Clear)
open E107ManyWedgeCertificate (coordinate referenceTurn)
open E107OneCrossing (crossings mem_crossings)

private def labelAt (i : Label) : Label :=
  ![2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18,1,19,32,31,30,29,28,27,26,25,24,23,22,21,20,0] i
private def rank (i : Label) : Label :=
  ![32,17,0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,18,31,30,29,28,27,26,25,24,23,22,21,20,19] i
private theorem inverse_rank : ∀ i : Label, labelAt (rank i)=i := by decide +kernel

def embed : Label ↪ Label := ⟨rank,fun i j h =>
  (inverse_rank i).symm.trans ((congrArg labelAt h).trans (inverse_rank j))⟩
private noncomputable def X (r : Label) := (integerPoint (labelAt r)).1
private noncomputable def Y (r : Label) := if labelAt r=19 then (-1:ℤ) else (integerPoint (labelAt r)).2
noncomputable def x (r : Label) : ℝ := X r
noncomputable def y (r : Label) : ℝ := Y r
noncomputable abbrev prior := place x y ∘ embed

private noncomputable def Z (flag : Bool) (i j k : Label) := turn (embed 19) flag (X,Y,(1:ℤ)) i j k
private theorem castZ (flag : Bool) (i j k : Label) :
    turn (embed 19) flag (x,y,(1:ℝ)) i j k = (Z flag i j k : ℝ) := by
  have ordinates (r : Label) : height (embed 19) flag (x,y,(1:ℝ)) r =
      ((height (embed 19) flag (X,Y,(1:ℤ)) r : ℤ) : ℝ) := by unfold height;split <;> simp [y]
  simp only [turn,Z,ordinates,x,Int.cast_sub,Int.cast_mul]

private def signOK (i j k : Label) : Prop :=
  if ({i,j,k} : Finset Label)={embed 1,embed 19,embed 0} then Z false i j k * Z true i j k < 0
  else 0 < Z false i j k * Z true i j k
set_option maxHeartbeats 0
set_option maxRecDepth 120000
private theorem signs : ∀ i j k : Label, i≠j → i≠k → j≠k → signOK i j k := by unfold signOK;decide +kernel
private theorem axes : (∀ i j : Label, i<j → X i<X j) ∧ embed 1 < embed 19 ∧ embed 19 < embed 0 ∧
    Y (embed 19) < 1 ∧ 0<Z false (embed 1) (embed 19) (embed 0) := by decide +kernel

private theorem same_stationary (i : Label) (unchanged : i≠19) : prior i = E107FlankFourExample.p i := by
  change ((X (rank i) : ℝ),(Y (rank i) : ℝ)) = (((integerPoint i).1 : ℝ),((integerPoint i).2 : ℝ))
  simp only [X,Y,inverse_rank,if_neg unchanged]

private theorem stationary_seed : E107ZeroCrossingSeed.MatchesSeed prior := by
  have raw : ∀ i : Label, i.val<19 → integerPoint i=coordinate E107ZeroCrossingSources.coords i := by decide +kernel
  intro i j k ai aj ak nonzero
  rw [same_stationary i (by rintro rfl;exact ai.false),same_stationary j (by rintro rfl;exact aj.false),
    same_stationary k (by rintro rfl;exact ak.false)]
  have cast : orient (E107FlankFourExample.p i) (E107FlankFourExample.p j) (E107FlankFourExample.p k) =
      ((referenceTurn E107ZeroCrossingSources.coords i j k : ℤ) : ℝ) := by
    simp only [E107FlankFourExample.p,raw i ai,raw j aj,raw k ak,orient,referenceTurn,Int.cast_sub,Int.cast_mul]
  rw [cast];exact mul_self_pos.mpr (by exact_mod_cast nonzero)

private theorem single : Single (embed 19) (x,y,(1:ℝ)) {embed 1,embed 19,embed 0} := by
  intro i j k ij ik jk
  have h := signs i j k ij ik jk
  simp only [castZ,←Int.cast_mul]
  unfold signOK at h
  by_cases mark : ({i,j,k} : Finset Label)={embed 1,embed 19,embed 0}
  · rw [if_pos mark] at h ⊢
    exact_mod_cast h
  · rw [if_neg mark] at h ⊢
    exact_mod_cast h

private theorem low : Below prior := by
  intro z ez
  simpa only [same_stationary 0 (by decide),same_stationary 1 (by decide),same_stationary z (E107OneCrossing.old_fixed ez)]
    using E107FlankFourExample.achieves_capacity.2.2.1 z ez

private theorem clear : Clear 4 prior := by
  intro z ez
  simpa only [same_stationary 0 (by decide),same_stationary 1 (by decide),same_stationary 4 (by decide),
    same_stationary z (E107OneCrossing.old_fixed ez)] using E107FlankFourExample.clear z ez

theorem count : (crossings prior).card=169 := by
  have eq : crossings prior=crossings E107FlankFourExample.p := by
    ext ⟨r,z⟩
    simp only [mem_crossings]
    constructor
    · rintro ⟨wr,ez,hit⟩
      exact ⟨wr,ez,(E107OneCrossing.same_crossings same_stationary wr ez).mp hit⟩
    · rintro ⟨wr,ez,hit⟩
      exact ⟨wr,ez,(E107OneCrossing.same_crossings same_stationary wr ez).mpr hit⟩
  rw [eq];exact E107FlankFourExample.crossing_count

theorem ordinary_wall : StrictMono x ∧ embed 1<embed 19 ∧ embed 19<embed 0 ∧ y (embed 19)<1 ∧
    0<turn (embed 19) false (x,y,(1:ℝ)) (embed 1) (embed 19) (embed 0) ∧
    Single (embed 19) (x,y,(1:ℝ)) {embed 1,embed 19,embed 0} ∧ E107ZeroCrossingSeed.MatchesSeed prior ∧
    Below prior ∧ Clear 4 prior ∧ (crossings prior).card=169 := by
  refine ⟨?_,axes.2.1,axes.2.2.1,?_,?_,single,stationary_seed,low,clear,count⟩
  · intro i j ij
    change (X i : ℝ) < (X j : ℝ)
    exact_mod_cast axes.1 i j ij
  · change (Y (embed 19) : ℝ)<1
    exact_mod_cast axes.2.2.2.1
  · rw [castZ];exact_mod_cast axes.2.2.2.2

/-- The same seven label indices work at the two ordinary endpoints of this specific wall. -/
theorem realized : (crossings prior).card=169 ∧ ∃ S⊆univ.map embed,
    (∃ i : Label, Extra i ∧ embed i∈S) ∧ S.card=7 ∧ InConvexPosition x y S ∧
    InConvexPosition x (height (embed 19) true (x,y,(1:ℝ))) S := by
  obtain ⟨order,ab,bc,rise,pos,gp,seed,lo,guarded,amount⟩ := ordinary_wall
  exact ⟨amount,E107FlankFour.survives embed order ab bc rise pos gp seed lo guarded⟩
#print axioms ordinary_wall
#print axioms realized
end E107FlankFourWallExample
