import OneOldColumn
import WedgeTenData

/-! # A legal wall with seventeen crossings at one old vertex

Restore twelve of the original thirteen concentrated observers and
replace the seventh with the displayed integer point. As label 32, the
new observer sees all seventeen flank segments through the open chord.
All other old points have zero crossings.
-/
namespace E107OneOldColumnExample
open Finset E107OneOldColumn E107OneCrossing E107ZeroCrossing
open E107RealWallEdge E107RationalWall E107WallInterpolation
open E107ManyWedgeCertificate (coordinate referenceTurn)
open E107ZeroCrossingSources (coords)
open E107MutationSaturation (Point orient)
open scoped Classical

private def added : ℤ × ℤ := (-35427271139737016 * 10^44, 6 * 10^44)
private def raw (i : Label) : ℤ × ℤ :=
  if i=32 then added else if i=19 then E107WedgeTen.beforePoint 32 else
  if 20 ≤ i.val ∧ i.val<26 then E107WedgeTen.afterPoint ⟨i.val-1,by have := i.isLt; omega⟩
  else E107WedgeTen.afterPoint i

private def atRank (i : Label) : Label :=
  ![2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18,1,19,32,0,20,21,22,23,24,25,26,27,28,29,30,31] i
private def rank (i : Label) : Label :=
  ![20,17,0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,18,21,22,23,24,25,26,27,28,29,30,31,32,19] i

private def X (i : Label) := (raw (atRank i)).1
private def Y (i : Label) := (raw (atRank i)).2
private def V := (E107WedgeTen.afterPoint 32).2
private def Z (moved : Bool) := turn (rank 19) moved (X,Y,V)
private def D (i j k : Label) := Z false (rank i) (rank j) (rank k)

private theorem indices : ∀ i j : Label, rank i=rank j → i=j := by decide +kernel
def embed : Label ↪ Label := ⟨rank,fun _ _ => indices _ _⟩
noncomputable def x (i : Label) : ℝ := (X i : ℝ)
noncomputable def y (i : Label) : ℝ := (Y i : ℝ)
noncomputable def v : ℝ := (V : ℝ)

private theorem castZ (w : Bool) (i j k : Label) :
    turn (embed 19) w (x,y,v) i j k=(Z w i j k : ℝ) := by
  have heights (i : Label) : height (embed 19) w (x,y,v) i = (height (F:=ℤ) (rank 19) w (X,Y,V) i : ℝ) := by
    change (if w=true ∧ i=rank 19 then (V:ℝ) else (Y i:ℝ)) =
      ((if w=true ∧ i=rank 19 then V else Y i : ℤ) : ℝ)
    by_cases h : w=true ∧ i=rank 19 <;> simp [h]
  simp only [Z,turn,heights,x,Int.cast_sub,Int.cast_mul]

private theorem castD (i j k : Label) : orient ((place x y ∘ embed) i) ((place x y ∘ embed) j)
    ((place x y ∘ embed) k)=(D i j k : ℝ) :=
  (old_turn (embed 19) x y v ..).symm.trans (castZ false ..)

set_option maxHeartbeats 0 in
private theorem all_turns : ∀ i j k : Label, i≠j → i≠k → j≠k →
    if ({i,j,k}:Finset Label)={rank 1,rank 19,rank 0} then Z false i j k*Z true i j k<0
      else 0<Z false i j k*Z true i j k := by
  intro i
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem single : Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} := by
  intro i j k ij ik jk
  have h := all_turns i j k ij ik jk
  simp only [castZ,←Int.cast_mul]
  change (if ({i,j,k}:Finset Label)={rank 1,rank 19,rank 0} then _ else _)
  split at h <;> rename_i eq
  · rw [if_pos eq]; exact_mod_cast h
  · rw [if_neg eq]; exact_mod_cast h

set_option maxHeartbeats 0 in
private theorem reference : ∀ i : Label, i.val<19 → (X (rank i),Y (rank i))=coordinate coords i := by decide +kernel

theorem matches_seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ embed) := by
  intro i j k hi hj hk nz
  have eq : D i j k=referenceTurn coords i j k := by
    unfold D Z turn height
    simp only [Bool.false_eq_true,false_and,if_false]
    rw [referenceTurn,←reference i hi,←reference j hj,←reference k hk]
  rw [castD,eq]
  exact mul_self_pos.mpr (by exact_mod_cast nz)

set_option maxHeartbeats 0 in
private theorem numbers :
    (∀ i j : Label, i<j → X i<X j) ∧ rank 1<rank 19 ∧ rank 19<rank 0 ∧ Y (rank 19)<V ∧
    0<D 1 19 0 ∧ (∀ z, Extra z → D 0 1 z<0) ∧
    ∀ r z, Wing r → Extra z → (D 0 r z<0 ∧ 0<D 1 r z ↔ z=32) := by decide +kernel

theorem real_wall :
    StrictMono x ∧ embed 1<embed 19 ∧ embed 19<embed 0 ∧ y (embed 19)<v ∧
    0<turn (embed 19) false (x,y,v) (embed 1) (embed 19) (embed 0) ∧
    Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} ∧ Below (place x y ∘ embed) := by
  obtain ⟨asc,ab,bc,rise,positive,low,_⟩ := numbers
  refine ⟨?_,ab,bc,?_,?_,single,?_⟩
  · intro i j ij; change (X i:ℝ)<(X j:ℝ); exact_mod_cast asc i j ij
  · change (Y (rank 19):ℝ)<(V:ℝ); exact_mod_cast rise
  · rw [castZ]; exact_mod_cast positive
  · intro z ez; rw [castD]; exact_mod_cast low z ez

private theorem hits (r z : Label) (wr : Wing r) (ez : Extra z) : Crosses (place x y ∘ embed) r z ↔ z=32 := by
  have hi := E107ZeroCrossingSeed.above_of_seed matches_seed r wr
  have lo := real_wall.2.2.2.2.2.2 z ez
  rw [Crosses,segments_meet_iff hi lo]
  change (orient ((place x y ∘ embed) 0) ((place x y ∘ embed) r) ((place x y ∘ embed) z)<0 ∧
      0<orient ((place x y ∘ embed) 1) ((place x y ∘ embed) r) ((place x y ∘ embed) z)) ↔ _
  rw [castD,castD]
  exact_mod_cast numbers.2.2.2.2.2.2 r z wr ez

theorem all_seventeen : crossings (place x y ∘ embed)=(univ.filter Wing) ×ˢ ({32}:Finset Label) := by
  ext ⟨r,z⟩
  simp only [mem_crossings,mem_product,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨wr,ez,h⟩; exact ⟨wr,(hits r z wr ez).mp h⟩
  · rintro ⟨wr,rfl⟩; exact ⟨wr,by decide,(hits r 32 wr (by decide)).mpr rfl⟩

theorem one_full_column : (crossings (place x y ∘ embed)).card=17 ∧ OneColumn (place x y ∘ embed) := by
  refine ⟨?_,32,by decide,fun r z wr ez ne h => ne ((hits r z wr ez).mp h)⟩
  rw [all_seventeen,card_product,card_singleton,mul_one]
  decide +kernel

#print axioms single
#print axioms matches_seed
#print axioms real_wall
#print axioms all_seventeen
#print axioms one_full_column
end E107OneOldColumnExample
