import NestedPentagonExample

/-! # The anchored obstruction at an ordinary single wall

Sorting the thirty-three coordinates horizontally identifies the real
vertical wall. Only the determinant of the moving point and the two
anchors changes sign. The explicit mixed heptagon survives the move;
every heptagon of the final drawing omits an anchor.
-/
namespace E107NestedPentagonWall
open Finset E107ZeroCrossing E107OneCrossing E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107MutationSaturation (Point)
open E107NestedPentagonExample (raw point seven)
open E107OldChainCriterion (HasSeven)
open scoped Classical

private def atRank (i : Label) : Label :=
  ![2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18,1,32,31,30,29,28,27,26,25,24,23,22,21,20,19,0] i

private def rank (i : Label) : Label :=
  ![32,17,0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,31,30,29,28,27,26,25,24,23,22,21,20,19,18] i

private theorem inverse_rank : ∀ i, atRank (rank i)=i := by decide +kernel
def embed : Label ↪ Label := ⟨rank,fun i j h=>
  (inverse_rank i).symm.trans ((congrArg atRank h).trans (inverse_rank j))⟩
private def X (i : Label) := (raw false (atRank i)).1
private def Y (i : Label) := (raw false (atRank i)).2
private def V := (raw true 19).2
noncomputable def x (i : Label) : ℝ := X i
noncomputable def y (i : Label) : ℝ := Y i
noncomputable def v : ℝ := V
private def Z (moved : Bool) := turn (rank 19) moved (X,Y,V)

private theorem castZ (moved : Bool) (i j k : Label) :
    turn (embed 19) moved (x,y,v) i j k=(Z moved i j k:ℝ) := by
  have h (i : Label) : height (embed 19) moved (x,y,v) i =
      ((height (rank 19) moved (X,Y,V) i : ℤ):ℝ) := by
    change (if moved=true ∧ i=rank 19 then (V:ℝ) else (Y i:ℝ))=_
    unfold height; split <;> rfl
  simp only [Z,turn,h,x,Int.cast_mul,Int.cast_sub]

private theorem stationary_data : ∀ i, (raw false i).1=(raw true i).1 ∧ (i≠19 → raw false i=raw true i) := by
  decide +kernel

theorem prior_points : place x y ∘ embed = point false := by
  funext i
  change ((↑(raw false (atRank (rank i))).1:ℝ),(↑(raw false (atRank (rank i))).2:ℝ)) =
    ((↑(raw false i).1:ℝ),(↑(raw false i).2:ℝ))
  rw [inverse_rank]

theorem post_points : place x (height (embed 19) true (x,y,v)) ∘ embed = point true := by
  funext i
  apply Prod.ext
  · change ((raw false (atRank (rank i))).1:ℝ)=((raw true i).1:ℝ)
    rw [inverse_rank,(stationary_data i).1]
  · change height (embed 19) true (x,y,v) (embed i)=((raw true i).2:ℝ)
    by_cases eq : i=19
    · subst i; simp [height,v,V]
    · have diff := embed.injective.ne eq
      change (if true=true ∧ rank i=rank 19 then (V:ℝ) else (Y (rank i):ℝ))=_
      rw [if_neg (fun h=>diff h.2)]
      change ((raw false (atRank (rank i))).2:ℝ)=((raw true i).2:ℝ)
      rw [inverse_rank,(stationary_data i).2 eq]

set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

private theorem axes : (∀ i j : Label, i<j → X i<X j) ∧ rank 1<rank 19 ∧ rank 19<rank 0 ∧
    Y (rank 19)<V ∧ 0 < Z false (rank 1) (rank 19) (rank 0) := by decide +kernel

private def correct (i j k : Label) : Prop :=
  if ({i,j,k}:Finset Label)={rank 1,rank 19,rank 0} then Z false i j k * Z true i j k<0
  else 0 < Z false i j k * Z true i j k

private theorem comparisons (i : Label) : ∀ j k : Label, i≠j → i≠k → j≠k → correct i j k := by
  fin_cases i <;> as_aux_lemma => unfold correct; decide +kernel

theorem single : Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} := by
  intro i j k ij ik jk
  have h:=comparisons i j k ij ik jk
  simp only [castZ,←Int.cast_mul]
  change (if ({i,j,k}:Finset Label)={rank 1,rank 19,rank 0} then _ else _)
  unfold correct at h; split at h <;> rename_i e
  · rw [if_pos e];exact_mod_cast h
  · rw [if_neg e];exact_mod_cast h

/-- The coordinates give the ordinary single-wall input in increasing
horizontal rank, with the moving label strictly between the anchors. -/
theorem legal : StrictMono x ∧ embed 1<embed 19 ∧ embed 19<embed 0 ∧ y (embed 19)<v ∧
    0<turn (embed 19) false (x,y,v) (embed 1) (embed 19) (embed 0) ∧
    Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} := by
  obtain ⟨asc,ab,bc,rise,positive⟩:=axes
  refine ⟨?_,ab,bc,?_,?_,single⟩
  · intro i j ij; change (X i:ℝ)<(X j:ℝ);exact_mod_cast asc i j ij
  · change (Y (rank 19):ℝ)<(V:ℝ);exact_mod_cast rise
  · rw [castZ];exact_mod_cast positive

noncomputable abbrev post := place x (height (embed 19) true (x,y,v)) ∘ embed

theorem ordinary_post : Ordinary post := by
  intro i j k ij ik jk
  exact (new_turn (embed 19) x y v ..) ▸ (E107ManyWedgeWall.regular single _ _ _
    (embed.injective.ne ij) (embed.injective.ne ik) (embed.injective.ne jk)).2

/-- The selected seven labels are convex before and after. At the post
endpoint precisely 182 segments cross and every independent seven-set
omits at least one anchor. -/
theorem realized :
    ConvexIndependent ℝ ((place x y ∘ embed) ∘ seven) ∧ ConvexIndependent ℝ (post ∘ seven) ∧
    (crossings post).card=182 ∧ HasSeven (univ.image post) ∧
    ∀ H⊆univ.image post, H.card=7 → ConvexIndependent ℝ ((↑):↥(H:Set Point)→Point) →
      ¬(post 0∈H ∧ post 1∈H) := by
  change ConvexIndependent ℝ ((place x y ∘ embed) ∘ seven) ∧
    ConvexIndependent ℝ ((place x (height (embed 19) true (x,y,v)) ∘ embed) ∘ seven) ∧ _
  simp only [post,prior_points,post_points]
  exact ⟨E107NestedPentagonExample.common_cycle false,E107NestedPentagonExample.common_cycle true,
    E107NestedPentagonExample.crossing_count,E107NestedPentagonExample.post_obstruction⟩

#print axioms prior_points
#print axioms post_points
#print axioms single
#print axioms legal
#print axioms ordinary_post
#print axioms realized
end E107NestedPentagonWall
