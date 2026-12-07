import FullObserverColumns

/-! # Registered single walls with two or three active old vertices

The full-column controls are ordinary vertical flips. Their selected seven
stationary labels remain convex at every height of the moving point.
-/
namespace E107FullObserverColumnWalls
open Finset E107ZeroCrossing E107OneCrossing
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107FullObserverColumns (raw point seven)
open E107StationaryLabels (FixedLabel full full_old full_fixed fullEmbedding)
open scoped Classical

private def atRank (three : Bool) (i : Label) : Label := Fin.ofNat 33
  ((if three then #[2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18,1,19,32,31,30,0,20,21,22,23,24,25,26,27,28,29]
    else #[2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18,1,19,32,31,0,20,21,22,23,24,25,26,27,28,29,30])[i.val]!)

private def rank (three : Bool) (i : Label) : Label := Fin.ofNat 33
  ((if three then #[22,17,0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,18,23,24,25,26,27,28,29,30,31,32,21,20,19]
    else #[21,17,0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,18,22,23,24,25,26,27,28,29,30,31,32,20,19])[i.val]!)

private theorem inverse_rank : ∀ three i, atRank three (rank three i)=i := by decide +kernel
def embed (three : Bool) : Label ↪ Label := ⟨rank three,fun i j h =>
  (inverse_rank three i).symm.trans ((congrArg (atRank three) h).trans (inverse_rank three j))⟩

private def X (three : Bool) (i : Label) := (raw three false (atRank three i)).1
private def Y (three : Bool) (i : Label) := (raw three false (atRank three i)).2
private def V (three : Bool) := (raw three true 19).2
noncomputable def x (three : Bool) (i : Label) : ℝ := X three i
noncomputable def y (three : Bool) (i : Label) : ℝ := Y three i
noncomputable def v (three : Bool) : ℝ := V three

private def intTurn (three moved : Bool) := turn (rank three 19) moved (X three,Y three,V three)
private theorem castTurn (three moved : Bool) (i j k : Label) :
    turn (embed three 19) moved (x three,y three,v three) i j k=(intTurn three moved i j k:ℝ) := by
  have h (i : Label) : height (embed three 19) moved (x three,y three,v three) i =
      ((height (rank three 19) moved (X three,Y three,V three) i : ℤ) : ℝ) := by
    change (if moved=true ∧ i=rank three 19 then (V three:ℝ) else (Y three i:ℝ))=_
    unfold height;split <;> rfl
  simp only [intTurn,turn,h,x,Int.cast_mul,Int.cast_sub]

private def product (three : Bool) (i j k : Label) :=
  intTurn three false i j k * intTurn three true i j k
private def signOK (three : Bool) (i j k : Label) : Prop :=
  if ({i,j,k}:Finset Label)={rank three 1,rank three 19,rank three 0}
    then product three i j k < 0 else 0 < product three i j k

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem sorted_signs (three : Bool) :
    ∀ i j : Label, i<j → ∀ k, j<k → signOK three i j k := by
  cases three <;> unfold signOK <;> decide +kernel

private theorem swap_first (three : Bool) (i j k : Label) : signOK three i j k ↔ signOK three j i k := by
  have eq : product three i j k=product three j i k := by unfold product intTurn turn;ring
  simp only [signOK,insert_comm i j,eq]

private theorem swap_last (three : Bool) (i j k : Label) : signOK three i j k ↔ signOK three i k j := by
  have eq : product three i j k=product three i k j := by unfold product intTurn turn;ring
  have setEq : ({i,j,k}:Finset Label)={i,k,j} := by ext w; simp only [mem_insert,mem_singleton];tauto
  simp only [signOK,setEq,eq]

private theorem signs (three : Bool) (i j k : Label) (ij : i≠j) (ik : i≠k) (jk : j≠k) : signOK three i j k := by
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with g|g
    · exact sorted_signs three _ _ h _ g
    · rcases lt_or_gt_of_ne ik with a|a
      · exact (swap_last ..).mpr (sorted_signs three _ _ a _ g)
      · exact (swap_last ..).mpr ((swap_first ..).mpr (sorted_signs three _ _ a _ h))
  · rcases lt_or_gt_of_ne ik with g|g
    · exact (swap_first ..).mpr (sorted_signs three _ _ h _ g)
    · rcases lt_or_gt_of_ne jk with a|a
      · exact (swap_first ..).mpr ((swap_last ..).mpr (sorted_signs three _ _ a _ g))
      · exact (swap_first ..).mpr ((swap_last ..).mpr ((swap_first ..).mpr (sorted_signs three _ _ a _ h)))

private theorem axes : ∀ three, (∀ i j : Label, i<j → X three i < X three j) ∧
    rank three 1<rank three 19 ∧ rank three 19<rank three 0 ∧ Y three (rank three 19)<V three ∧
    0 < intTurn three false (rank three 1) (rank three 19) (rank three 0) := by decide +kernel

private theorem stationary : ∀ three i, (raw three false i).1=(raw three true i).1 ∧
    (i≠19 → raw three false i=raw three true i) := by decide +kernel

theorem prior_points (three : Bool) : place (x three) (y three) ∘ embed three=point three false := by
  funext i
  change ((↑(raw three false (atRank three (rank three i))).1:ℝ),
    (↑(raw three false (atRank three (rank three i))).2:ℝ)) = ((↑(raw three false i).1:ℝ),(↑(raw three false i).2:ℝ))
  rw [inverse_rank]

theorem after_points (three : Bool) :
    place (x three) (height (embed three 19) true (x three,y three,v three)) ∘ embed three=point three true := by
  funext i
  apply Prod.ext
  · change ((raw three false (atRank three (rank three i))).1:ℝ)=((raw three true i).1:ℝ)
    rw [inverse_rank,(stationary three i).1]
  · change height (embed three 19) true (x three,y three,v three) (embed three i)=((raw three true i).2:ℝ)
    by_cases eq : i=19
    · subst i; simp [height,v,V]
    · have diff := (embed three).injective.ne eq
      change (if true=true ∧ rank three i=rank three 19 then (V three:ℝ) else (Y three (rank three i):ℝ)) = _
      rw [if_neg (fun h=>diff h.2)]
      change ((raw three false (atRank three (rank three i))).2:ℝ) = ((raw three true i).2:ℝ)
      rw [inverse_rank,(stationary three i).2 eq]

theorem single (three : Bool) : Single (embed three 19) (x three,y three,v three) {embed three 1,embed three 19,embed three 0} := by
  intro i j k ij ik jk
  have h:=signs three i j k ij ik jk
  simp only [castTurn,←Int.cast_mul]
  change (if ({i,j,k}:Finset Label)={rank three 1,rank three 19,rank three 0} then _ else _)
  unfold signOK at h
  split at h <;> rename_i eq
  · rw [if_pos eq]; exact_mod_cast h
  · rw [if_neg eq]; exact_mod_cast h

/-- The exact x-ranked plots satisfy the ordinary wall hypotheses. -/
theorem real_wall (three : Bool) :
    StrictMono (x three) ∧ embed three 1 < embed three 19 ∧ embed three 19 < embed three 0 ∧
    y three (embed three 19)<v three ∧ 0<turn (embed three 19) false (x three,y three,v three)
      (embed three 1) (embed three 19) (embed three 0) ∧
    Single (embed three 19) (x three,y three,v three) {embed three 1,embed three 19,embed three 0} ∧
    E107ZeroCrossingSeed.MatchesSeed (place (x three) (y three) ∘ embed three) ∧
    Below (place (x three) (y three) ∘ embed three) ∧ Ordered (place (x three) (y three) ∘ embed three) := by
  obtain ⟨ordered,ab,bc,rise,turnPos⟩:=axes three
  rw [prior_points]
  refine ⟨?_,ab,bc,?_,?_,single three,E107FullObserverColumns.signature three false,
    E107FullObserverColumns.side_order three⟩
  · intro i j ij;change (X three i:ℝ)<(X three j:ℝ);exact_mod_cast ordered i j ij
  · change (Y three (rank three 19):ℝ)<(V three:ℝ);exact_mod_cast rise
  · rw [castTurn];exact_mod_cast turnPos

/-- Removing the moving vertex leaves two ordinary configurations with the
prescribed order type and the old points numbered by their first-anchor rays. -/
theorem ordinary_cloud (three : Bool) :
    E107StationaryLabels.Matches (E107FullObserverColumns.cloud three) ∧
    E107StationaryLabels.General (E107FullObserverColumns.cloud three) ∧
    E107StationaryLabels.Opposite (E107FullObserverColumns.cloud three) ∧
    E107StationaryCrossingExceptions.SortedOld (E107FullObserverColumns.cloud three) := by
  have mono : ∀ i j : FixedLabel, i<j → full i<full j := by decide +kernel
  have small : ∀ i : FixedLabel, i.val<19 → (full i).val<19 := by decide +kernel
  have inj : Function.Injective full := fullEmbedding.injective
  have sides:=E107FullObserverColumns.side_order three
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k hi hj hk nz
    exact E107FullObserverColumns.signature three false _ _ _ (small i hi) (small j hj) (small k hk) nz
  · intro i j k ij ik jk
    have nonzero:=(E107ManyWedgeWall.regular (single three) _ _ _
      ((embed three).injective.ne (inj.ne ij)) ((embed three).injective.ne (inj.ne ik))
      ((embed three).injective.ne (inj.ne jk))).1
    change E107MutationSaturation.orient (point three false (full i)) (point three false (full j))
      (point three false (full k))≠0
    rw [←prior_points]
    exact (old_turn (embed three 19) (x three) (y three) (v three) ..) ▸ nonzero
  · intro z ez
    exact sides.1 _ ((full_old z).mpr ez)
  · intro i j ei ij
    exact sides.2 _ _ ((full_old i).mpr ei) (mono i j ij)

/-- One stationary seven containing an old observer is convex at the
initial and final states of each of the two actual wall moves. -/
theorem common_survives (three : Bool) :
    ∃ S ⊆ univ.map (embed three), embed three 19 ∉ S ∧
      (∃ i : Label, Extra i ∧ embed three i∈S) ∧ S.card=7 ∧
      InConvexPosition (x three) (y three) S ∧
      InConvexPosition (x three) (height (embed three 19) true (x three,y three,v three)) S := by
  let f := fullEmbedding.trans (embed three)
  have same : place (x three) (y three) ∘ f=E107FullObserverColumns.cloud three := by
    funext i
    exact congrFun (prior_points three) (full i)
  have avoidsMover (i : FixedLabel) : f i ≠ embed three 19 := (embed three).injective.ne (full_fixed i)
  have seven : E107StationaryLabels.HasSeven (place (x three) (y three) ∘ f) :=
    same ▸ E107FullObserverColumns.stationary_seven three
  obtain ⟨S,inside,away,⟨i,old,im⟩,size,initial,any⟩:=
    E107StationaryLabels.at_every_height f (embed three 19) avoidsMover _ _ seven
  refine ⟨S,?_,away,⟨full i,(full_old i).mpr old,im⟩,size,initial,any (v three)⟩
  intro j hj
  obtain ⟨k,_,rfl⟩:=mem_map.mp (inside hj)
  exact mem_map_of_mem _ (mem_univ (full k))

#print axioms prior_points
#print axioms after_points
#print axioms single
#print axioms real_wall
#print axioms ordinary_cloud
#print axioms common_survives
end E107FullObserverColumnWalls
