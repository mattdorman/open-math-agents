import CrossingCapacityExamples

/-! # The two capacity examples are ordinary single walls

Horizontal ranking realizes each coordinate list as an instance of the
registered vertical wall move. The only triple that changes orientation is
the moving point with the two anchors. This transfers the counted crossings
and the seven prescribed vertices to the same labels at both wall endpoints.
-/
namespace E107CrossingCapacityWalls
open Finset E107ZeroCrossing E107OneCrossing
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107CrossingCapacityExamples (raw point seven)
open E107UnqueriedCrossingPairs (exceptionPairs)
open scoped Classical

private def atRank (ten : Bool) (i : Label) : Label := Fin.ofNat 33
  ((if ten then #[2,3,5,4,6,7,8,9,10,11,29,28,12,27,13,30,32,1,31,19,0,26,25,23,24,20,22,21,14,15,16,17,18]
    else #[2,3,5,4,6,7,8,9,10,11,21,22,24,23,29,25,26,12,28,13,32,27,30,1,31,20,19,0,14,15,16,17,18])[i.val]!)

private def rank (ten : Bool) (i : Label) : Label := Fin.ofNat 33
  ((if ten then #[20,17,0,1,3,2,4,5,6,7,8,9,12,14,28,29,30,31,32,19,25,27,26,23,24,22,21,13,11,10,15,18,16]
    else #[27,23,0,1,3,2,4,5,6,7,8,9,17,19,28,29,30,31,32,26,25,10,11,13,12,15,16,21,18,14,22,24,20])[i.val]!)

private theorem inverse_rank : ∀ ten i, atRank ten (rank ten i)=i := by decide +kernel
def embed (ten : Bool) : Label ↪ Label := ⟨rank ten,fun i j h =>
  (inverse_rank ten i).symm.trans ((congrArg (atRank ten) h).trans (inverse_rank ten j))⟩

private def X (ten : Bool) (i : Label) := (raw ten false (atRank ten i)).1
private def Y (ten : Bool) (i : Label) := (raw ten false (atRank ten i)).2
private def V (ten : Bool) := (raw ten true 19).2
noncomputable def x (ten : Bool) (i : Label) : ℝ := X ten i
noncomputable def y (ten : Bool) (i : Label) : ℝ := Y ten i
noncomputable def v (ten : Bool) : ℝ := V ten

private def intTurn (ten moved : Bool) := turn (rank ten 19) moved (X ten,Y ten,V ten)
private theorem castTurn (ten moved : Bool) (i j k : Label) :
    turn (embed ten 19) moved (x ten,y ten,v ten) i j k=(intTurn ten moved i j k:ℝ) := by
  have h (i : Label) : height (embed ten 19) moved (x ten,y ten,v ten) i =
      ((height (rank ten 19) moved (X ten,Y ten,V ten) i : ℤ) : ℝ) := by
    change (if moved=true ∧ i=rank ten 19 then (V ten:ℝ) else (Y ten i:ℝ))=_
    unfold height;split <;> rfl
  simp only [intTurn,turn,h,x,Int.cast_mul,Int.cast_sub]

private def product (ten : Bool) (i j k : Label) :=
  intTurn ten false i j k * intTurn ten true i j k
private def signOK (ten : Bool) (i j k : Label) : Prop :=
  if ({i,j,k}:Finset Label)={rank ten 1,rank ten 19,rank ten 0}
    then product ten i j k < 0 else 0 < product ten i j k

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem sorted_signs (ten : Bool) :
    ∀ i j : Label, i<j → ∀ k, j<k → signOK ten i j k := by
  cases ten <;> unfold signOK <;> decide +kernel

private theorem swap_first (ten : Bool) (i j k : Label) : signOK ten i j k ↔ signOK ten j i k := by
  have eq : product ten i j k=product ten j i k := by unfold product intTurn turn;ring
  simp only [signOK,insert_comm i j,eq]

private theorem swap_last (ten : Bool) (i j k : Label) : signOK ten i j k ↔ signOK ten i k j := by
  have eq : product ten i j k=product ten i k j := by unfold product intTurn turn;ring
  have setEq : ({i,j,k}:Finset Label)={i,k,j} := by ext w; simp only [mem_insert,mem_singleton];tauto
  simp only [signOK,setEq,eq]

private theorem signs (ten : Bool) (i j k : Label) (ij : i≠j) (ik : i≠k) (jk : j≠k) : signOK ten i j k := by
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with g|g
    · exact sorted_signs ten _ _ h _ g
    · rcases lt_or_gt_of_ne ik with a|a
      · exact (swap_last ..).mpr (sorted_signs ten _ _ a _ g)
      · exact (swap_last ..).mpr ((swap_first ..).mpr (sorted_signs ten _ _ a _ h))
  · rcases lt_or_gt_of_ne ik with g|g
    · exact (swap_first ..).mpr (sorted_signs ten _ _ h _ g)
    · rcases lt_or_gt_of_ne jk with a|a
      · exact (swap_first ..).mpr ((swap_last ..).mpr (sorted_signs ten _ _ a _ g))
      · exact (swap_first ..).mpr ((swap_last ..).mpr ((swap_first ..).mpr (sorted_signs ten _ _ a _ h)))

private theorem axes : ∀ ten, (∀ i j : Label, i<j → X ten i < X ten j) ∧
    rank ten 1<rank ten 19 ∧ rank ten 19<rank ten 0 ∧ Y ten (rank ten 19)<V ten ∧
    0 < intTurn ten false (rank ten 1) (rank ten 19) (rank ten 0) := by decide +kernel

private theorem stationary : ∀ ten i, (raw ten false i).1=(raw ten true i).1 ∧
    (i≠19 → raw ten false i=raw ten true i) := by decide +kernel

theorem prior_points (ten : Bool) : place (x ten) (y ten) ∘ embed ten=point ten false := by
  funext i
  change ((↑(raw ten false (atRank ten (rank ten i))).1:ℝ),
    (↑(raw ten false (atRank ten (rank ten i))).2:ℝ)) = ((↑(raw ten false i).1:ℝ),(↑(raw ten false i).2:ℝ))
  rw [inverse_rank]

theorem after_points (ten : Bool) :
    place (x ten) (height (embed ten 19) true (x ten,y ten,v ten)) ∘ embed ten=point ten true := by
  funext i
  apply Prod.ext
  · change ((raw ten false (atRank ten (rank ten i))).1:ℝ)=((raw ten true i).1:ℝ)
    rw [inverse_rank,(stationary ten i).1]
  · change height (embed ten 19) true (x ten,y ten,v ten) (embed ten i)=((raw ten true i).2:ℝ)
    by_cases eq : i=19
    · subst i; simp [height,v,V]
    · have diff := (embed ten).injective.ne eq
      change (if true=true ∧ rank ten i=rank ten 19 then (V ten:ℝ) else (Y ten (rank ten i):ℝ)) = _
      rw [if_neg (fun h=>diff h.2)]
      change ((raw ten false (atRank ten (rank ten i))).2:ℝ) = ((raw ten true i).2:ℝ)
      rw [inverse_rank,(stationary ten i).2 eq]

theorem single (ten : Bool) : Single (embed ten 19) (x ten,y ten,v ten) {embed ten 1,embed ten 19,embed ten 0} := by
  intro i j k ij ik jk
  have h:=signs ten i j k ij ik jk
  simp only [castTurn,←Int.cast_mul]
  change (if ({i,j,k}:Finset Label)={rank ten 1,rank ten 19,rank ten 0} then _ else _)
  unfold signOK at h
  split at h <;> rename_i eq
  · rw [if_pos eq]; exact_mod_cast h
  · rw [if_neg eq]; exact_mod_cast h

/-- The exact x-ranked plots satisfy the ordinary wall hypotheses. -/
theorem real_wall (ten : Bool) :
    StrictMono (x ten) ∧ embed ten 1 < embed ten 19 ∧ embed ten 19 < embed ten 0 ∧
    y ten (embed ten 19)<v ten ∧ 0<turn (embed ten 19) false (x ten,y ten,v ten)
      (embed ten 1) (embed ten 19) (embed ten 0) ∧
    Single (embed ten 19) (x ten,y ten,v ten) {embed ten 1,embed ten 19,embed ten 0} ∧
    E107ZeroCrossingSeed.MatchesSeed (place (x ten) (y ten) ∘ embed ten) ∧
    Below (place (x ten) (y ten) ∘ embed ten) ∧ Ordered (place (x ten) (y ten) ∘ embed ten) := by
  obtain ⟨ordered,ab,bc,rise,turnPos⟩:=axes ten
  rw [prior_points]
  refine ⟨?_,ab,bc,?_,?_,single ten,E107CrossingCapacityExamples.matches_seed ten false,
    (E107CrossingCapacityExamples.stationary_side ten).2⟩
  · intro i j ij;change (X ten i:ℝ)<(X ten j:ℝ);exact_mod_cast ordered i j ij
  · change (Y ten (rank ten 19):ℝ)<(V ten:ℝ);exact_mod_cast rise
  · rw [castTurn];exact_mod_cast turnPos

theorem realized (ten : Bool) :
    (crossings (place (x ten) (y ten) ∘ embed ten)).card=(if ten then 10 else 12) ∧
    (crossings (place (x ten) (y ten) ∘ embed ten) \ exceptionPairs).card=3 ∧
    ConvexIndependent ℝ ((place (x ten) (y ten) ∘ embed ten) ∘ seven) ∧
    ConvexIndependent ℝ ((place (x ten) (height (embed ten 19) true (x ten,y ten,v ten)) ∘ embed ten) ∘ seven) := by
  rw [prior_points,after_points]
  obtain ⟨total,counted⟩:=E107CrossingCapacityExamples.attained ten
  exact ⟨total,counted,E107CrossingCapacityExamples.common_cycle ten false,
    E107CrossingCapacityExamples.common_cycle ten true⟩

#print axioms prior_points
#print axioms after_points
#print axioms single
#print axioms real_wall
#print axioms realized
end E107CrossingCapacityWalls
