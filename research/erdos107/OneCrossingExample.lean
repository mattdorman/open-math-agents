import OneCrossingWall

/-! # A real 33-point wall with exactly one chord crossing

The fixture uses the same stationary seed, up to positive uniform
scaling. Its thirteen opposite-side points include one whose open
segment to flank 2 intersects the anchor chord. The other 220 segments
miss. Horizontal ranks are included in the integer file and are checked
against the actual coordinates below.
-/
namespace E107OneCrossingExample
open Lean Elab Term Finset E107OneCrossing E107ZeroCrossing
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107ManyWedgeCertificate (coordinate referenceTurn)
open E107ZeroCrossingSources (coords)
open E107MutationSaturation (Point orient)
open scoped Classical

private meta def readInput : TermElabM (Array (ℤ×ℤ) × Array Nat × ℤ) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok d := Json.parse (←IO.FS.readFile (dir / "one_crossing_example.json")) | throwError "invalid example"
  let .ok p := d.getObjValAs? (Array (List Int)) "ranked_points" | throwError "missing ranked points"
  let .ok s := d.getObjValAs? (Array Nat) "label_to_rank" | throwError "missing ranks"
  let .ok h := d.getObjValAs? Int "new_height" | throwError "missing height"
  unless p.size=33 && p.all (fun v=>v.length=2) && s.size=33 && s.all (fun i=>i<33) do
    throwError "unexpected 33-point drawing dimensions"
  return (p.map (fun v=>(v[0]!,v[1]!)),s,h)

elab "singleCrossingFixture%" : term => return toExpr (←readInput)
private def data : Array (ℤ×ℤ) × Array Nat × ℤ := singleCrossingFixture%
private def rank (i : Label) : Label := ⟨data.2.1[i.val]!%33,by omega⟩
private def X (i : Label) : ℤ := data.1[i.val]!.1
private def Y (i : Label) : ℤ := data.1[i.val]!.2
private def V : ℤ := data.2.2
private def det (moved : Bool) := turn (rank 19) moved (X,Y,V)
private def D (i j k : Label) := det false (rank i) (rank j) (rank k)

private theorem ranks_unique : ∀ i j : Label, rank i=rank j → i=j := by decide +kernel
def embed : Label ↪ Label := ⟨rank,fun _ _ => ranks_unique _ _⟩
noncomputable def x (i : Label) : ℝ := (X i : ℝ)
noncomputable def y (i : Label) : ℝ := (Y i : ℝ)
noncomputable def v : ℝ := (V : ℝ)

private theorem cast_det (w : Bool) (i j k : Label) :
    turn (embed 19) w (x,y,v) i j k=(det w i j k : ℝ) := by
  have heights (i : Label) : height (embed 19) w (x,y,v) i = (height (F:=ℤ) (rank 19) w (X,Y,V) i : ℝ) := by
    change (if w=true ∧ i=rank 19 then (V:ℝ) else (Y i:ℝ)) =
      ((if w=true ∧ i=rank 19 then V else Y i : ℤ) : ℝ)
    by_cases h : w=true ∧ i=rank 19 <;> simp [h]
  simp only [det,turn,heights,x,Int.cast_sub,Int.cast_mul]

private theorem castD (i j k : Label) : orient ((place x y ∘ embed) i) ((place x y ∘ embed) j)
    ((place x y ∘ embed) k)=(D i j k : ℝ) :=
  (old_turn (embed 19) x y v ..).symm.trans (cast_det false ..)

private def productTurn (i j k : Label) := det false i j k * det true i j k
private def correct (i j k : Label) : Prop :=
  if ({i,j,k}:Finset Label)={rank 1,rank 19,rank 0} then productTurn i j k<0 else 0<productTurn i j k
private instance (i j k : Label) : Decidable (correct i j k) := by unfold correct; infer_instance

set_option maxHeartbeats 0 in
private theorem sorted_turns : ∀ i j k : Label, i<j → j<k → correct i j k := by decide +kernel

private theorem swap_first (i j k : Label) : correct i j k ↔ correct j i k := by
  have eq : productTurn i j k=productTurn j i k := by unfold productTurn det turn; ring
  simp only [correct,insert_comm i j,eq]

private theorem swap_last (i j k : Label) : correct i j k ↔ correct i k j := by
  have eq : productTurn i j k=productTurn i k j := by unfold productTurn det turn; ring
  have sets : ({i,j,k}:Finset Label)={i,k,j} := by ext n; simp only [mem_insert,mem_singleton]; tauto
  simp only [correct,sets,eq]

private theorem all_turns (i j k : Label) (ij : i≠j) (ik : i≠k) (jk : j≠k) : correct i j k := by
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with l|l
    · exact sorted_turns _ _ _ h l
    · rcases lt_or_gt_of_ne ik with t|t
      · exact (swap_last ..).mpr (sorted_turns _ _ _ t l)
      · exact (swap_last ..).mpr ((swap_first ..).mpr (sorted_turns _ _ _ t h))
  · rcases lt_or_gt_of_ne ik with l|l
    · exact (swap_first ..).mpr (sorted_turns _ _ _ h l)
    · rcases lt_or_gt_of_ne jk with t|t
      · exact (swap_first ..).mpr ((swap_last ..).mpr (sorted_turns _ _ _ t l))
      · exact (swap_first ..).mpr ((swap_last ..).mpr ((swap_first ..).mpr (sorted_turns _ _ _ t h)))

theorem single : Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} := by
  intro i j k ij ik jk
  have h := all_turns i j k ij ik jk
  simp only [cast_det,←Int.cast_mul]
  change (if ({i,j,k}:Finset Label)={rank 1,rank 19,rank 0} then (productTurn i j k : ℝ)<0 else 0<(productTurn i j k : ℝ))
  unfold correct at h
  split at h <;> rename_i eq
  · rw [if_pos eq]; exact_mod_cast h
  · rw [if_neg eq]; exact_mod_cast h

private def numerator : ℤ := 4453926180313094000000000000000000000
private noncomputable def scale : ℝ := (numerator : ℝ)/1909
set_option maxHeartbeats 0 in
private theorem scaled_data : ∀ i : Label, i.val<19 →
    1909*X (rank i)=numerator*(coordinate coords i).1 ∧
    1909*Y (rank i)=numerator*(coordinate coords i).2 := by decide +kernel

theorem matches_seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ embed) := by
  have ratio (a b : ℤ) (eq : 1909*a=numerator*b) : (a:ℝ)=scale*(b:ℝ) := by
    have eq' : (1909:ℝ)*(a:ℝ)=(numerator:ℝ)*(b:ℝ) := by exact_mod_cast eq
    dsimp only [scale]
    field_simp
    linarith only [eq']
  have points (i : Label) (hi : i.val<19) : (place x y ∘ embed) i =
      (scale*((coordinate coords i).1:ℝ),scale*((coordinate coords i).2:ℝ)) := by
    exact Prod.ext (ratio _ _ (scaled_data i hi).1) (ratio _ _ (scaled_data i hi).2)
  intro i j k hi hj hk nz
  rw [points i hi,points j hj,points k hk]
  let t : ℝ := (referenceTurn coords i j k : ℝ)
  have pos : 0<t^2 := sq_pos_of_ne_zero (by dsimp [t]; exact_mod_cast nz)
  have sc : 0<scale := by norm_num [scale,numerator]
  calc
    0 < scale^2*t^2 := mul_pos (sq_pos_of_pos sc) pos
    _ = _ := by dsimp [t,referenceTurn,orient]; push_cast; ring

set_option maxHeartbeats 0 in
private theorem numbers :
    (∀ i j : Label, i<j → X i<X j) ∧ rank 1<rank 19 ∧ rank 19<rank 0 ∧ Y (rank 19)<V ∧
    0<D 1 19 0 ∧ (∀ z, Extra z → D 0 1 z<0) ∧
    ∀ r z, Wing r → Extra z → (D 0 r z<0 ∧ 0<D 1 r z ↔ r=2 ∧ z=20) := by decide +kernel

theorem real_wall :
    StrictMono x ∧ embed 1<embed 19 ∧ embed 19<embed 0 ∧ y (embed 19)<v ∧
    0<turn (embed 19) false (x,y,v) (embed 1) (embed 19) (embed 0) ∧
    Single (embed 19) (x,y,v) {embed 1,embed 19,embed 0} ∧ Below (place x y ∘ embed) := by
  obtain ⟨asc,ab,bc,rise,positive,low,_⟩ := numbers
  refine ⟨?_,ab,bc,?_,?_,single,?_⟩
  · intro i j ij; change (X i:ℝ)<(X j:ℝ); exact_mod_cast asc i j ij
  · change (Y (rank 19):ℝ)<(V:ℝ); exact_mod_cast rise
  · rw [cast_det]; exact_mod_cast positive
  · intro z ez; rw [castD]; exact_mod_cast low z ez

theorem unique_pair : crossings (place x y ∘ embed)={(2,20)} := by
  obtain ⟨_,_,_,_,_,low,table⟩ := numbers
  have hit (r z : Label) (wr : Wing r) (ez : Extra z) :
      Crosses (place x y ∘ embed) r z ↔ r=2 ∧ z=20 := by
    have hi := E107ZeroCrossingSeed.above_of_seed matches_seed r wr
    have lo := real_wall.2.2.2.2.2.2 z ez
    rw [Crosses,segments_meet_iff hi lo]
    change (orient ((place x y ∘ embed) 0) ((place x y ∘ embed) r) ((place x y ∘ embed) z)<0 ∧
      0<orient ((place x y ∘ embed) 1) ((place x y ∘ embed) r) ((place x y ∘ embed) z)) ↔ _
    rw [castD,castD]
    exact_mod_cast table r z wr ez
  ext ⟨r,z⟩
  rw [mem_crossings,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨wr,ez,cross⟩; exact (hit r z wr ez).mp cross
  · rintro ⟨rfl,rfl⟩; exact ⟨by decide,by decide,(hit 2 20 (by decide) (by decide)).mpr ⟨rfl,rfl⟩⟩

#print axioms single
#print axioms matches_seed
#print axioms real_wall
#print axioms unique_pair
end E107OneCrossingExample
