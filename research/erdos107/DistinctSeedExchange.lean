import OppositeWallEdge
import QuartetNecessity
import FailedWindowRectangle

/-! # An interior-swap wall with a replacement on a different seed

The 32 stationary vertices are the earlier integer two-point-selector
control, relabeled and affinely charted so its chosen anchor chord is
horizontal. Label 32 crosses the chord. The gained seven is listed in
its convex order, with a negative quartet in the initial drawing.
-/
namespace E107DistinctSeedExchange
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open E107MutationWall (General)
open E107OppositeWallEdge (VerticalFlip)

abbrev I := Fin 32
abbrev J := Fin 33
abbrev ZPoint := ℤ × ℤ

elab "exchangeCoordinates%" : term => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / "distinct_seed_replacement.json")) | throwError "invalid wall"
  let .ok ps := data.getObjValAs? (Array (List Int)) "stationary" | throwError "missing stationary coordinates"
  let .ok lo := data.getObjValAs? (List Int) "before" | throwError "missing first height"
  let .ok hi := data.getObjValAs? (List Int) "after" | throwError "missing second height"
  unless ps.size=32 && ps.all (fun p=>p.length=2) && lo.length=2 && hi.length=2 do throwError "invalid coordinate count"
  return toExpr ((ps.push lo |>.push hi).map fun q=>(q[0]!,q[1]!))

def coords : Array ZPoint := exchangeCoordinates%
def stationary (i : I) : ZPoint := coords[i.val]!
def position (post : Bool) (i : J) : ZPoint :=
  if post && i=32 then coords[33]! else coords[i.val]!
def det (a b c : ZPoint) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def turn (post : Bool) (i j k : J) := det (position post i) (position post j) (position post k)
def rational (post : Bool) (i : J) : E107AdjacentHull.Point := ((position post i).1,(position post i).2)
noncomputable def realPoint (post : Bool) (i : J) : Point := ((position post i).1,(position post i).2)
noncomputable def fixed (i : I) : Point := ((stationary i).1,(stationary i).2)

private theorem rational_turn (post) (i j k : J) :
    E107AdjacentHull.area (rational post i) (rational post j) (rational post k) = (turn post i j k : ℚ) := by
  simp [E107AdjacentHull.area,rational,turn,det]
theorem real_turn (post) (i j k : J) :
    orient (realPoint post i) (realPoint post j) (realPoint post k) = (turn post i j k : ℝ) := by
  simp [orient,realPoint,turn,det]

set_option maxHeartbeats 0 in
private theorem distinct_x : ∀ post i j,(position post i).1=(position post j).1 → i=j := by decide +kernel

def placement (post : Bool) : J ↪ E107AdjacentHull.Point :=
  ⟨rational post,fun i j eq=>distinct_x post i j (by
    have x:=congrArg Prod.fst eq
    change ((position post i).1:ℚ) = ((position post j).1:ℚ) at x
    exact_mod_cast x)⟩

private def changed : Finset J := {1,32,0}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem changes : ∀ i j k : J,i≠j → i≠k → j≠k →
    if ({i,j,k} : Finset J)=changed then turn false i j k*turn true i j k < 0
    else 0 < turn false i j k*turn true i j k := by decide +kernel

theorem legal : VerticalFlip (placement false) (placement true) univ 1 32 0 := by
  have nz {i j k} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      turn false i j k*turn true i j k≠0 := by
    have h:=changes i j k ij ik jk
    split at h <;> first | exact h.ne | exact h.ne'
  have general (post : Bool) : General (placement post) univ := by
    intro x hx y hy z hz xy xz yz
    obtain ⟨i,_,rfl⟩:=mem_map.mp hx
    obtain ⟨j,_,rfl⟩:=mem_map.mp hy
    obtain ⟨k,_,rfl⟩:=mem_map.mp hz
    have h:=nz (fun eq=>xy (congrArg _ eq)) (fun eq=>xz (congrArg _ eq)) (fun eq=>yz (congrArg _ eq))
    change E107AdjacentHull.area (rational post i) (rational post j) (rational post k)≠0
    rw [rational_turn]
    exact_mod_cast (by cases post <;> first | exact (mul_ne_zero_iff.mp h).1 | exact (mul_ne_zero_iff.mp h).2 : turn post i j k≠0)
  refine ⟨general false,general true,?_,subset_univ _,by decide +kernel,by decide +kernel,rfl,?_,by decide +kernel⟩
  · intro i _ j _ k _ ij ik jk
    have h:=changes i j k ij ik jk
    change if ({i,j,k} : Finset J)=changed then _ else _
    split <;> rename_i eq
    · rw [if_pos eq] at h
      change E107AdjacentHull.area (rational false i) (rational false j) (rational false k) *
        E107AdjacentHull.area (rational true i) (rational true j) (rational true k) < 0
      simp only [rational_turn];exact_mod_cast h
    · rw [if_neg eq] at h
      change 0 < E107AdjacentHull.area (rational false i) (rational false j) (rational false k) *
        E107AdjacentHull.area (rational true i) (rational true j) (rational true k)
      simp only [rational_turn];exact_mod_cast h
  · intro i _ ne
    change rational true i=rational false i
    simp [rational,position,ne]

def gained : Fin 7→J := ![2,3,4,9,0,32,1]
def lost : Fin 7→J := ![24,25,1,32,0,19,20]
def persists : Fin 7→J := ![24,25,1,32,22,19,20]

private def positive (post : Bool) (f : Fin 7→J) : Prop :=
  ∀i j k,i < j → j < k → 0 < turn post (f i) (f j) (f k)
private instance (post f) : Decidable (positive post f) := by unfold positive;infer_instance
private def product (post : Bool) (i j k l : J) :=
  turn post i j k*turn post i j l*turn post i k l*turn post j k l
private theorem witnesses : positive true gained ∧ positive false lost ∧ positive false persists ∧ positive true persists ∧
    product false (gained 0) (gained 4) (gained 5) (gained 6) < 0 ∧
    product true (lost 0) (lost 2) (lost 3) (lost 4) < 0 := by decide +kernel

private theorem convex {post : Bool} {f : Fin 7→J} (yes : positive post f) :
    ConvexIndependent ℝ (realPoint post ∘ f) := by
  apply E107MutationSaturation.convex_of_order
  intro i j k ij jk
  dsimp only [Function.comp_apply];rw [real_turn]
  exact_mod_cast yes i j k ij jk

private theorem blocked {post : Bool} {f : Fin 7→J} (a b c d : Fin 7)
    (bad : product post (f a) (f b) (f c) (f d) < 0) : ¬ConvexIndependent ℝ (realPoint post ∘ f) := by
  intro ind
  have mem (i : Fin 7):realPoint post (f i)∈Set.range (realPoint post ∘ f) := ⟨i,rfl⟩
  have h:=E107QuartetNecessity.nonnegative ind.range (mem a) (mem b) (mem c) (mem d)
  simp only [E107QuartetNecessity.four,real_turn,←Int.cast_mul] at h
  exact bad.not_ge (by exact_mod_cast h)

/-- The named replacement is nonconvex before the wall and convex after it. -/
theorem replacement : ¬ConvexIndependent ℝ (realPoint false ∘ gained) ∧
    ConvexIndependent ℝ (realPoint true ∘ gained) := by
  obtain ⟨new,_,_,_,fail,_⟩:=witnesses
  exact ⟨blocked 0 4 5 6 fail,convex new⟩

/-- The examples of a lost and a surviving seven both include the mover;
the latter omits anchor 0. -/
theorem old_and_survivor : ConvexIndependent ℝ (realPoint false ∘ lost) ∧
    ¬ConvexIndependent ℝ (realPoint true ∘ lost) ∧
    ConvexIndependent ℝ (realPoint false ∘ persists) ∧ ConvexIndependent ℝ (realPoint true ∘ persists) := by
  obtain ⟨_,prior,one,two,_,fail⟩:=witnesses
  exact ⟨convex prior,blocked 0 2 3 4 fail,convex one,convex two⟩

def flank (i : Fin 17) : J := ⟨i.val+2,by omega⟩
noncomputable def wing (i : Fin 17) := realPoint true (flank i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem angular_data :
    (∀i,0 < turn true 0 1 (flank i)) ∧
    (∀i j : Fin 17,i < j → 0 < turn true 0 (flank i) (flank j)) ∧
    (∀i j : Fin 17,i < j → (i≠12 ∨ j≠13) → 0 < turn true 1 (flank i) (flank j)) ∧
    0 < turn true 1 (flank 13) (flank 12) ∧
    (∀i j k : Fin 17,i < j → j < k → turn true (flank i) (flank j) (flank k)≠0) ∧
    (∀l k : Fin 17,l < k → k < 12 → ∀r t : Fin 17,13 < r → r < t →
      ¬(0 < turn true (flank l) (flank k) (flank 13) ∧ 0 < turn true (flank k) (flank 12) (flank r) ∧
        0 < turn true (flank 13) (flank r) (flank t))) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

private theorem cast_area (i j k : J) :
    E107SignedSplit.area (realPoint true i) (realPoint true j) (realPoint true k)=(turn true i j k : ℝ) :=
  real_turn true i j k

/-- All four-flank window choices fail in this 13th-slot frame. -/
theorem failed_windows (l k r t : Fin 17) (lk : l < k) (ku : k < 12) (vr : 13 < r) (rt : r < t) :
    ¬E107FailedWindow.AllPass (realPoint true 0) (realPoint true 1) wing l k 12 13 r t := by
  obtain ⟨high,first,second,flip,regular,fail⟩:=angular_data
  have orders : E107FailedWindow.AngularOrders (realPoint true 0) (realPoint true 1) wing 12 13 := by
    constructor
    · intro i;dsimp only [wing];rw [cast_area];exact_mod_cast high i
    · intro i j ij;dsimp only [wing];rw [cast_area];exact_mod_cast first i j ij
    · intro i j ij ne;dsimp only [wing];rw [cast_area];exact_mod_cast second i j ij ne
    · dsimp only [wing];rw [cast_area];exact_mod_cast flip
    · intro i j k ij jk;dsimp only [wing];rw [cast_area];exact_mod_cast regular i j k ij jk
  intro yes
  have result := (E107FailedWindow.all_pass_iff orders lk ku (by decide) vr rt).mp yes
  simp only [wing,cast_area] at result
  exact fail l k lk ku r t vr rt (by exact_mod_cast result)

#print axioms failed_windows
#print axioms legal
#print axioms replacement
#print axioms old_and_survivor
end E107DistinctSeedExchange
