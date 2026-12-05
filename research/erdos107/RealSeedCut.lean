import NineteenSeedCut
import RealWallGeometry

/-! # A real stationary seven from eleven opposite-side observers

The nineteen seed labels may include both anchors. The only orientation
comparisons involve pairs of seed vertices in the same viewing class
and pairs of observers as seen from one seed. The output names a single
seven-set in ordinary convex position before and after the real move.
-/
namespace E107RealSeedCut

open Finset SignType E107AdjacentHull E107EdgeChainChart E107RationalWall E107RealWallEdge
open E107MutationWall E107NineteenSeedCut E107RealWallGeometry

/-- Seven stationary labels in ordinary convex position at both ends. -/
def StationarySeven {m r t} (b : Fin m) (x y : Fin m → ℝ) (v : ℝ)
    (P : Fin r → Fin m) (Y : Fin t → Fin m) : Prop :=
  ∃ S ⊆ univ.image P ∪ univ.image Y, b ∉ S ∧ S.card=7 ∧
    InConvexPosition x y S ∧ InConvexPosition x (height b true (x,y,v)) S

private theorem transfer {n r t : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin r → Fin n) (Y : Fin t → Fin n) (pb : ∀i,P i≠b) (yb : ∀j,Y j≠b)
    {T : Finset (Fin r)} (h : RayClasses (turn b false (x,y,v)) P Y T)
    (force : ∀ {p' : Fin r → Point} {y' : Fin t → Point} {M : Finset Point},
      GP M → points p' ⊆ M → points y' ⊆ M → RayClasses area p' y' T → E107OppositePairLines.Seven M) :
    StationarySeven b x y v P Y := by
  classical
  obtain ⟨p,q,wall,signs,old,_⟩ := rational_model order ab bc rise positive single
  let M := univ.image P ∪ univ.image Y
  have pos {i j k} (h : 0 < turn b false (x,y,v) i j k) : 0 < area (p i) (p j) (p k) :=
    sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
  have allSub : M.map p ⊆ univ.map p := map_subset_map.mpr (subset_univ _)
  have gp : GP (M.map p) := fun _ h _ j _ k => wall.before _ (allSub h) _ (allSub j) _ (allSub k)
  have mapped : M.map p = points (p ∘ P) ∪ points (p ∘ Y) := by
    simp only [M,points,map_eq_image,image_union,image_image,Function.comp_def]
  have views : RayClasses area (p ∘ P) (p ∘ Y) T :=
    ⟨fun k i j ij side => pos (h.rays k i j ij side),
      fun i hi j k jk => pos (h.front i hi j k jk),
      fun i hi j k jk => pos (h.back i hi j k jk)⟩
  have taking := force gp (mapped.symm ▸ subset_union_left) (mapped.symm ▸ subset_union_right) views
  obtain ⟨H,sub,size,poly⟩ := taking
  obtain ⟨S,inside,rfl⟩ := subset_map_iff.mp sub
  have away : b∉S := by
    intro h
    rcases mem_union.mp (inside h) with hp|hy
    · obtain ⟨i,_,eq⟩:=mem_image.mp hp;exact pb i eq
    · obtain ⟨i,_,eq⟩:=mem_image.mp hy;exact yb i eq
  have count : S.card=7 := by simpa only [card_map] using size
  have regular (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k) : turn b false (x,y,v) i j k≠0 := by
    have both := single i j k ij ik jk
    have nz : turn b false (x,y,v) i j k * turn b true (x,y,v) i j k ≠ 0 := by
      change (if _ then _ else _) at both
      split at both <;> first | exact both.ne | exact both.ne'
    exact (mul_ne_zero_iff.mp nz).1
  have ind := (polygon_iff_convex b x y v S count order regular).mp ((old S).mpr poly)
  refine ⟨S,inside,away,count,ind,?_⟩
  have equal : vertices x (height b true (x,y,v)) S = vertices x y S := by
    change S.image (fun i => (x i,height b true (x,y,v) i)) = S.image (fun i => (x i,y i))
    apply image_congr
    intro i hi
    simp [height,show i≠b from fun e=>away (e ▸ hi)]
  unfold InConvexPosition
  rw [equal]
  exact ind

/-- At least eighteen seed vertices suffice. One of the nineteen stationary
seed vertices can have arbitrary observer comparisons. -/
theorem real_eighteen {n r : ℕ} (enough : 18 ≤ r) {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin r → Fin n) (Y : Fin 11 → Fin n) (pb : ∀i,P i≠b) (yb : ∀j,Y j≠b)
    {T : Finset (Fin r)} (h : RayClasses (turn b false (x,y,v)) P Y T) :
    StationarySeven b x y v P Y :=
  transfer order ab bc rise positive single P Y pb yb h (fun gp ps ys looks => eighteen_eleven enough gp ps ys looks)

/-- The class-selected survivor is present in both original real drawings. -/
theorem real_eleven {n : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 19 → Fin n) (Y : Fin 11 → Fin n) (pb : ∀i,P i≠b) (yb : ∀j,Y j≠b)
    {T : Finset (Fin 19)} (h : RayClasses (turn b false (x,y,v)) P Y T) :
    StationarySeven b x y v P Y :=
  transfer order ab bc rise positive single P Y pb yb h (fun gp ps ys looks => nineteen_eleven gp ps ys looks)

/-- With eleven old labels, seven forward and two backward seed vertices
suffice. All remaining flanks and observers are unrestricted. -/
theorem real_nine {n r : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin r → Fin n) (Y : Fin 11 → Fin n) (pb : ∀i,P i≠b) (yb : ∀j,Y j≠b)
    {T : Finset (Fin r)} (h : RayClasses (turn b false (x,y,v)) P Y T)
    (big : 7≤T.card) (small : 2≤Tᶜ.card) : StationarySeven b x y v P Y :=
  transfer order ab bc rise positive single P Y pb yb h
    (fun _ ps ys looks => class_eleven ps ys looks big small)

/-- Five old vertices suffice with seventeen forward and two backward seed
vertices. The class labels can be interspersed in the original drawing. -/
theorem real_five {n r : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin r → Fin n) (Y : Fin 5 → Fin n) (pb : ∀i,P i≠b) (yb : ∀j,Y j≠b)
    {T : Finset (Fin r)} (h : RayClasses (turn b false (x,y,v)) P Y T)
    (big : 17≤T.card) (small : 2≤Tᶜ.card) : StationarySeven b x y v P Y :=
  transfer order ab bc rise positive single P Y pb yb h
    (fun gp ps ys looks => class_five gp ps ys looks big small)

/-- Seven old vertices suffice for a seven-by-seven split of the seed. -/
theorem real_seven {n r : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin r → Fin n) (Y : Fin 7 → Fin n) (pb : ∀i,P i≠b) (yb : ∀j,Y j≠b)
    {T : Finset (Fin r)} (h : RayClasses (turn b false (x,y,v)) P Y T)
    (big : 7≤T.card) (other : 7≤Tᶜ.card) : StationarySeven b x y v P Y :=
  transfer order ab bc rise positive single P Y pb yb h
    (fun _ ps ys looks => class_seven ps ys looks big other)

#print axioms real_eighteen
#print axioms real_eleven
#print axioms real_nine
#print axioms real_five
#print axioms real_seven
end E107RealSeedCut
