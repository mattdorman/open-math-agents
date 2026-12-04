import WallEdgeChart

/-! # Looking at the replacement side from inside the supporting edge

List the points on the positive side of ac in angular order from d on [a,c].
A four-cup in this order gives a hexagon on ac provided its first pair is in
order from c and its last pair is in order from a. In a list of seventeen
points, those tests concern only the first fifteen and the last fifteen.
-/

namespace E107ObliqueWall
open Finset SignType E107AdjacentHull E107EdgeChainChart E107WallEdgeChart

/-- Oriented area, written over an arbitrary ordered field so that the
endpoint propagation applies to both the real and rational drawings. -/
def det {F : Type*} [CommRing F] (p q r : F × F) : F :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

def eye {F : Type*} [CommRing F] (a c : F × F) (t : F) : F × F :=
  ((1-t)*a.1+t*c.1, (1-t)*a.2+t*c.2)

theorem eye_turn {F : Type*} [CommRing F] (a c u v : F × F) (t : F) :
    det (eye a c t) u v = (1-t)*det a u v + t*det c u v := by unfold eye det; ring

section
variable {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem forward {d c u v w : F × F} (hu : 0 ≤ det d c u) (hv : 0 ≤ det d c v)
    (duv : 0 < det d u v) (duw : 0 < det d u w) (dvw : 0 < det d v w)
    (old : 0 < det c u v) (turn : 0 ≤ det u v w) :
    0 < det c u w ∧ 0 < det c v w := by
  have one : det d u v * det c u w = det c u v * det d u w + det d c u * det u v w := by
    unfold det; ring
  have two : det d u v * det c v w = det c u v * det d v w + det d c v * det u v w := by
    unfold det; ring
  exact ⟨(mul_pos_iff_of_pos_left duv).mp (one.trans_gt (add_pos_of_pos_of_nonneg
      (mul_pos old duw) (mul_nonneg hu turn))),
    (mul_pos_iff_of_pos_left duv).mp (two.trans_gt (add_pos_of_pos_of_nonneg
      (mul_pos old dvw) (mul_nonneg hv turn)))⟩

private theorem backward {a d u v w : F × F} (hv : 0 ≤ det a d v) (hw : 0 ≤ det a d w)
    (duv : 0 < det d u v) (duw : 0 < det d u w) (dvw : 0 < det d v w)
    (old : 0 < det a v w) (turn : 0 ≤ det u v w) :
    0 < det a u v ∧ 0 < det a u w := by
  have one : det a u v * det d v w = det d u v * det a v w + det a d v * det u v w := by
    unfold det; ring
  have two : det a u w * det d v w = det d u w * det a v w + det a d w * det u v w := by
    unfold det; ring
  exact ⟨(mul_pos_iff_of_pos_right dvw).mp (one.trans_gt (add_pos_of_pos_of_nonneg
      (mul_pos duv old) (mul_nonneg hv turn))),
    (mul_pos_iff_of_pos_right dvw).mp (two.trans_gt (add_pos_of_pos_of_nonneg
      (mul_pos duw old) (mul_nonneg hw turn)))⟩

/-- A cup ordered from an intermediate observer agrees with both endpoint
orders as soon as the first pair agrees at c and the last pair agrees at a. -/
theorem first_last {a c : F × F} {t : F} {p : Fin 4 → F × F}
    (lo : 0 ≤ t) (hi : t ≤ 1) (height : ∀ i, 0 ≤ det a c (p i))
    (order : ∀ i j, i < j → 0 < det (eye a c t) (p i) (p j))
    (cup : ∀ i j k, i < j → j < k → 0 ≤ det (p i) (p j) (p k))
    (first : 0 < det c (p 0) (p 1)) (last : 0 < det a (p 2) (p 3)) :
    ∀ i j, i < j → 0 < det a (p i) (p j) ∧ 0 < det c (p i) (p j) := by
  let d := eye a c t
  have left (i) : 0 ≤ det a d (p i) := by
    rw [show det a d (p i) = t*det a c (p i) by unfold d eye det; ring]
    exact mul_nonneg lo (height i)
  have right (i) : 0 ≤ det d c (p i) := by
    rw [show det d c (p i) = (1-t)*det a c (p i) by unfold d eye det; ring]
    exact mul_nonneg (sub_nonneg.mpr hi) (height i)
  have f {i j k : Fin 4} (ij : i < j) (jk : j < k) (h : 0 < det c (p i) (p j)) :=
    forward (right i) (right j) (order i j ij) (order i k (ij.trans jk)) (order j k jk) h (cup i j k ij jk)
  have g {i j k : Fin 4} (ij : i < j) (jk : j < k) (h : 0 < det a (p j) (p k)) :=
    backward (left j) (left k) (order i j ij) (order i k (ij.trans jk)) (order j k jk) h (cup i j k ij jk)
  have x : (0:Fin 4)<1 := by decide
  have y : (1:Fin 4)<2 := by decide
  have z : (2:Fin 4)<3 := by decide
  obtain ⟨c02,c12⟩ := f x y first
  obtain ⟨c03,c13⟩ := f x (y.trans z) first
  have c23 := (f y z c12).2
  obtain ⟨a12,a13⟩ := g y z last
  obtain ⟨a02,a03⟩ := g (x.trans y) z last
  have a01 := (g x y a12).1
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert ij; decide) | (constructor <;> assumption)

end

/-- Only two comparisons at the outer endpoints are needed for a four-cup
observed from the intermediate point. -/
theorem cup_on_edge {a c : Point} {t : ℚ} {p : Fin 4 → Point} (ac : a ≠ c)
    (lo : 0 ≤ t) (hi : t ≤ 1) (height : ∀ i, 0 < area a c (p i))
    (atD : ∀ i j, i < j → 0 < area (eye a c t) (p i) (p j)) (cup : Turns p)
    (first : 0 < area c (p 0) (p 1)) (last : 0 < area a (p 2) (p 3)) :
    let H := insert a (insert c (points p))
    H.card = 6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c := by
  have both := first_last lo hi (fun i => (height i).le) atD cup first last
  have ra (i j) (h : i < j) := (both i j h).1
  have rc (i j) (h : i < j) := (both i j h).2
  refine ⟨card_with_edge ac height ra,(polygon_iff_turns height ra rc).mpr cup,by simp,by simp,ac,?_⟩
  intro u hu ua uc
  have old : u ∈ points p := by simpa [ua,uc] using hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp old
  exact height i

/-- In a seventeen-point list the first pair of any four-subsequence lies
in positions 1–15 and the last pair in positions 3–17, counted from one. -/
theorem seventeen_cup_on_edge {a c : Point} {t : ℚ} {p : Fin 17 → Point} (ac : a ≠ c)
    (lo : 0 ≤ t) (hi : t ≤ 1) (height : ∀ i, 0 < area a c (p i))
    (atD : ∀ i j, i < j → 0 < area (eye a c t) (p i) (p j))
    (first : ∀ i j : Fin 17, i < j → j.val < 15 → 0 < area c (p i) (p j))
    (last : ∀ i j : Fin 17, i < j → 2 ≤ i.val → 0 < area a (p i) (p j))
    (f : Fin 4 ↪o Fin 17) (cup : Turns (p ∘ f)) :
    let H := insert a (insert c (points (p ∘ f)))
    H.card = 6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c := by
  have h01 := f.strictMono (by decide : (0:Fin 4)<1)
  have h12 := f.strictMono (by decide : (1:Fin 4)<2)
  have h23 := f.strictMono (by decide : (2:Fin 4)<3)
  exact cup_on_edge ac lo hi (fun i => height (f i)) (fun i j h => atD _ _ (f.strictMono h)) cup
    (first _ _ h01 (by omega)) (last _ _ h23 (by omega))

/-- Baek's four-cup-or-heptagon theorem applies to the angular order from
the intermediate observer. The projected points have distinct abscissae.
The indicated initial and final segments can disagree at both ends. -/
theorem guarded_seventeen
    (baek : ∀ z : Fin 17 → Point, StrictMono (fun i => (z i).1) → GP (points z) →
      (∃ f : Fin 4 ↪o Fin 17, Turns (z ∘ f)) ∨ ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (z ∘ f)))
    {a c : Point} {t : ℚ} {p : Fin 17 → Point} (ac : a ≠ c) (lo : 0 ≤ t) (hi : t ≤ 1)
    (gp : GP (points p)) (height : ∀ i, 0 < area a c (p i))
    (atD : ∀ i j, i < j → 0 < area (eye a c t) (p i) (p j))
    (first : ∀ i j : Fin 17, i < j → j.val < 15 → 0 < area c (p i) (p j))
    (last : ∀ i j : Fin 17, i < j → 2 ≤ i.val → 0 < area a (p i) (p j)) :
    (∃ f : Fin 4 ↪o Fin 17, let H := insert a (insert c (points (p ∘ f)))
       H.card = 6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) ∨
      ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (p ∘ f)) := by
  let d := eye a c t
  let v : Point := (d.1+c.1-a.1,d.2+c.2-a.2)
  have same (u : Point) : area d v u = area a c u := by unfold area v d eye; ring
  have side (i) : 0 < area d v (p i) := (same _).symm ▸ height i
  let z := chart d v (p 0) ∘ p
  obtain ⟨ord,regular⟩ := chart_regular (side 0) side atD gp
  rcases baek z ord regular with ⟨f,cup⟩|⟨f,seven⟩
  · apply Or.inl
    refine ⟨f,seventeen_cup_on_edge ac lo hi height atD first last f ?_⟩
    intro i j k ij jk
    exact sign_nonneg_iff.mp ((chart_sign (side 0) (side (f i)) (side (f j)) (side (f k))) ▸
      (sign_nonneg_iff.mpr (cup i j k ij jk)))
  · exact Or.inr ⟨f,(chart_polygon_iff (side 0) (fun i => side (f i))).mp seven⟩

#print axioms first_last
#print axioms cup_on_edge
#print axioms seventeen_cup_on_edge
#print axioms guarded_seventeen
end E107ObliqueWall
