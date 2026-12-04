import WallEdgeChart
import ChainForcing

/-! # Two oppositely placed angular blocks

The two endpoint orders agree within each block and disagree between blocks.
A cap from the northwest block and a cup from the southeast block are convex
together. Two blocks of seven already give a supported hexagon or a heptagon.
-/
namespace E107SkewWallBlocks
open Finset SignType E107AdjacentHull E107EdgeChainChart E107WallEdgeChart
open scoped Classical

private theorem reverse_area (u v w : Point) : area w v u = -area u v w := by unfold area; ring

private theorem swap_last (u v w : Point) : area u w v = -area u v w := by unfold area; ring

private theorem cycle_area (u v w : Point) : area v w u = area u v w := by unfold area; ring

theorem angular_inj {n} {h : Point} {p : Fin n → Point}
    (order : ∀ i j, i < j → 0 < area h (p i) (p j)) : Function.Injective p := by
  intro i j e
  rcases lt_trichotomy i j with ij | eq | ji
  · have := order i j ij
    simp [e,area,mul_comm] at this
  · exact eq
  · have := order j i ji
    simp [e,area,mul_comm] at this

theorem points_card {n} {p : Fin n → Point} (inj : Function.Injective p) : (points p).card = n := by
  simp [points,card_image_of_injective _ inj]

theorem subpoints {m n} (p : Fin m → Point) (f : Fin n → Fin m) :
    points (p ∘ f) ⊆ points p := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem p (mem_univ (f i))

def fourMap {n} (i j k l : Fin n) (ij : i<j) (jk : j<k) (kl : k<l) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i,j,k,l] (Fin.strictMono_iff_lt_succ.mpr (by
    intro e; fin_cases e <;> first | exact ij | exact jk | exact kl))

private def threeMap {n} (i j k : Fin n) (ij : i<j) (jk : j<k) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i,j,k] (Fin.strictMono_iff_lt_succ.mpr (by
    intro e; fin_cases e <;> first | exact ij | exact jk))

/-- An odd cycle of shifts forces consecutive triples of the same color.
This is the (4,4) cups-caps count on seven ordered labels. -/
theorem same_shift (C : Fin 7 → Fin 7 → Fin 7 → Prop) :
    ∃ f : Fin 4 ↪o Fin 7, C (f 0) (f 1) (f 2) ↔ C (f 1) (f 2) (f 3) := by
  by_contra none
  have diff (i j k l : Fin 7) (ij : i<j) (jk : j<k) (kl : k<l) :
      ¬ (C i j k ↔ C j k l) := fun e => none ⟨fourMap i j k l ij jk kl,e⟩
  have e1 := diff 0 1 2 3 (by decide) (by decide) (by decide)
  have e2 := diff 1 2 3 4 (by decide) (by decide) (by decide)
  have e3 := diff 2 3 4 5 (by decide) (by decide) (by decide)
  have e4 := diff 3 4 5 6 (by decide) (by decide) (by decide)
  have e5 := diff 2 4 5 6 (by decide) (by decide) (by decide)
  have e6 := diff 1 2 4 5 (by decide) (by decide) (by decide)
  have e7 := diff 0 1 2 4 (by decide) (by decide) (by decide)
  tauto

private def joined {m n} (p : Fin m → Point) (q : Fin n → Point) : Fin (n+m) → Point :=
  Fin.addCases q (fun i => p i.rev)

private theorem joined_points {m n} (p : Fin m → Point) (q : Fin n → Point) :
    points (joined p q) = points p ∪ points q := by
  ext v
  simp only [points,mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inr ⟨j,by simp [joined]⟩
    | right j => exact Or.inl ⟨j.rev,by simp [joined]⟩
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Fin.natAdd n j.rev,by simp [joined]⟩
    · exact ⟨Fin.castAdd m j,by simp [joined]⟩

private theorem right_lt {m n} {i j : Fin m} (h : Fin.natAdd n i < Fin.natAdd n j) : i<j :=
  Nat.lt_of_add_lt_add_left (show n+i.val < n+j.val from h)

/-- The mixed signs determine a convex order on the whole union: first take
the cup in increasing order, then the cap in decreasing order. -/
theorem cap_cup_union {m n} {p : Fin m → Point} {q : Fin n → Point}
    (cap : E107ChainForcing.StrictCap p) (cup : Turns q)
    (ppq : ∀ i j k, i<j → area (p i) (p j) (q k)<0)
    (pqq : ∀ i j k, j<k → 0<area (p i) (q j) (q k)) :
    E107AdjacentHull.Poly (points p ∪ points q) := by
  rw [← joined_points]
  apply convex_of_turns
  intro i j k
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases
  all_goals simp only [joined,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left i j k => exact cup _ _ _ ij jk
  case left.left.right i j k =>
    rw [cycle_area (p k.rev) (q i) (q j)]
    exact (pqq _ _ _ ij).le
  case left.right.right i j k =>
    rw [reverse_area (p k.rev) (p j.rev) (q i)]
    exact neg_nonneg.mpr ((ppq _ _ _ (Fin.rev_lt_rev.mpr (right_lt jk))).le)
  case right.right.right i j k =>
    rw [reverse_area (p k.rev) (p j.rev) (p i.rev)]
    exact neg_nonneg.mpr ((cap _ _ _ (Fin.rev_lt_rev.mpr (right_lt jk))
      (Fin.rev_lt_rev.mpr (right_lt ij))).le)
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk; omega

private theorem cap_poly {n} {p : Fin n → Point} (cap : E107ChainForcing.StrictCap p) :
    E107AdjacentHull.Poly (points p) := by
  have all : points (p ∘ Fin.rev) = points p := by
    ext z
    simp only [points,mem_image,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨i.rev,h⟩,fun ⟨i,h⟩ => ⟨i.rev,by simpa using h⟩⟩
  rw [← all]
  apply convex_of_turns
  intro i j k ij jk
  change 0 ≤ area (p i.rev) (p j.rev) (p k.rev)
  rw [reverse_area (p k.rev) (p j.rev) (p i.rev)]
  exact neg_nonneg.mpr ((cap _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)).le)

theorem supported {a c : Point} {p : Fin 4 → Point} (ac : a≠c)
    (height : ∀ i, 0<area a c (p i)) (atA : E107ChainForcing.Angular a p)
    (atC : E107ChainForcing.Angular c p) (cup : ConsecutiveTurns p) :
    let H := insert a (insert c (points p))
    H.card=6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c := by
  refine ⟨card_with_edge ac height atA,(polygon_iff_consecutive height atA atC).mpr cup,
    by simp,by simp,ac,?_⟩
  intro z hza za zc
  have hz : z∈points p := by simpa [za,zc] using hza
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact height i

/-- Under opposite separation of two internally aligned blocks, every pair
from the northwest block turns negatively with a southeast point, and every
pair from the southeast block turns positively with a northwest point. -/
theorem skew_mixed_signs {m n} {a c o : Point} {p : Fin m → Point} {q : Fin n → Point}
    (ho : 0<area a c o) (hp : ∀ i, 0<area a c (p i)) (hq : ∀ i, 0<area a c (q i))
    (ap : E107ChainForcing.Angular a p) (cp : E107ChainForcing.Angular c p)
    (aq : E107ChainForcing.Angular a q) (cq : E107ChainForcing.Angular c q)
    (left : ∀ i j, 0<area a (p i) (q j)) (right : ∀ i j, 0<area c (q j) (p i)) :
    (∀ i j k, i<j → area (p i) (p j) (q k)<0) ∧
    (∀ i j k, j<k → 0<area (p i) (q j) (q k)) := by
  let t := chart a c o
  have px {i j} (h : i<j) : (t (p i)).1<(t (p j)).1 := (ray_orders ho (hp i) (hp j)).1.mpr (ap _ _ h)
  have py {i j} (h : i<j) : (t (p i)).2<(t (p j)).2 := (ray_orders ho (hp i) (hp j)).2.mpr (cp _ _ h)
  have qx {i j} (h : i<j) : (t (q i)).1<(t (q j)).1 := (ray_orders ho (hq i) (hq j)).1.mpr (aq _ _ h)
  have qy {i j} (h : i<j) : (t (q i)).2<(t (q j)).2 := (ray_orders ho (hq i) (hq j)).2.mpr (cq _ _ h)
  have acrossX i j : (t (p i)).1<(t (q j)).1 := (ray_orders ho (hp i) (hq j)).1.mpr (left i j)
  have acrossY i j : (t (q j)).2<(t (p i)).2 := (ray_orders ho (hq j) (hp i)).2.mpr (right i j)
  constructor
  · intro i j k ij
    have s : area (t (p i)) (t (p j)) (t (q k))<0 := sub_neg.mpr
      ((mul_neg_of_pos_of_neg (sub_pos.mpr (px ij)) (sub_neg.mpr (acrossY i k))).trans
       (mul_pos (sub_pos.mpr (py ij)) (sub_pos.mpr (acrossX i k))))
    exact sign_eq_neg_one_iff.mp ((chart_sign ho (hp i) (hp j) (hq k)).symm.trans (sign_neg s))
  · intro i j k jk
    have s : 0<area (t (q j)) (t (q k)) (t (p i)) := sub_pos.mpr
      ((mul_neg_of_pos_of_neg (sub_pos.mpr (qy jk)) (sub_neg.mpr (acrossX i j))).trans
        (mul_pos (sub_pos.mpr (qx jk)) (sub_pos.mpr (acrossY i j))))
    rw [cycle_area (t (p i)) (t (q j)) (t (q k))] at s
    exact sign_eq_one_iff.mp ((chart_sign ho (hp i) (hq j) (hq k)).symm.trans (sign_pos s))

theorem seven_by_seven {a c : Point} {p q : Fin 7 → Point} (ac : a≠c)
    (hp : ∀ i, 0<area a c (p i)) (hq : ∀ i, 0<area a c (q i))
    (ap : E107ChainForcing.Angular a p) (cp : E107ChainForcing.Angular c p)
    (aq : E107ChainForcing.Angular a q) (cq : E107ChainForcing.Angular c q)
    (left : ∀ i j, 0<area a (p i) (q j)) (right : ∀ i j, 0<area c (q j) (p i)) :
    (∃ f : Fin 4 ↪o Fin 7, let H := insert a (insert c (points (p ∘ f)))
      H.card=6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) ∨
    ∃ H ⊆ points p ∪ points q, H.card=7 ∧ E107AdjacentHull.Poly H := by
  obtain ⟨f,pair⟩ := same_shift (fun i j k => 0≤area (p i) (p j) (p k))
  let u := p ∘ f
  change (0≤area (u 0) (u 1) (u 2)) ↔ 0≤area (u 1) (u 2) (u 3) at pair
  have au : E107ChainForcing.Angular a u := fun i j h => ap _ _ (f.strictMono h)
  by_cases first : 0≤area (u 0) (u 1) (u 2)
  · apply Or.inl
    refine ⟨f,supported ac (fun i => hp (f i)) au (fun i j h => cp _ _ (f.strictMono h)) ?_⟩
    have last := pair.mp first
    intro i j k ij jk
    have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> assumption
  · apply Or.inr
    have cap := E107ChainForcing.cap_of_consecutive (k:=2) au (by
      intro i; fin_cases i
      · exact lt_of_not_ge first
      · exact lt_of_not_ge (fun h => first (pair.mpr h)))
    by_cases three : ∃ i j k, i<j ∧ j<k ∧ 0≤area (q i) (q j) (q k)
    · obtain ⟨i,j,k,ij,jk,good⟩ := three
      let g := threeMap i j k ij jk
      let v := q ∘ g
      have cup : Turns v := by
        intro x y z xy yz
        have : x=0 ∧ y=1 ∧ z=2 := by omega
        obtain ⟨rfl,rfl,rfl⟩ := this
        exact good
      obtain ⟨ppq,pqq⟩ := skew_mixed_signs (hp 0) hp hq ap cp aq cq left right
      have dis : Disjoint (points u) (points v) := by
        apply disjoint_left.mpr
        intro z hz hw
        obtain ⟨i',_,rfl⟩ := mem_image.mp hz
        obtain ⟨j',_,eq⟩ := mem_image.mp hw
        have pos := left (f i') (g j')
        change q (g j')=p (f i') at eq
        simp [eq,area,mul_comm] at pos
      refine ⟨points u ∪ points v,union_subset_union (subpoints p f) (subpoints q g),?_,
        cap_cup_union cap cup (fun i j k h => ppq _ _ _ (f.strictMono h))
          (fun i j k h => pqq _ _ _ (g.strictMono h))⟩
      rw [card_union_of_disjoint dis,points_card (angular_inj au),
        points_card (angular_inj (h:=a) (p:=v) (fun i j h => aq _ _ (g.strictMono h)))]
    · exact ⟨points q,subset_union_right,points_card (angular_inj aq),
        cap_poly (fun i j k ij jk => lt_of_not_ge (fun h => three ⟨i,j,k,ij,jk,h⟩))⟩

#print axioms same_shift
#print axioms cap_cup_union
#print axioms skew_mixed_signs
#print axioms seven_by_seven
end E107SkewWallBlocks
