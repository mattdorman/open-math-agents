import PairExtensions

/-! # Sharpness for cores of arbitrary size

Take two separated portions of a downward parabola and translate the right
portion upward. Every pair on the left extends the entire right core.
A convex set meeting the core can use at most two points on the left.
-/

namespace E107SharpPairExtensions

open Finset E107AdjacentHull E107RepairClique

private def parabola (h x : ℚ) : Point := (x, h - x^2)
private abbrev lowPoint := parabola 0
private def highPoint (s : ℚ) := parabola ((2*s)^2)
private def low (s x : ℚ) : Prop := 0 ≤ x ∧ x < s
private def high (s u : ℚ) : Prop := s ≤ u ∧ u < 2*s

private def leftFactor (s x y u : ℚ) := (2*s)^2 - (u-x)*(u-y)
private def rightFactor (s x u v : ℚ) := (2*s)^2 + (u-x)*(v-x)

private theorem left_pos {s x y u : ℚ} (hx : low s x) (hy : low s y) (hu : high s u) :
    0 < leftFactor s x y u := by
  obtain ⟨x0,xs⟩ := hx
  obtain ⟨y0,ys⟩ := hy
  obtain ⟨su,us⟩ := hu
  have a := mul_lt_mul_of_pos_right (show u-x < 2*s by linarith) (show 0 < u-y by linarith)
  have b := mul_lt_mul_of_pos_left (show u-y < 2*s by linarith) (show 0 < 2*s by linarith)
  unfold leftFactor
  rw [sq]
  exact sub_pos.mpr (a.trans b)

private theorem right_pos {s x u v : ℚ} (hx : low s x) (hu : high s u) (hv : high s v) :
    0 < rightFactor s x u v := by
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr (hx.2.trans_le hu.1))
    (sub_pos.mpr (hx.2.trans_le hv.1)))

private theorem same_area (h x y z : ℚ) : area (parabola h x) (parabola h y) (parabola h z) =
    -((y-x)*(z-x)*(z-y)) := by unfold area parabola; ring

private theorem left_area (s x y u : ℚ) : area (lowPoint x) (lowPoint y) (highPoint s u) =
    (y-x)*leftFactor s x y u := by unfold area lowPoint highPoint parabola leftFactor; ring

private theorem right_area (s x u v : ℚ) : area (lowPoint x) (highPoint s u) (highPoint s v) =
    -((v-u)*rightFactor s x u v) := by unfold area lowPoint highPoint parabola rightFactor; ring

private theorem same_four (h x y z w : ℚ) :
    0 ≤ four (parabola h x) (parabola h y) (parabola h z) (parabola h w) := by
  unfold four
  simp only [same_area]
  calc
    _ = ((y-x)*(z-x)*(w-x)*(z-y)*(w-y)*(w-z))^2 := by ring
    _ ≥ 0 := sq_nonneg _

private theorem one_left {s x u v w : ℚ} (hx : low s x)
    (hu : high s u) (hv : high s v) (hw : high s w) :
    0 ≤ four (lowPoint x) (highPoint s u) (highPoint s v) (highPoint s w) := by
  have uv := right_pos hx hu hv
  have uw := right_pos hx hu hw
  have vw := right_pos hx hv hw
  have nonneg := mul_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg ((v-u)*(w-u)*(w-v))) uv.le) uw.le) vw.le
  calc
    0 ≤ _ := nonneg
    _ = _ := by unfold four; rw [right_area,right_area,right_area]; unfold highPoint; rw [same_area]; ring

private theorem two_left {s x y u v : ℚ} (hx : low s x) (hy : low s y)
    (hu : high s u) (hv : high s v) :
    0 ≤ four (lowPoint x) (lowPoint y) (highPoint s u) (highPoint s v) := by
  have n₁ := mul_nonneg (sq_nonneg ((y-x)*(v-u))) (left_pos hx hy hu).le
  have n₂ := mul_nonneg n₁ (left_pos hx hy hv).le
  have n₃ := mul_nonneg n₂ (right_pos hx hu hv).le
  have nonneg := mul_nonneg n₃ (right_pos hy hu hv).le
  calc
    0 ≤ _ := nonneg
    _ = _ := by unfold four; rw [left_area,left_area,right_area,right_area]; ring

private theorem three_left {s x y z u : ℚ} (hx : low s x) (hy : low s y) (hz : low s z)
    (hu : high s u) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    four (highPoint s u) (lowPoint x) (lowPoint y) (lowPoint z) < 0 := by
  rw [quad_swap12 (lowPoint x) (highPoint s u),quad_swap23 (lowPoint x) (lowPoint y) (highPoint s u),
    quad_swap34 (lowPoint x) (lowPoint y) (lowPoint z) (highPoint s u)]
  have nz : (y-x)*(z-x)*(z-y) ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xz.symm)) (sub_ne_zero.mpr yz.symm)
  have pos := mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero nz) (left_pos hx hy hu))
    (left_pos hx hz hu)) (left_pos hy hz hu)
  calc
    _ = -(((y-x)*(z-x)*(z-y))^2 * leftFactor s x y u * leftFactor s x z u * leftFactor s y z u) := by
      unfold four; rw [same_area,left_area,left_area,left_area]; ring
    _ < 0 := neg_neg_of_pos pos

private def span (m : ℕ) : ℚ := (m : ℚ)+2
private def leftMap : ℕ ↪ Point where
  toFun i := lowPoint i
  inj' := by intro i j h; have e := congrArg Prod.fst h; change (i:ℚ)=(j:ℚ) at e; exact_mod_cast e

private def rightMap (m : ℕ) : ℕ ↪ Point where
  toFun i := highPoint (span m) (span m+i)
  inj' := by
    intro i j h
    have e := congrArg Prod.fst h
    change span m+(i:ℚ)=span m+(j:ℚ) at e
    exact_mod_cast add_left_cancel e

def extenders (m : ℕ) : Finset Point := (range (m+2)).map leftMap
def core (m : ℕ) : Finset Point := (range m).map (rightMap m)

private theorem left_coordinates {m : ℕ} {p : Point} (hp : p∈extenders m) :
    ∃ x : ℚ, low (span m) x ∧ p=lowPoint x := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
  refine ⟨i,⟨Nat.cast_nonneg _,?_⟩,rfl⟩
  unfold span
  exact_mod_cast mem_range.mp hi

private theorem right_coordinates {m : ℕ} {p : Point} (hp : p∈core m) :
    ∃ u : ℚ, high (span m) u ∧ p=highPoint (span m) u := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
  have im : (i:ℚ) < m := by exact_mod_cast mem_range.mp hi
  refine ⟨span m+i,⟨by linarith [Nat.cast_nonneg (α:=ℚ) i],?_⟩,rfl⟩
  unfold span
  linarith

private theorem cyclic (a b c : Point) : area a b c=area b c a := by unfold area; ring

private theorem general (m : ℕ) : GP (core m ∪ extenders m) := by
  have same {h x y z : ℚ} (xy : parabola h x ≠ parabola h y) (xz : parabola h x ≠ parabola h z)
      (yz : parabola h y ≠ parabola h z) : area (parabola h x) (parabola h y) (parabola h z)≠0 := by
    rw [same_area]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (fun e=>xy (congrArg _ e.symm))) (sub_ne_zero.mpr (fun e=>xz (congrArg _ e.symm))))
      (sub_ne_zero.mpr (fun e=>yz (congrArg _ e.symm))))
  have llr {x y u : ℚ} (hx : low (span m) x) (hy : low (span m) y) (hu : high (span m) u)
      (xy : lowPoint x ≠ lowPoint y) : area (lowPoint x) (lowPoint y) (highPoint (span m) u) ≠ 0 := by
    rw [left_area]; exact mul_ne_zero (sub_ne_zero.mpr (fun e=>xy (congrArg _ e.symm))) (left_pos hx hy hu).ne'
  have lrr {x u v : ℚ} (hx : low (span m) x) (hu : high (span m) u) (hv : high (span m) v)
      (uv : highPoint (span m) u ≠ highPoint (span m) v) : area (lowPoint x) (highPoint (span m) u) (highPoint (span m) v) ≠ 0 := by
    rw [right_area]; exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr
      (fun e=>uv (congrArg _ e.symm))) (right_pos hx hu hv).ne')
  intro p hp q hq r hr pq pr qr
  rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq <;>
    rcases mem_union.mp hr with hr|hr
  · obtain ⟨_,_,rfl⟩:=right_coordinates hp; obtain ⟨_,_,rfl⟩:=right_coordinates hq
    obtain ⟨_,_,rfl⟩:=right_coordinates hr; exact same pq pr qr
  · obtain ⟨_,hu,rfl⟩:=right_coordinates hp; obtain ⟨_,hv,rfl⟩:=right_coordinates hq
    obtain ⟨_,hx,rfl⟩:=left_coordinates hr; rw [←cyclic]; exact lrr hx hu hv pq
  · obtain ⟨_,hu,rfl⟩:=right_coordinates hp; obtain ⟨_,hx,rfl⟩:=left_coordinates hq
    obtain ⟨_,hv,rfl⟩:=right_coordinates hr; rw [cyclic]; exact lrr hx hv hu pr.symm
  · obtain ⟨_,hu,rfl⟩:=right_coordinates hp; obtain ⟨_,hx,rfl⟩:=left_coordinates hq
    obtain ⟨_,hy,rfl⟩:=left_coordinates hr; rw [cyclic]; exact llr hx hy hu qr
  · obtain ⟨_,hx,rfl⟩:=left_coordinates hp; obtain ⟨_,hu,rfl⟩:=right_coordinates hq
    obtain ⟨_,hv,rfl⟩:=right_coordinates hr; exact lrr hx hu hv qr
  · obtain ⟨_,hx,rfl⟩:=left_coordinates hp; obtain ⟨_,hu,rfl⟩:=right_coordinates hq
    obtain ⟨_,hy,rfl⟩:=left_coordinates hr; rw [←cyclic]; exact llr hy hx hu pr.symm
  · obtain ⟨_,hx,rfl⟩:=left_coordinates hp; obtain ⟨_,hy,rfl⟩:=left_coordinates hq
    obtain ⟨_,hu,rfl⟩:=right_coordinates hr; exact llr hx hy hu pq
  · obtain ⟨_,_,rfl⟩:=left_coordinates hp; obtain ⟨_,_,rfl⟩:=left_coordinates hq
    obtain ⟨_,_,rfl⟩:=left_coordinates hr; exact same pq pr qr

private theorem compatible (m : ℕ) (p : Point) (hp : p∈extenders m) (q : Point) (hq : q∈extenders m) :
    E107AdjacentHull.Poly (insert p (insert q (core m))) := by
  obtain ⟨x,hx,rfl⟩ := left_coordinates hp
  obtain ⟨y,hy,rfl⟩ := left_coordinates hq
  apply (poly_insert _ _).mpr
  constructor
  · apply (poly_insert _ _).mpr
    constructor
    · intro a ha b hb c hc d hd
      obtain ⟨_,_,rfl⟩:=right_coordinates ha; obtain ⟨_,_,rfl⟩:=right_coordinates hb
      obtain ⟨_,_,rfl⟩:=right_coordinates hc; obtain ⟨_,_,rfl⟩:=right_coordinates hd
      exact same_four _ _ _ _ _
    · intro a ha b hb c hc
      obtain ⟨_,hu,rfl⟩:=right_coordinates ha; obtain ⟨_,hv,rfl⟩:=right_coordinates hb
      obtain ⟨_,hw,rfl⟩:=right_coordinates hc; exact one_left hy hu hv hw
  · apply (faces_insert _ _ _).mpr
    constructor
    · intro a ha b hb c hc
      obtain ⟨_,hu,rfl⟩:=right_coordinates ha; obtain ⟨_,hv,rfl⟩:=right_coordinates hb
      obtain ⟨_,hw,rfl⟩:=right_coordinates hc; exact one_left hx hu hv hw
    · intro a ha b hb
      obtain ⟨_,hu,rfl⟩:=right_coordinates ha; obtain ⟨_,hv,rfl⟩:=right_coordinates hb
      exact two_left hx hy hu hv

/-- A convex subset meeting the core uses at most two extenders. -/
theorem no_larger_polygon (m : ℕ) {H : Finset Point} (inside : H⊆core m ∪ extenders m)
    (poly : E107AdjacentHull.Poly H) : H.card ≤ m+2 := by
  classical
  by_cases hx : H⊆extenders m
  · simpa [extenders] using card_le_card hx
  obtain ⟨k,hk,kx⟩ := Finset.not_subset.mp hx
  have kc := (mem_union.mp (inside hk)).resolve_right kx
  have maxLeft : (H ∩ extenders m).card≤2 := by
    by_contra! large
    obtain ⟨T,ts,sz⟩ := (H∩extenders m).exists_subset_card_eq (show 3≤(H∩extenders m).card by omega)
    obtain ⟨u,v,w,uv,uw,vw,rfl⟩ := card_eq_three.mp sz
    have um := mem_inter.mp (ts (show u∈({u,v,w}:Finset Point) by simp))
    have vm := mem_inter.mp (ts (show v∈({u,v,w}:Finset Point) by simp))
    have wm := mem_inter.mp (ts (show w∈({u,v,w}:Finset Point) by simp))
    have good := poly k hk u um.1 v vm.1 w wm.1
    obtain ⟨u',hu,rfl⟩ := left_coordinates um.2; obtain ⟨v',hv,rfl⟩ := left_coordinates vm.2
    obtain ⟨w',hw,rfl⟩ := left_coordinates wm.2; obtain ⟨_,hK,rfl⟩ := right_coordinates kc
    exact (not_lt_of_ge good) (three_left hu hv hw hK (fun e=>uv (congrArg _ e))
      (fun e=>uw (congrArg _ e)) (fun e=>vw (congrArg _ e)))
  have unionEq : H∩core m ∪ H∩extenders m = H := by rw [←inter_union_distrib_left,inter_eq_left.mpr inside]
  have bound := card_union_le (H∩core m) (H∩extenders m)
  rw [unionEq] at bound
  have maxCore : (H∩core m).card ≤ m := by simpa [core] using card_le_card (inter_subset_right (s₁:=H) (s₂:=core m))
  omega

/-- The uniform construction matches the upper bound for every positive core size. -/
theorem sharpness (m : ℕ) :
    (core m).card=m ∧ (extenders m).card=m+2 ∧ Disjoint (core m) (extenders m) ∧
    GP (core m ∪ extenders m) ∧
    (∀ p∈extenders m,∀q∈extenders m,p≠q → E107AdjacentHull.Poly (insert p (insert q (core m)))) ∧
    ¬∃ H⊆core m ∪ extenders m,H.card=m+3 ∧ E107AdjacentHull.Poly H := by
  refine ⟨by simp [core],by simp [extenders],?_,general m,fun p hp q hq _=>compatible m p hp q hq,?_⟩
  · rw [disjoint_left]
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := right_coordinates hp
    obtain ⟨x,hx,same⟩ := left_coordinates hq
    have eq : u=x := congrArg Prod.fst same
    rw [←eq] at hx
    exact (not_lt_of_ge hu.1) hx.2
  · rintro ⟨H,inside,sz,poly⟩
    have bound := no_larger_polygon m inside poly
    omega

#print axioms no_larger_polygon
#print axioms sharpness
end E107SharpPairExtensions
