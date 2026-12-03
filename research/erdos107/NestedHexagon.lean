import NestedLines

/-! # Two ways to grow a convex hexagon

Take an edge a,c of a convex polygon and let Y consist of its remaining
vertices. Each candidate in X lies strictly inside every triangle a,c,y.
Suppose the endpoints a,c form a convex quadruple with every pair from X.
For each triple from X the four-point test at a is the opposite of its
test at every y in Y. A failing triple therefore extends all of Y. If
none fails, both endpoints extend all of X together.
-/

namespace E107NestedHexagon
open Finset E107AdjacentHull E107RepairClique E107NestedLines
open scoped Classical

/-- The triangles and pairwise comparisons use only the chosen polygon and
the candidate points. Its edge need not support the ambient configuration. -/
structure Nested (a c : Point) (Y X : Finset Point) : Prop where
  general : GP (insert a (insert c (Y∪X)))
  nonempty : Y.Nonempty
  above : ∀y∈Y, 0<area a c y
  outer : E107AdjacentHull.Poly (insert a (insert c Y))
  inside : ∀x∈X,∀y∈Y,Inside a c y x
  pairs : ∀u∈X,∀v∈X,u≠v → 0<four a c u v

variable {a c : Point} {Y X : Finset Point}

private theorem cycle (p q r : Point) : area p q r=area r p q := by unfold area; ring

private theorem rooted_product (a b u v w : Point) :
    four a u v w * four b u v w =
      (area a u v*area b u v)*(area a u w*area b u w)*(area a v w*area b v w)*(area u v w)^2 := by
  unfold four
  ring

private theorem signs_agree {a b u v w : Point}
    (uv : 0<area a u v*area b u v) (uw : 0<area a u w*area b u w)
    (vw : 0<area a v w*area b v w) (good : 0≤four a u v w) : 0≤four b u v w := by
  by_cases flat : area u v w=0
  · simp [four,flat]
  have pos : 0<four a u v w*four b u v w := by
    rw [rooted_product]; exact mul_pos (mul_pos (mul_pos uv uw) vw) (sq_pos_of_ne_zero flat)
  exact (((mul_pos_iff.mp pos).resolve_right (fun n=>good.not_gt n.1)).2).le

private theorem same_from_reference {d u v : ℚ} (hu : 0<d*u) (hv : 0<d*v) : 0<u*v := by
  rcases mul_pos_iff.mp hu with ⟨p,q⟩|⟨p,q⟩
  · exact mul_pos q (((mul_pos_iff.mp hv).resolve_right (fun n=>p.not_gt n.1)).2)
  · exact mul_pos_of_neg_of_neg q (((mul_pos_iff.mp hv).resolve_left (fun n=>p.not_gt n.1)).2)

private theorem apart_from_reference {d u v : ℚ} (hu : d*u<0) (hv : d*v<0) : 0<u*v :=
  same_from_reference (d:= -d) (by simpa using neg_pos.mpr hu) (by simpa using neg_pos.mpr hv)

private theorem nonflat {p q r : Point} (h : 0<area p q r) : p≠q ∧ p≠r ∧ q≠r := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [area,mul_comm] at h

private theorem xmem {x : Point} (hx:x∈X) : x∈insert a (insert c (Y∪X)) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hx))

private theorem ymem {y : Point} (hy:y∈Y) : y∈insert a (insert c (Y∪X)) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hy))

private theorem xheight (N : Nested a c Y X) {x : Point} (hx:x∈X) : 0<area a c x := by
  obtain ⟨y,hy⟩:=N.nonempty
  exact (N.inside x hx y hy).1

private theorem outer_quad (N : Nested a c Y X) {i j : Point} (hi:i∈Y) (hj:j∈Y) (ij:i≠j) :
    0<four a c i j := by
  obtain ⟨ac,ai,ci⟩:=nonflat (N.above i hi)
  obtain ⟨_,aj,cj⟩:=nonflat (N.above j hj)
  apply quad_pos_of_gp N.general (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
    (ymem hi) (ymem hj) ac ai aj ci cj ij
  exact N.outer a (by simp) c (by simp) i (by simp [hi]) j (by simp [hj])

private theorem old_face (N : Nested a c Y X) : Faces a Y :=
  ((faces_insert a c Y).mp ((poly_insert a _).mp N.outer).2).1

private theorem changed_root (N : Nested a c Y X) {x : Point} (hx:x∈X) : Faces x Y := by
  intro i hi j hj k hk
  by_cases ij : i=j
  · subst j; simp [four,area,mul_comm]
  by_cases ik : i=k
  · subst k; simp [four,area,mul_comm]
  by_cases jk : j=k
  · subst k; simp [four,area,mul_comm]
  have side {r s} (hr:r∈Y) (hs:s∈Y) (rs:r≠s) :=
    interior_same_side (N.inside x hx r hr) (N.above s hs) (outer_quad N hr hs rs)
  exact signs_agree (side hi hj ij) (side hi hk ik) (side hj hk jk) (old_face N _ hi _ hj _ hk)

/-- Both blocks meet the two-plus-two quadruple test. Each inner pair
therefore extends the entire outer set, regardless of its size. -/
theorem inner_pair_extends_outer (N : Nested a c Y X) {u v : Point}
    (hu:u∈X) (hv:v∈X) (uv:u≠v) : E107AdjacentHull.Poly (insert u (insert v Y)) := by
  obtain ⟨base,_⟩:=(poly_insert c Y).mp ((poly_insert a _).mp N.outer).1
  apply (poly_insert u _).mpr
  refine ⟨(poly_insert v Y).mpr ⟨base,changed_root N hv⟩,
    (faces_insert u v Y).mpr ⟨changed_root N hu,?_⟩⟩
  intro i hi j hj
  by_cases ij : i=j
  · subst j; simp [four,area,mul_comm]
  have across {y} (hy:y∈Y) := apex_opposite_side (N.inside u hu y hy) (xheight N hv) (N.pairs u hu v hv uv)
  have inward {x} (hx:x∈X) := interior_same_side (N.inside x hx i hi) (N.above j hj) (outer_quad N hi hj ij)
  have first := apart_from_reference (across hi) (across hj)
  have second := same_from_reference (inward hu) (inward hv)
  have shift : area u v i=area i u v := cycle u v i
  have shift' : area u v j=area j u v := cycle u v j
  simpa only [four,shift,shift',mul_assoc] using (mul_pos first second).le

private theorem roots_opposite (N : Nested a c Y X) {u v w y : Point}
    (hu:u∈X) (hv:v∈X) (hw:w∈X) (uv:u≠v) (uw:u≠w) (vw:v≠w) (hy:y∈Y) :
    four a u v w * four y u v w < 0 := by
  have line {p q} (hp:p∈X) (hq:q∈X) (pq:p≠q) :=
    apex_opposite_side (N.inside p hp y hy) (xheight N hq) (N.pairs p hp q hq pq)
  have nz := N.general _ (xmem hu) _ (xmem hv) _ (xmem hw) uv uw vw
  rw [rooted_product]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (line hu hv uv) (line hu hw uw)) (line hv hw vw)) (sq_pos_of_ne_zero nz)

/-- A triple extends all the outer vertices exactly when it fails the
quadruple test at the base endpoint. The test at every outer vertex reverses. -/
theorem outer_triple_iff (N : Nested a c Y X) {u v w : Point}
    (hu:u∈X) (hv:v∈X) (hw:w∈X) (uv:u≠v) (uw:u≠w) (vw:v≠w) :
    E107AdjacentHull.Poly (insert u (insert v (insert w Y))) ↔ four a u v w<0 := by
  constructor
  · intro poly
    obtain ⟨y,hy⟩:=N.nonempty
    have pos := poly y (by simp [hy]) u (by simp) v (by simp) w (by simp)
    exact ((mul_neg_iff.mp (roots_opposite N hu hv hw uv uw vw hy)).resolve_left (fun t=>pos.not_gt t.2)).1
  · intro bad
    apply adjoin_three (inner_pair_extends_outer N hu hv uv) (inner_pair_extends_outer N hu hw uw)
      (inner_pair_extends_outer N hv hw vw)
    intro y hy
    exact (((mul_neg_iff.mp (roots_opposite N hu hv hw uv uw vw hy)).resolve_left (fun t=>bad.not_gt t.1)).2).le

/-- If every triple passes the endpoint test, both endpoints extend all the
inner points at once. Conversely the larger polygon certifies every test. -/
theorem base_polygon_iff (N : Nested a c Y X) :
    E107AdjacentHull.Poly (insert a (insert c X)) ↔ Faces a X := by
  constructor
  · exact fun whole=>((faces_insert a c X).mp ((poly_insert a _).mp whole).2).1
  · intro faces
    have fresh : a∉X := fun h=>(nonflat (xheight N h)).2.1 rfl
    have base := poly_of_root_faces N.general (mem_insert_self ..) (fun _ h=>xmem h) fresh faces
    have same {i j} (hi:i∈X) (hj:j∈X) (ij:i≠j) :=
      base_same_side (xheight N hi) (xheight N hj) (N.pairs i hi j hj ij)
    have other : Faces c X := by
      intro i hi j hj k hk
      by_cases ij : i=j
      · subst j; simp [four,area,mul_comm]
      by_cases ik : i=k
      · subst k; simp [four,area,mul_comm]
      by_cases jk : j=k
      · subst k; simp [four,area,mul_comm]
      exact signs_agree (same hi hj ij) (same hi hk ik) (same hj hk jk) (faces _ hi _ hj _ hk)
    refine (poly_insert a _).mpr ⟨(poly_insert c X).mpr ⟨base,other⟩,(faces_insert a c X).mpr ⟨faces,?_⟩⟩
    intro i hi j hj
    by_cases ij : i=j
    · subst j; simp [four,area,mul_comm]
    exact (N.pairs i hi j hj ij).le

/-- Either the base and all the inner vertices form a convex polygon, or
three inner vertices form a convex polygon with all the other outer vertices. -/
theorem two_polygons (N : Nested a c Y X) :
    E107AdjacentHull.Poly (insert a (insert c X)) ∨
      ∃u∈X,∃v∈X,∃w∈X,u≠v ∧ u≠w ∧ v≠w ∧ E107AdjacentHull.Poly (insert u (insert v (insert w Y))) := by
  classical
  by_cases allFaces : Faces a X
  · exact Or.inl ((base_polygon_iff N).mpr allFaces)
  · obtain ⟨u,hu,v,hv,w,hw,bad⟩ : ∃u∈X,∃v∈X,∃w∈X,four a u v w<0 := by
      simpa only [Faces,not_forall,not_le,exists_prop] using allFaces
    obtain ⟨_,_,_,uv,uw,vw⟩:=distinct_of_four_neg bad
    exact Or.inr ⟨u,hu,v,hv,w,hw,uv,uw,vw,(outer_triple_iff N hu hv hw uv uw vw).mpr bad⟩

/-- Four outer and five inner vertices give a seven-point result in both cases. -/
theorem seven_from_repair (N : Nested a c Y X) (fourOuter : Y.card=4) (fiveInner : X.card=5) :
    ∃H⊆insert a (insert c (Y∪X)),H.card=7 ∧ E107AdjacentHull.Poly H := by
  classical
  obtain ⟨y,hy⟩:=N.nonempty
  have ac := (nonflat (N.above y hy)).1
  have ap : a∉X := fun h=>(nonflat (xheight N h)).2.1 rfl
  have cp : c∉X := fun h=>(nonflat (xheight N h)).2.2 rfl
  rcases two_polygons N with together|other
  · refine ⟨insert a (insert c X),insert_subset_insert _ (insert_subset_insert _ subset_union_right),?_,together⟩
    simp [ac,ap,cp,fiveInner]
  · obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,poly⟩:=other
    have fresh {x : Point} (hx:x∈X) : x∉Y := by
      intro h
      exact (nonflat (N.inside x hx x h).2.1).2.2 rfl
    refine ⟨insert u (insert v (insert w Y)),insert_subset (xmem hu)
      (insert_subset (xmem hv) (insert_subset (xmem hw) (fun _ h=>ymem h))),?_,poly⟩
    simp [uv,uw,vw,fresh hu,fresh hv,fresh hw,fourOuter]

#print axioms inner_pair_extends_outer
#print axioms outer_triple_iff
#print axioms base_polygon_iff
#print axioms two_polygons
#print axioms seven_from_repair
end E107NestedHexagon
