import EdgeChainChart

/-! # Splicing convex polygons on a fixed supporting edge

The interior vertices of each polygon are indexed in angular order about
the first endpoint. At a shared interior vertex there is exactly one new
turn to check. A common pair allows deletion of the vertices between them
before splicing. The interlaced two-replacement configuration also forces a
heptagon, although the two input hexagons have no common interior edge.
-/

namespace E107EdgeChainSplice

open Finset E107AdjacentHull E107EdgeChainChart
open scoped Classical

/-- The two endpoints and the image of the ordered interior vertices. -/
def vertices {n : ℕ} (a c : Point) (f : Fin n → Point) : Finset Point :=
  insert a (insert c (points f))

/-- A convex polygon with an oriented base and its interior vertices in the
common angular order at the endpoints. -/
structure OrderedPolygon {n : ℕ} (a c : Point) (f : Fin n → Point) : Prop where
  height : ∀ i, 0 < area a c (f i)
  atA : ∀ i j, i < j → 0 < area a (f i) (f j)
  atC : ∀ i j, i < j → 0 < area c (f i) (f j)
  convex : E107AdjacentHull.Poly (vertices a c f)

private theorem in_vertices {n : ℕ} {a c : Point} (f : Fin n → Point) (i : Fin n) :
    f i ∈ vertices a c f :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))

/-- For an actual polygon in general position it suffices to specify the
angular order at the first endpoint. -/
theorem of_polygon {n : ℕ} {a c : Point} {f : Fin n → Point}
    (gp : GP (vertices a c f)) (height : ∀i, 0 < area a c (f i))
    (atA : ∀i j, i < j → 0 < area a (f i) (f j))
    (convex : E107AdjacentHull.Poly (vertices a c f)) : OrderedPolygon a c f := by
  refine ⟨height,atA,?_,convex⟩
  intro i j ij
  have nc (k : Fin n) : c≠f k := by
    intro eq
    have h := height k
    rw [←eq] at h
    simp [area,mul_comm] at h
  have diff : f i ≠ f j := by
    intro eq
    have h := atA i j ij
    rw [eq] at h
    simp [area,mul_comm] at h
  have cm : c ∈ vertices a c f := mem_insert_of_mem (mem_insert_self ..)
  have nz := gp c cm _ (in_vertices f i) _ (in_vertices f j) (nc i) (nc j) diff
  have prod := convex a (mem_insert_self ..) c cm _ (in_vertices f i) _ (in_vertices f j)
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left
    (mul_pos (mul_pos (height i) (height j)) (atA _ _ ij))).mp prod) nz.symm

private theorem own_turns {n : ℕ} {a c : Point} {p : Fin n→Point} (h : OrderedPolygon a c p) :
    Turns p := (polygon_iff_turns h.height h.atA h.atC).mp h.convex

private theorem poly_down {S T : Finset Point} (sub : S⊆T) (h : E107AdjacentHull.Poly T) :
    E107AdjacentHull.Poly S := fun p hp q hq r hr s hs => h p (sub hp) q (sub hq) r (sub hr) s (sub hs)

/-- A subsequence inherits the actual convexity and both ray orders. -/
theorem OrderedPolygon.subseq {m n : ℕ} {a c : Point} {p : Fin n→Point}
    (h : OrderedPolygon a c p) (index : Fin m→Fin n) (order : StrictMono index) :
    OrderedPolygon a c (p ∘ index) := by
  refine ⟨fun i => h.height _,fun i j ij => h.atA _ _ (order ij),
    fun i j ij => h.atC _ _ (order ij),poly_down (insert_subset_insert a ?_) h.convex⟩
  apply insert_subset_insert c
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem p (mem_univ _)

/-- Keep the first chain strictly before i and the second chain from j
onwards. The pivot is the common point f i = g j. -/
noncomputable def splice {m n : ℕ} (f : Fin m→Point) (g : Fin n→Point) (i : Fin m) (j : Fin n) :
    Fin (i.val+(n-(j.val+1))+1)→Point := fun k =>
  if h : k.val < i.val then f ⟨k.val,h.trans i.isLt⟩
  else g ⟨k.val-i.val+j.val,by have := k.isLt; have := j.isLt; omega⟩

private theorem splice_left {m n : ℕ} {f : Fin m→Point} {g : Fin n→Point} {i : Fin m} {j : Fin n}
    (meet : f i=g j) {k : Fin (i.val+(n-(j.val+1))+1)} (hk : k.val ≤ i.val) :
    splice f g i j k = f ⟨k.val,lt_of_le_of_lt hk i.isLt⟩ := by
  by_cases earlier : k.val < i.val
  · simp [splice,earlier]
  · have same : k.val=i.val := by omega
    simp [splice,same,meet]

private theorem splice_right {m n : ℕ} (f : Fin m→Point) (g : Fin n→Point) (i : Fin m) (j : Fin n)
    {k : Fin (i.val+(n-(j.val+1))+1)} (hk : i.val ≤ k.val) :
    splice f g i j k = g ⟨k.val-i.val+j.val,by have := k.isLt; have := j.isLt; omega⟩ := by
  simp [splice,not_lt.mpr hk]

private theorem splice_steps {m n : ℕ} {R : Point→Point→Prop} {f : Fin m→Point} {g : Fin n→Point}
    {i : Fin m} {j : Fin n} (meet : f i=g j)
    (left : ∀s t, s < t → R (f s) (f t)) (right : ∀s t, s < t → R (g s) (g t)) :
    ∀ k : Fin (i.val+(n-(j.val+1))), R (splice f g i j k.castSucc) (splice f g i j k.succ) := by
  intro k
  by_cases before : k.val < i.val
  · rw [splice_left meet (k:=k.castSucc) (by change k.val ≤ i.val; omega),
      splice_left meet (k:=k.succ) (by change k.val+1 ≤ i.val; omega)]
    exact left _ _ (show k.val < k.val+1 by omega)
  · rw [splice_right f g i j (k:=k.castSucc) (by change i.val ≤ k.val; omega),
      splice_right f g i j (k:=k.succ) (by change i.val ≤ k.val+1; omega)]
    exact right _ _ (show k.val-i.val+j.val < (k.val+1)-i.val+j.val by omega)

private theorem splice_height {m n : ℕ} {a c : Point} {f : Fin m→Point} {g : Fin n→Point}
    (L : OrderedPolygon a c f) (R : OrderedPolygon a c g) (i : Fin m) (j : Fin n) :
    ∀k, 0 < area a c (splice f g i j k) := by
  intro k
  unfold splice
  split
  · exact L.height _
  · exact R.height _

/-- The boundary turn condition is vacuous when an arm ends at the pivot. -/
def Bridge {m n : ℕ} (f : Fin m→Point) (g : Fin n→Point) (i : Fin m) (j : Fin n) : Prop :=
  ∀u : Fin m, u.val+1=i.val → ∀w : Fin n, w.val=j.val+1 → 0 ≤ area (f u) (f i) (g w)

/-- A nonnegative boundary turn suffices to splice two convex polygons of
arbitrary sizes, keeping the first prefix and the second suffix. -/
theorem splice_of_bridge {m n : ℕ} {a c : Point} {f : Fin m→Point} {g : Fin n→Point}
    (L : OrderedPolygon a c f) (R : OrderedPolygon a c g) (i : Fin m) (j : Fin n) (meet : f i=g j)
    (bridge : Bridge f g i j) : OrderedPolygon a c (splice f g i j) := by
  have height := splice_height L R i j
  obtain ⟨atA,atC⟩ := ray_orders_of_steps height (splice_steps (R:=fun x y => 0 < area a x y) meet L.atA R.atA) (splice_steps (R:=fun x y => 0 < area c x y) meet L.atC R.atC)
  refine ⟨height,atA,atC,(polygon_iff_consecutive height atA atC).mpr ?_⟩
  intro s t u st tu
  by_cases onLeft : u.val ≤ i.val
  · rw [splice_left meet (k:=s) (by omega),splice_left meet (k:=t) (by omega),splice_left meet onLeft]
    exact own_turns L _ _ _ (show s.val < t.val by omega) (show t.val < u.val by omega)
  by_cases onRight : i.val ≤ s.val
  · rw [splice_right f g i j onRight,splice_right f g i j (k:=t) (by omega),splice_right f g i j (k:=u) (by omega)]
    exact own_turns R _ _ _ (show s.val-i.val+j.val < t.val-i.val+j.val by omega)
      (show t.val-i.val+j.val < u.val-i.val+j.val by omega)
  have same : t.val=i.val := by omega
  rw [splice_left meet (k:=s) (by omega),splice_left meet (k:=t) same.le,splice_right f g i j (k:=u) (by omega)]
  have center : (⟨t.val,lt_of_le_of_lt same.le i.isLt⟩ : Fin m)=i := Fin.ext same
  rw [center]
  exact bridge _ (by change s.val+1=i.val; omega) _ (by change u.val-i.val+j.val=j.val+1; omega)

/-- Convexity of this particular splice requires the same local turn. -/
theorem splice_iff_bridge {m n : ℕ} {a c : Point} {f : Fin m→Point} {g : Fin n→Point}
    (L : OrderedPolygon a c f) (R : OrderedPolygon a c g) (i : Fin m) (j : Fin n) (meet : f i=g j) :
    E107AdjacentHull.Poly (vertices a c (splice f g i j)) ↔ Bridge f g i j := by
  refine ⟨?_,fun h => (splice_of_bridge L R i j meet h).convex⟩
  intro poly u hu w hw
  have height := splice_height L R i j
  obtain ⟨atA,atC⟩ := ray_orders_of_steps height (splice_steps (R:=fun x y => 0 < area a x y) meet L.atA R.atA) (splice_steps (R:=fun x y => 0 < area c x y) meet L.atC R.atC)
  have turns := (polygon_iff_turns height atA atC).mp poly
  let e : Fin (i.val+(n-(j.val+1))+1) := ⟨u.val,by omega⟩
  let b : Fin (i.val+(n-(j.val+1))+1) := ⟨i.val,by omega⟩
  let t : Fin (i.val+(n-(j.val+1))+1) := ⟨i.val+1,by have := w.isLt; omega⟩
  have turn := turns e b t (show u.val < i.val by omega) (show i.val < i.val+1 by omega)
  rw [splice_left meet (k:=e) (by change u.val ≤ i.val; omega),
    splice_left meet (k:=b) (le_refl _),splice_right f g i j (k:=t) (by change i.val ≤ i.val+1; omega)] at turn
  have endEq : (⟨t.val-i.val+j.val,by dsimp [t]; omega⟩ : Fin n)=w := by apply Fin.ext; dsimp [t]; omega
  rwa [endEq] at turn

/-- Every point of the splice belongs to one of its parent polygons. -/
theorem splice_subset {m n : ℕ} (a c : Point) (f : Fin m→Point) (g : Fin n→Point) (i : Fin m) (j : Fin n) :
    vertices a c (splice f g i j) ⊆ vertices a c f ∪ vertices a c g := by
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact mem_union_left _ (mem_insert_self ..)
  rcases mem_insert.mp h with rfl|h
  · exact mem_union_left _ (mem_insert_of_mem (mem_insert_self ..))
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  unfold splice
  split
  · exact mem_union_left _ (in_vertices f _)
  · exact mem_union_right _ (in_vertices g _)

private theorem before_card {m n : ℕ} {a c : Point} {p : Fin n→Point} (h : OrderedPolygon a c p) (ac : a≠c) (len : m ≤ n) :
    ∃H⊆vertices a c p, a∈H ∧ c∈H ∧ H.card=m+2 ∧ E107AdjacentHull.Poly H := by
  let index : Fin m→Fin n := fun k => k.castLE len
  have order : StrictMono index := fun _ _ lt => lt
  have short := h.subseq index order
  refine ⟨vertices a c (p ∘ index),insert_subset_insert a (insert_subset_insert c ?_),
    mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),card_with_edge ac short.height short.atA,short.convex⟩
  intro z hz
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem p (mem_univ _)


/-- A polygon of the specified size in M retaining both endpoints of the base. -/
def GainOn (M : Finset Point) (a c : Point) (size : ℕ) : Prop :=
  ∃H⊆M, a∈H ∧ c∈H ∧ H.card=size ∧ E107AdjacentHull.Poly H

private theorem distinct_base {n : ℕ} {a c : Point} {f : Fin n→Point}
    (L : OrderedPolygon a c f) (i : Fin n) : a≠c := by
  rintro rfl
  have height := L.height i
  simp [area] at height

/-- A shared point appearing later in the first polygon forces a larger
polygon whenever the entering edge of the first makes a nonnegative turn
with the leaving edge of the second. -/
theorem rank_splice_gain {n : ℕ} {a c : Point} {f g : Fin n→Point}
    (L : OrderedPolygon a c f) (R : OrderedPolygon a c g)
    {i j u w : Fin n} (meet : f i=g j) (rank : j < i)
    (hu : u.val+1=i.val) (hw : w.val=j.val+1) (turn : 0 ≤ area (f u) (f i) (g w)) :
    GainOn (vertices a c f ∪ vertices a c g) a c (n+3) := by
  have bridge : Bridge f g i j := by
    intro v hv t ht
    have vu : v=u := Fin.ext (by omega)
    have tw : t=w := Fin.ext (by omega)
    simpa only [vu,tw] using turn
  have len : n+1 ≤ i.val+(n-(j.val+1))+1 := by
    have ji : j.val < i.val := rank
    have := j.isLt
    omega
  obtain ⟨H,sub,ha,hc,size,poly⟩ :=
    before_card (splice_of_bridge L R i j meet bridge) (distinct_base L i) len
  exact ⟨H,sub.trans (splice_subset a c f g i j),ha,hc,by omega,poly⟩

/-- Hence, in a family of maximum polygons, every entry at a later position
makes a strictly negative cross turn with every exit at an earlier position. -/
theorem rank_guard {n : ℕ} {a c : Point} {f g : Fin n→Point}
    (L : OrderedPolygon a c f) (R : OrderedPolygon a c g)
    {i j u w : Fin n} (meet : f i=g j) (rank : j < i)
    (hu : u.val+1=i.val) (hw : w.val=j.val+1)
    (avoid : ¬GainOn (vertices a c f ∪ vertices a c g) a c (n+3)) :
    area (f u) (f i) (g w) < 0 :=
  lt_of_not_ge fun turn => avoid (rank_splice_gain L R meet rank hu hw turn)

private theorem vertices_subseq {m n : ℕ} (a c : Point) (p : Fin n→Point) (index : Fin m→Fin n) :
    vertices a c (p ∘ index) ⊆ vertices a c p := by
  apply insert_subset_insert a
  apply insert_subset_insert c
  intro x hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem p (mem_univ _)

/-- Retain j and all indices from l to the end. -/
private noncomputable def from_pair {n : ℕ} (j l : Fin n) : Fin (n-l.val+1)→Fin n := fun k =>
  if k.val=0 then j else ⟨l.val+(k.val-1),by have := k.isLt; have := l.isLt; omega⟩

private theorem from_pair_mono {n : ℕ} {j l : Fin n} (jl : j < l) : StrictMono (from_pair j l) := by
  intro v w lt
  have vw : v.val < w.val := lt
  have nz : w.val≠0 := by omega
  have bound : j.val < l.val := jl
  by_cases zero : v.val=0
  · simp only [from_pair,if_pos zero,if_neg nz]
    change j.val < l.val+(w.val-1)
    omega
  · simp only [from_pair,if_neg zero,if_neg nz]
    change l.val+(v.val-1) < l.val+(w.val-1)
    omega

/-- If two polygons contain the same ordered pair, the rank intervals from
first to second must overlap unless their union contains a larger polygon.
The pair need not be consecutive in either polygon. -/
theorem separated_pair_forces_gain {n : ℕ} {a c : Point} {f g : Fin n→Point}
    (L : OrderedPolygon a c f) (R : OrderedPolygon a c g) {i k j l : Fin n}
    (ik : i < k) (jl : j < l) (first : f i=g j) (last : f k=g l) (ranks : l.val ≤ i.val) :
    GainOn (vertices a c f ∪ vertices a c g) a c (n+3) := by
  let index := from_pair j l
  let start : Fin (n-l.val+1) := 0
  have right := R.subseq index (from_pair_mono jl)
  have atStart : index start=j := by simp [index,start,from_pair]
  have meet : f i=(g ∘ index) start := by simpa only [Function.comp_apply,atStart] using first
  have bridge : Bridge f (g ∘ index) i start := by
    intro u hu w hw
    have w1 : w.val=1 := hw
    have atSecond : index w=l := by simp [index,from_pair,w1]
    simp only [Function.comp_apply,atSecond,←last]
    exact own_turns L u i k (show u.val < i.val by omega) ik
  have len : n+1 ≤ i.val+((n-l.val+1)-(start.val+1))+1 := by
    change n+1 ≤ i.val+((n-l.val+1)-(0+1))+1
    have := l.isLt
    omega
  obtain ⟨H,sub,ha,hc,size,poly⟩ :=
    before_card (splice_of_bridge L right i start meet bridge) (distinct_base L i) len
  have unionSub := union_subset_union (Subset.rfl : vertices a c f ⊆ vertices a c f)
    (vertices_subseq a c g index)
  refine ⟨H,(sub.trans (splice_subset a c f (g ∘ index) i start)).trans unionSub,ha,hc,by omega,poly⟩

private theorem fill_left {a u v w t : Point}
    (uv : 0 < area a u v) (vw : 0 < area a v w) (vt : 0 < area a v t)
    (uvw : 0 ≤ area u v w) (vwt : 0 ≤ area v w t) : 0 ≤ area u v t := by
  have row : area a v w*area u v t=area a v t*area u v w+area a u v*area v w t := by unfold area; ring
  apply (mul_nonneg_iff_of_pos_left vw).mp
  rw [row]
  exact add_nonneg (mul_nonneg vt.le uvw) (mul_nonneg uv.le vwt)

private theorem fill_right {a u v w t : Point}
    (uw : 0 < area a u w) (vw : 0 < area a v w) (wt : 0 < area a w t)
    (uvw : 0 ≤ area u v w) (vwt : 0 ≤ area v w t) : 0 ≤ area u w t := by
  have row : area a v w*area u w t=area a w t*area u v w+area a u w*area v w t := by unfold area; ring
  apply (mul_nonneg_iff_of_pos_left vw).mp
  rw [row]
  exact add_nonneg (mul_nonneg wt.le uvw) (mul_nonneg uw.le vwt)

/-- For the angular word LBLRBR the first inner chain is u,x,p,y and the
second is x,q,y,v. At least one of the two possible splice turns is good.
Only the angular comparison of the two replacement points is additional. -/
theorem interlaced_turns {a c u x p q y v : Point}
    (L : OrderedPolygon a c ![u,x,p,y]) (R : OrderedPolygon a c ![x,q,y,v])
    (pq : 0 < area a p q) : 0 ≤ area u x q ∨ 0 ≤ area p y v := by
  have uxp : 0 ≤ area u x p := own_turns L 0 1 2 (by decide) (by decide)
  have xpy : 0 ≤ area x p y := own_turns L 1 2 3 (by decide) (by decide)
  have qyv : 0 ≤ area q y v := own_turns R 1 2 3 (by decide) (by decide)
  have ux : 0 < area a u x := L.atA 0 1 (by decide)
  have xp : 0 < area a x p := L.atA 1 2 (by decide)
  have py : 0 < area a p y := L.atA 2 3 (by decide)
  have xq : 0 < area a x q := R.atA 0 1 (by decide)
  have qy : 0 < area a q y := R.atA 1 2 (by decide)
  have yv : 0 < area a y v := R.atA 2 3 (by decide)
  by_contra! bad
  have xpq : area x p q < 0 := lt_of_not_ge fun pos =>
    bad.1.not_ge (fill_left ux xp xq uxp pos)
  have pqy : area p q y < 0 := lt_of_not_ge fun pos =>
    bad.2.not_ge (fill_right py qy yv pos qyv)
  have row : area a p q*area x p y=area a p y*area x p q+area a x p*area p q y := by unfold area; ring
  have neg := add_neg (mul_neg_of_pos_of_neg py xpq) (mul_neg_of_pos_of_neg xp pqy)
  exact (mul_nonneg pq.le xpy).not_gt (row ▸ neg)

/-- The two interlaced hexagons force a heptagon in their union containing
both ends of the original supporting edge. -/
theorem interlaced_hexagons_force_seven {a c u x p q y v : Point}
    (L : OrderedPolygon a c ![u,x,p,y]) (R : OrderedPolygon a c ![x,q,y,v])
    (pq : 0 < area a p q) :
    GainOn (vertices a c ![u,x,p,y] ∪ vertices a c ![x,q,y,v]) a c 7 := by
  rcases interlaced_turns L R pq with turn|turn
  · exact rank_splice_gain L R (i:=1) (j:=0) (u:=0) (w:=1) rfl (by decide) rfl rfl turn
  · exact rank_splice_gain L R (i:=3) (j:=2) (u:=2) (w:=3) rfl (by decide) rfl rfl turn

#print axioms of_polygon
#print axioms splice_iff_bridge
#print axioms rank_splice_gain
#print axioms rank_guard
#print axioms separated_pair_forces_gain
#print axioms interlaced_turns
#print axioms interlaced_hexagons_force_seven

end E107EdgeChainSplice
