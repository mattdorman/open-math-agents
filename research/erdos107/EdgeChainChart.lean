import NestedLines

/-! # The two endpoint orders of a fixed supporting edge

A point above an oriented base has a ray at each endpoint. In a projective
chart these rays are two ordinary coordinates, and the interior of a triangle
on the base is described by two strict coordinate comparisons. Along a sequence
increasing in both endpoint orders, convexity of the two endpoints and the
sequence is equivalent to nonnegative consecutive turns.
-/

namespace E107EdgeChainChart

open Finset E107AdjacentHull
open scoped Classical

/-- Projective coordinates on the positive side of the line ac, with o a
reference point on that side. The coordinates order the rays at a and c. -/
def chart (a c o p : Point) : Point :=
  (area a o p / area a c p, area c o p / area a c p)

theorem chart_gaps {a c o x y : Point} (hx : 0<area a c x) (hy : 0<area a c y) :
    (area a c x*area a c y)*((chart a c o y).1-(chart a c o x).1)=area a c o*area a x y ∧
    (area a c x*area a c y)*((chart a c o y).2-(chart a c o x).2)=area a c o*area c x y := by
  constructor <;> dsimp only [chart] <;> field_simp [hx.ne',hy.ne'] <;> unfold area <;> ring

/-- Strict increase of either coordinate is precisely a positive turn at
the corresponding endpoint of the base. -/
theorem ray_orders {a c o x y : Point} (ho : 0<area a c o) (hx : 0<area a c x)
    (hy : 0<area a c y) :
    ((chart a c o x).1<(chart a c o y).1 ↔ 0<area a x y) ∧
    ((chart a c o x).2<(chart a c o y).2 ↔ 0<area c x y) := by
  obtain ⟨one,two⟩ := chart_gaps (o:=o) hx hy
  have compare {s t r : ℚ} (eq : (area a c x*area a c y)*(t-s)=area a c o*r) :
      s<t ↔ 0<r := by
    rw [←sub_pos,←mul_pos_iff_of_pos_left (mul_pos hx hy),eq,mul_pos_iff_of_pos_left ho]
  exact ⟨compare one,compare two⟩

/-- Strict containment of x in the triangle a,c,y, by its three open half-planes. -/
abbrev InsideTriangle (a c x y : Point) := E107NestedLines.Inside a c y x

theorem triangle_coordinates {a c o x y : Point} (ho : 0<area a c o)
    (hx : 0<area a c x) (hy : 0<area a c y) :
    InsideTriangle a c x y ↔
      (chart a c o x).1<(chart a c o y).1 ∧ (chart a c o y).2<(chart a c o x).2 := by
  rw [(ray_orders ho hx hy).1,(ray_orders ho hy hx).2]
  have cyclic : area y a x=area a x y := by unfold area; ring
  simp [InsideTriangle,E107NestedLines.Inside,hx,cyclic,and_comm]

/-- Compatibility of two vertices over the fixed base means that neither lies
strictly inside the other's triangle. The weak inequality also covers collinearity. -/
theorem compatible_iff_incomparable {a c x y : Point} (hx : 0<area a c x) (hy : 0<area a c y) :
    0≤four a c x y ↔ ¬InsideTriangle a c x y ∧ ¬InsideTriangle a c y x := by
  have ca : area c y x = -area c x y := by unfold area; ring
  have aa : area x a y = -area a x y := by unfold area; ring
  have cycA : area y a x=area a x y := by unfold area; ring
  have cycC : area a c x * area a c y * area a x y * area c x y =
      (area a c x*area a c y)*(area a x y*area c x y) := by ring
  rw [four,cycC,mul_nonneg_iff_of_pos_left (mul_pos hx hy)]
  simp only [InsideTriangle,E107NestedLines.Inside,hx,hy,true_and,ca,aa,cycA,neg_pos,not_and]
  rcases lt_trichotomy (area a x y) 0 with neg|eq|pos
  · simp [neg,neg.not_gt,neg.not_ge,neg.le,mul_nonneg_iff]
  · simp [eq]
  · simp [pos,pos.not_gt,mul_nonneg_iff_of_pos_left pos]

private theorem closed_halfplane {a b c x u v : Point}
    (member : x∈convexHull ℚ ({a,b,c} : Set Point))
    (ha : 0≤area u v a) (hb : 0≤area u v b) (hc : 0≤area u v c) : 0≤area u v x := by
  let H : Set Point := {p | 0≤area u v p}
  have convex : Convex ℚ H := by
    intro p hp q hq s t hs ht total
    have affine : area u v (s • p+t • q)=s*area u v p+t*area u v q := by
      change (v.1-u.1)*(s*p.2+t*q.2-u.2)-(v.2-u.2)*(s*p.1+t*q.1-u.1)=_
      unfold area
      rw [show t=1-s by linarith]
      ring
    change 0≤area u v (s • p+t • q)
    rw [affine]
    exact add_nonneg (mul_nonneg hs hp) (mul_nonneg ht hq)
  apply convexHull_min (t:=H) _ convex member
  intro z hz
  rcases (show z=a ∨ z=b ∨ z=c by simpa using hz) with rfl|rfl|rfl
  exacts [ha,hb,hc]

private theorem triangle_hull {a c x y : Point} (hx : 0<area a c x) (hy : 0<area a c y) :
    x∈convexHull ℚ ({a,c,y} : Set Point) ↔ 0≤area a x y ∧ 0≤area c y x := by
  have cyclic : area y a x=area a x y := by unfold area; ring
  have ayc : area y a c=area a c y := by unfold area; ring
  have cya : area c y a=area a c y := by unfold area; ring
  constructor
  · intro member
    rw [←cyclic]
    constructor
    · exact closed_halfplane member (by simp [area,mul_comm]) (ayc.symm ▸ hy.le) (by simp [area])
    · exact closed_halfplane member (cya.symm ▸ hy.le) (by simp [area]) (by simp [area,mul_comm])
  · rintro ⟨ax,cy⟩
    let w : Fin 3→ℚ := ![area c y x / area a c y, area y a x / area a c y, area a c x / area a c y]
    let z : Fin 3→Point := ![a,c,y]
    apply mem_convexHull_of_exists_fintype w z
    · intro i
      fin_cases i
      exacts [div_nonneg cy hy.le,div_nonneg (cyclic.symm ▸ ax) hy.le,div_nonneg hx.le hy.le]
    · rw [Fin.sum_univ_three]
      change area c y x/area a c y+area y a x/area a c y+area a c x/area a c y=1
      field_simp [hy.ne']
      unfold area
      ring
    · intro i
      fin_cases i <;> simp [z]
    · rw [Fin.sum_univ_three]
      apply Prod.ext
      · change (area c y x/area a c y)*a.1+(area y a x/area a c y)*c.1+(area a c x/area a c y)*y.1=x.1
        field_simp [hy.ne']
        unfold area
        ring
      · change (area c y x/area a c y)*a.2+(area y a x/area a c y)*c.2+(area a c x/area a c y)*y.2=x.2
        field_simp [hy.ne']
        unfold area
        ring

/-- Ordinary rational triangle membership is weak nesting of the two ray
coordinates. The strict form excludes points on boundary rays. -/
theorem triangle_hull_coordinates {a c o x y : Point} (ho : 0<area a c o)
    (hx : 0<area a c x) (hy : 0<area a c y) :
    x∈convexHull ℚ ({a,c,y} : Set Point) ↔
      (chart a c o x).1≤(chart a c o y).1 ∧ (chart a c o y).2≤(chart a c o x).2 := by
  have first := ((ray_orders ho hy hx).1).not
  have second := ((ray_orders ho hx hy).2).not
  have ra : area a y x = -area a x y := by unfold area; ring
  have rc : area c x y = -area c y x := by unfold area; ring
  simp only [not_lt,ra,neg_nonpos] at first
  simp only [not_lt,rc,neg_nonpos] at second
  rw [triangle_hull hx hy,first,second]

/-- In the absence of endpoint-ray ties, compatibility means precisely mutual
noncontainment in the ordinary rational triangle hulls. -/
theorem compatible_iff_triangle_hulls {a c x y : Point} (hx : 0<area a c x) (hy : 0<area a c y)
    (ax : area a x y≠0) (cx : area c x y≠0) :
    0≤four a c x y ↔ x∉convexHull ℚ ({a,c,y} : Set Point) ∧ y∉convexHull ℚ ({a,c,x} : Set Point) := by
  have strict {i j : Point} (hi : 0<area a c i) (hj : 0<area a c j)
      (ai : area a i j≠0) (cj : area c j i≠0) :
      InsideTriangle a c i j ↔ i∈convexHull ℚ ({a,c,j} : Set Point) := by
    rw [triangle_hull hi hj]
    have cyclic : area j a i=area a i j := by unfold area; ring
    simp [InsideTriangle,E107NestedLines.Inside,hi,cyclic,le_iff_lt_or_eq,Ne.symm ai,Ne.symm cj,and_comm]
  have ra : area a y x = -area a x y := by unfold area; ring
  have rc : area c y x = -area c x y := by unfold area; ring
  rw [compatible_iff_incomparable hx hy,strict hx hy ax (by rwa [rc,neg_ne_zero]),
    strict hy hx (by rwa [ra,neg_ne_zero]) cx]


/-- The finite set of vertices of an indexed chain. -/
def points {n : ℕ} (p : Fin n→Point) : Finset Point := univ.image p

/-- Nonnegative orientations for triples of indices in increasing order. -/
def Turns {n : ℕ} (p : Fin n→Point) : Prop :=
  ∀i j k : Fin n, i<j → j<k → 0≤area (p i) (p j) (p k)

private theorem sorted_four {ι : Type*} [LinearOrder ι] (p : ι→Point)
    (good : ∀i j k l, i≤j → j≤k → k≤l → 0≤four (p i) (p j) (p k) (p l))
    (i j k l : ι) : 0≤four (p i) (p j) (p k) (p l) := by
  have insert_last (u v w t : ι) (uv : u≤v) (vw : v≤w) :
      0≤four (p u) (p v) (p w) (p t) := by
    rcases le_total w t with wt|tw
    · exact good u v w t uv vw wt
    rcases le_total v t with vt|tv
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using good u v t w uv vt tw
    rcases le_total u t with ut|tu
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using good u t v w ut tv vw
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using good t u v w tu uv vw
  wlog ij : i≤j generalizing i j
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using this j i (le_of_not_ge ij)
  rcases le_total j k with jk|kj
  · exact insert_last i j k l ij jk
  rcases le_total i k with ik|ki
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using insert_last i k j l ik kj
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using insert_last k i j l ki ij

private theorem convex_of_turns {n : ℕ} (p : Fin n→Point) (t : Turns p) :
    E107AdjacentHull.Poly (points p) := by
  have weak (i j k : Fin n) (ij : i≤j) (jk : j≤k) : 0≤area (p i) (p j) (p k) := by
    rcases ij.eq_or_lt with rfl|ij
    · simp [area]
    rcases jk.eq_or_lt with rfl|jk
    · simp [area,mul_comm]
    exact t i j k ij jk
  intro a ha b hb c hc d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hd
  apply sorted_four p _ i j k l
  intro u v w t uv vw wt
  exact mul_nonneg (mul_nonneg (mul_nonneg (weak _ _ _ uv vw) (weak _ _ _ uv (vw.trans wt)))
    (weak _ _ _ (uv.trans vw) wt)) (weak _ _ _ vw wt)

private theorem prepend_turns {n : ℕ} {v : Point} {p : Fin n→Point}
    (pairs : ∀i j : Fin n, i<j → 0≤area v (p i) (p j)) (inner : Turns p) :
    Turns (Fin.cons v p) := by
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
      exact pairs _ _ jk | exact inner _ _ _ ij jk

private theorem points_cons {n : ℕ} (v : Point) (p : Fin n→Point) :
    points (Fin.cons v p)=insert v (points p) := by
  ext x
  simp only [points,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

/-- Along the common increasing order at both endpoints, the chain and the
base form a convex polygon precisely when every increasing inner triple has
nonnegative orientation. -/
theorem polygon_iff_turns {n : ℕ} {p : Fin n→Point} {a c : Point}
    (height : ∀i, 0<area a c (p i))
    (atA : ∀i j, i<j → 0<area a (p i) (p j))
    (atC : ∀i j, i<j → 0<area c (p i) (p j)) :
    E107AdjacentHull.Poly (insert a (insert c (points p))) ↔ Turns p := by
  constructor
  · intro poly i j k ij jk
    have member (v : Fin n) : p v∈insert a (insert c (points p)) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem p (mem_univ v)))
    have f := poly a (mem_insert_self ..) (p i) (member i) (p j) (member j) (p k) (member k)
    exact (mul_nonneg_iff_of_pos_left (mul_pos (mul_pos (atA _ _ ij) (atA _ _ (ij.trans jk)))
      (atA _ _ jk))).mp f
  · intro inner
    have rest := prepend_turns (fun i j ij => (atC i j ij).le) inner
    have one : ∀i j : Fin (n+1), i<j →
        0≤area a ((Fin.cons c p : Fin (n+1)→Point) i) ((Fin.cons c p : Fin (n+1)→Point) j) := by
      intro i j ij
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
        first | exact (Fin.not_lt_zero _ ij).elim | exact (height _).le | exact (atA _ _ ij).le
    have complete := convex_of_turns _ (prepend_turns one rest)
    simpa only [points_cons] using complete

/-- The two shorter orientations follow from the neighboring triples by
the determinant identities centered at a. -/
private theorem fill_four {a u v w t : Point}
    (uv : 0<area a u v) (uw : 0<area a u w) (vw : 0<area a v w)
    (vt : 0<area a v t) (wt : 0<area a w t)
    (uvw : 0≤area u v w) (vwt : 0≤area v w t) : 0≤area u v t ∧ 0≤area u w t := by
  have left : area a v w*area u v t = area a v t*area u v w + area a u v*area v w t := by
    unfold area
    ring
  have right : area a v w*area u w t = area a w t*area u v w + area a u w*area v w t := by
    unfold area
    ring
  constructor
  · apply (mul_nonneg_iff_of_pos_left vw).mp
    rw [left]
    exact add_nonneg (mul_nonneg vt.le uvw) (mul_nonneg uv.le vwt)
  · apply (mul_nonneg_iff_of_pos_left vw).mp
    rw [right]
    exact add_nonneg (mul_nonneg wt.le uvw) (mul_nonneg uw.le vwt)

/-- Only triples with consecutive indices are tested. -/
def ConsecutiveTurns {n : ℕ} (p : Fin n→Point) : Prop :=
  ∀i j k : Fin n, j.val=i.val+1 → k.val=j.val+1 → 0≤area (p i) (p j) (p k)

/-- Strict pairwise angular order at one vertex suffices to propagate the turns. -/
theorem turns_iff_consecutive {n : ℕ} {p : Fin n→Point} {a : Point}
    (atA : ∀i j, i<j → 0<area a (p i) (p j)) : Turns p ↔ ConsecutiveTurns p := by
  constructor
  · intro h i j k ij jk
    exact h i j k (show i.val<j.val by omega) (show j.val<k.val by omega)
  intro localTurns i j k ij jk
  suffices ∀m : ℕ, ∀i j k : Fin n, k.val-i.val=m → i<j → j<k → 0≤area (p i) (p j) (p k) by
    exact this _ i j k rfl ij jk
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j k span ij jk
    have ijv : i.val<j.val := ij
    have jkv : j.val<k.val := jk
    by_cases next : j.val=i.val+1
    · by_cases last : k.val=j.val+1
      · exact localTurns i j k next last
      let u : Fin n := ⟨j.val+1,by omega⟩
      have ju : j<u := show j.val<j.val+1 by omega
      have uk : u<k := show j.val+1<k.val by omega
      have iju := ih (u.val-i.val) (by dsimp [u]; omega) i j u rfl ij ju
      have juk := ih (k.val-j.val) (by omega) j u k rfl ju uk
      exact (fill_four (atA _ _ ij) (atA _ _ (ij.trans ju)) (atA _ _ ju)
        (atA _ _ jk) (atA _ _ uk) iju juk).1
    · let u : Fin n := ⟨i.val+1,by omega⟩
      have iu : i<u := show i.val < i.val+1 by omega
      have uj : u<j := show i.val+1<j.val by omega
      have iuj := ih (j.val-i.val) (by omega) i u j rfl iu uj
      have ujk := ih (k.val-u.val) (by dsimp [u]; omega) u j k rfl uj jk
      exact (fill_four (atA _ _ iu) (atA _ _ ij) (atA _ _ uj)
        (atA _ _ (uj.trans jk)) (atA _ _ jk) iuj ujk).2

/-- A fixed-edge polygon test using only consecutive inner triples. -/
theorem polygon_iff_consecutive {n : ℕ} {p : Fin n→Point} {a c : Point}
    (height : ∀i, 0<area a c (p i))
    (atA : ∀i j, i<j → 0<area a (p i) (p j))
    (atC : ∀i j, i<j → 0<area c (p i) (p j)) :
    E107AdjacentHull.Poly (insert a (insert c (points p))) ↔ ConsecutiveTurns p :=
  (polygon_iff_turns height atA atC).trans (turns_iff_consecutive atA)

/-- A strict angular order gives one distinct vertex per index, in addition
to the two base endpoints. -/
theorem card_with_edge {n : ℕ} {p : Fin n→Point} {a c : Point} (ac : a≠c)
    (height : ∀i, 0<area a c (p i)) (atA : ∀i j, i<j → 0<area a (p i) (p j)) :
    (insert a (insert c (points p))).card=n+2 := by
  have diff {i j : Fin n} (ij : i<j) : p i≠p j := by
    rintro eq
    have pos := atA _ _ ij
    simp [eq,area,mul_comm] at pos
  have inj : Function.Injective p := by
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (diff lt eq).elim
    · exact same
    · exact (diff gt eq.symm).elim
  have freshA : a∉points p := by
    intro ha
    obtain ⟨i,_,eq⟩ := mem_image.mp ha
    have pos := height i
    simp [eq,area] at pos
  have freshC : c∉points p := by
    intro hc
    obtain ⟨i,_,eq⟩ := mem_image.mp hc
    have pos := height i
    simp [eq,area,mul_comm] at pos
  rw [card_insert_of_notMem (by simp [ac,freshA]),card_insert_of_notMem freshC]
  simp [points,card_image_of_injective _ inj]

/-- Consecutive comparisons determine the full order of both ray coordinates. -/
theorem ray_orders_of_steps {n : ℕ} {p : Fin (n+1)→Point} {a c : Point}
    (height : ∀i, 0<area a c (p i))
    (stepsA : ∀i : Fin n, 0<area a (p i.castSucc) (p i.succ))
    (stepsC : ∀i : Fin n, 0<area c (p i.castSucc) (p i.succ)) :
    (∀i j, i<j → 0<area a (p i) (p j)) ∧ (∀i j, i<j → 0<area c (p i) (p j)) := by
  let q := chart a c (p 0) ∘ p
  have orders (i j) := ray_orders (height 0) (height i) (height j)
  have first : StrictMono (fun i => (q i).1) :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => (orders _ _).1.mpr (stepsA i))
  have second : StrictMono (fun i => (q i).2) :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => (orders _ _).2.mpr (stepsC i))
  exact ⟨fun i j ij => (orders i j).1.mp (first ij),fun i j ij => (orders i j).2.mp (second ij)⟩


/-- Five inner vertices with both endpoint orders fixed form a heptagon
with the base exactly when their three successive turns are nonnegative. -/
theorem five_point_test {p : Fin 5→Point} {a c : Point}
    (height : ∀i, 0<area a c (p i))
    (stepsA : ∀i : Fin 4, 0<area a (p i.castSucc) (p i.succ))
    (stepsC : ∀i : Fin 4, 0<area c (p i.castSucc) (p i.succ)) :
    (insert a (insert c (points p))).card=7 ∧
      (E107AdjacentHull.Poly (insert a (insert c (points p))) ↔
        0≤area (p 0) (p 1) (p 2) ∧ 0≤area (p 1) (p 2) (p 3) ∧ 0≤area (p 2) (p 3) (p 4)) := by
  have ac : a≠c := by rintro rfl; have pos := height 0; simp [area] at pos
  obtain ⟨atA,atC⟩ := ray_orders_of_steps height stepsA stepsC
  refine ⟨card_with_edge ac height atA,(polygon_iff_consecutive height atA atC).trans ?_⟩
  constructor
  · exact fun h => ⟨h 0 1 2 rfl rfl,h 1 2 3 rfl rfl,h 2 3 4 rfl rfl⟩
  · rintro ⟨first,second,third⟩ i j k ij jk
    have pos : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) ∨ (i=2 ∧ j=3 ∧ k=4) := by omega
    rcases pos with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption

#print axioms turns_iff_consecutive
#print axioms ray_orders_of_steps
#print axioms polygon_iff_consecutive
#print axioms card_with_edge
#print axioms five_point_test

#print axioms chart_gaps
#print axioms ray_orders
#print axioms triangle_coordinates
#print axioms triangle_hull_coordinates
#print axioms compatible_iff_triangle_hulls
#print axioms compatible_iff_incomparable
#print axioms polygon_iff_turns

end E107EdgeChainChart
