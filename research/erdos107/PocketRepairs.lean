import ReplacementEdge
import NestedLines

/-! # Endpoint replacements and the intersection of triangles on an edge

For a new point inside a convex polygon, both endpoint replacements along a
prescribed supporting edge work exactly when the point lies strictly inside
every triangle on that edge with an old vertex as its apex.
-/

namespace E107PocketRepairs

open Finset E107AdjacentHull E107RepairClique E107ReplacementEdge E107NestedLines
open scoped Classical

private theorem cycle (p q r : Point) : area p q r=area q r p := by unfold area; ring
private theorem reverse (p q r : Point) : area q p r= -area p q r := by unfold area; ring

private theorem closed_halfplane {S : Finset Point} {p q x : Point}
    (inside : x∈convexHull ℚ (S : Set Point)) (side : ∀z∈S, 0≤area p q z) : 0≤area p q x := by
  let half : Set Point := {z | 0≤area p q z}
  have convex : Convex ℚ half := by
    intro u hu v hv s t hs ht total
    change 0≤area p q (s • u+t • v)
    have affine : area p q (s • u+t • v)=s*area p q u+t*area p q v := by
      change (q.1-p.1)*(s*u.2+t*v.2-p.2)-(q.2-p.2)*(s*u.1+t*v.1-p.1)=_
      unfold area
      rw [show t=1-s by linarith]
      ring
    rw [affine]
    exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)
  exact convexHull_min (t:=half) side convex inside

private theorem edge_nonneg {R : Finset Point} {a c : Point} (edge : Edge R a c)
    (w : Point) (hw : w∈R) : 0≤area a c w := by
  by_cases wa : w=a
  · simp [wa,area]
  by_cases wc : w=c
  · simp [wc,area,mul_comm]
  exact (edge.2.2.2 w hw wa wc).le

private theorem triple_blocks {R : Finset Point} {x i j k : Point}
    (gp : GP (insert x R)) (fresh : x∉R) (hi : i∈R) (hj : j∈R) (hk : k∈R)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (pos : 0<area i j k)
    (inside : x∈convexHull ℚ (↑({i,j,k} : Finset Point) : Set Point)) :
    ¬E107AdjacentHull.Poly (insert x R) := by
  let T : Finset Point := {i,j,k}
  have line {u v w : Point} (hu : u∈R) (hv : v∈R) (uv : u≠v) (up : 0<area u v w)
      (cover : ∀z∈T, z=u ∨ z=v ∨ z=w) : 0<area u v x := by
    have nonneg : 0≤area u v x := by
      apply closed_halfplane inside
      intro z hz
      rcases cover z hz with rfl|rfl|rfl <;> first | exact up.le | simp [area,mul_comm]
    have separate {z} (hz : z∈R) : z≠x := fun eq => fresh (eq ▸ hz)
    exact lt_of_le_of_ne nonneg (gp _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv)
      _ (mem_insert_self ..) uv (separate hu) (separate hv)).symm
  have p := line hi hj ij pos (by intro z hz; simpa [T] using hz)
  have q := line hj hk jk (show 0<area j k i by rwa [←cycle i j k]) (by simp [T])
  have r := line hk hi ik.symm (show 0<area k i j by rwa [cycle k i j]) (by simp [T])
  intro poly
  have test := poly i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    x (mem_insert_self ..)
  have neg : area i k x<0 := by rw [reverse k i x]; exact neg_lt_zero.mpr r
  exact test.not_gt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos pos p) neg) q)

/-- In rational general position, adding a fresh point of the old convex hull
precludes convex position. Three old points suffice. -/
theorem hull_point_blocks_extension {R : Finset Point} {x : Point}
    (gp : GP (insert x R)) (fresh : x∉R) (size : 3≤R.card) (inside : x∈convexHull ℚ (R : Set Point)) :
    ¬E107AdjacentHull.Poly (insert x R) := by
  classical
  rw [convexHull_eq_union] at inside
  simp only [Set.mem_iUnion,exists_prop] at inside
  obtain ⟨t,small,ind,span⟩ := inside
  have st : t⊆R := small
  have bound : t.card≤3 := by
    have dim := ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Module.finrank_prod] using dim
  obtain ⟨T,tT,TR,three⟩ := exists_subsuperset_card_eq st bound size
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp three
  have hi : i∈R := TR (by simp)
  have hj : j∈R := TR (by simp)
  have hk : k∈R := TR (by simp)
  have member := convexHull_mono (Finset.coe_subset.mpr tT) span
  have nz := gp _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk) ij ik jk
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact triple_blocks gp fresh hj hi hk ij.symm jk ik
      (show 0<area j i k by rw [reverse i j k]; exact neg_pos.mpr neg)
      (show x∈convexHull ℚ (↑({j,i,k} : Finset Point) : Set Point) by rwa [insert_comm j i])
  · exact triple_blocks gp fresh hi hj hk ij ik jk pos member

private theorem share_reference {r s t : ℚ} (rs : 0<r*s) (rt : 0<r*t) : 0<s*t := by
  have scaled : 0<r^2*(s*t) := by nlinarith only [mul_pos rs rt]
  exact ((mul_pos_iff.mp scaled).resolve_right (fun n => (sq_nonneg _).not_gt n.1)).2

/-- The pocket inequalities alone imply the two successful endpoint replacements. -/
theorem repairs_of_pocket {R : Finset Point} {a c x : Point} (gp : GP (insert x R))
    (old : E107AdjacentHull.Poly R) (edge : Edge R a c) (fresh : x∉R)
    (inside : ∀y∈(R.erase a).erase c, Inside a c y x) :
    E107AdjacentHull.Poly (insert x (R.erase a)) ∧ E107AdjacentHull.Poly (insert x (R.erase c)) := by
  classical
  let Y := (R.erase a).erase c
  have data {i} (hi : i∈Y) : i≠c ∧ i≠a ∧ i∈R := by simpa only [Y,mem_erase] using hi
  have oldM {i} (hi : i∈R) : i∈insert x R := mem_insert_of_mem hi
  have sub : Y⊆R := fun i hi => (data hi).2.2
  have pos {i} (hi : i∈Y) := edge.2.2.2 i (sub hi) (data hi).2.1 (data hi).1
  have pair (i j : Point) (hi : i∈Y) (hj : j∈Y) (ij : i≠j) :
      0≤four a x i j ∧ 0≤four c x i j := by
    have convex := quad_pos_of_gp gp (oldM edge.1) (oldM edge.2.1) (oldM (sub hi)) (oldM (sub hj))
      edge.2.2.1 (data hi).2.1.symm (data hj).2.1.symm (data hi).1.symm (data hj).1.symm ij
      (old _ edge.1 _ edge.2.1 _ (sub hi) _ (sub hj))
    have same := interior_same_side (inside i hi) (pos hj) convex
    have other := share_reference (base_same_side (pos hi) (pos hj) convex) same
    have fromA {y} (hy : y∈Y) : 0<area a x y := by rw [←cycle y a x]; exact (inside y hy).2.2
    have fromC {y} (hy : y∈Y) : area c x y<0 := by
      rw [show area c x y= -area c y x by unfold area; ring]
      exact neg_lt_zero.mpr (inside y hy).2.1
    constructor
    · simpa only [four,mul_assoc] using (mul_pos (mul_pos (fromA hi) (fromA hj)) same).le
    · simpa only [four,mul_assoc] using (mul_pos (mul_pos_of_neg_of_neg (fromC hi) (fromC hj)) other).le
  have replace (t : Point) (ht : t∈R) (away : t∉Y)
      (two : ∀i∈Y,∀j∈Y,i≠j → 0≤four t x i j) : E107AdjacentHull.Poly (insert x (insert t Y)) := by
    have face : Faces t (insert x Y) := by
      apply (faces_insert t x Y).mpr
      refine ⟨fun i hi j hj k hk => old t ht i (sub hi) j (sub hj) k (sub hk),?_⟩
      intro i hi j hj
      by_cases eq : i=j
      · subst j; simp [four,area,mul_comm]
      exact two i hi j hj eq
    have tx : t≠x := fun eq => fresh (eq ▸ ht)
    have inM : insert x Y⊆insert x R := insert_subset_insert x sub
    rw [insert_comm x t]
    exact (poly_insert t _).mpr ⟨poly_of_root_faces gp (oldM ht) inM (by simp [tx,away]) face,face⟩
  have ca : c∈R.erase a := mem_erase.mpr ⟨edge.2.2.1.symm,edge.2.1⟩
  have ac : a∈R.erase c := mem_erase.mpr ⟨edge.2.2.1,edge.1⟩
  have rc : insert c Y=R.erase a := insert_erase ca
  have ra : insert a Y=R.erase c := by dsimp [Y]; rw [erase_right_comm,insert_erase ac]
  rw [←rc,←ra]
  exact ⟨replace c edge.2.1 (by simp [Y]) (fun i hi j hj ij => (pair i j hi hj ij).2),
    replace a edge.1 (by simp [Y]) (fun i hi j hj ij => (pair i j hi hj ij).1)⟩

/-- With two successful replacements and a nonconvex full extension, one of
the three polygons, obtained by removing one disputed vertex, contains that
vertex in its pocket on the other two. -/
theorem one_of_three_pockets {R : Finset Point} {a c x : Point}
    (gp : GP (insert x R)) (old : E107AdjacentHull.Poly R) (size : 4≤R.card)
    (am : a∈R) (cm : c∈R) (ac : a≠c) (fresh : x∉R)
    (blocked : ¬E107AdjacentHull.Poly (insert x R))
    (ra : E107AdjacentHull.Poly (insert x (R.erase a)))
    (rc : E107AdjacentHull.Poly (insert x (R.erase c))) :
    ∃u v t : Point, ({u,v,t} : Finset Point)={a,c,x} ∧ u≠t ∧ v≠t ∧ Edge (insert x R) u v ∧
      E107AdjacentHull.Poly ((insert x R).erase t) ∧ ∀y∈(R.erase a).erase c, Inside u v y t := by
  obtain ⟨u,v,t,same,_,ut,vt,edge,poly,_,tri⟩ :=
    (two_replacements gp old size am cm ac fresh blocked ra rc).newHull
  refine ⟨u,v,t,same,ut,vt,edge,poly,?_⟩
  intro y hy
  obtain ⟨_,yu,uv,vy⟩ := tri y hy
  exact ⟨uv,vy,yu⟩

/-- For a failed extension on the polygon side of the supporting line,
two successful endpoint replacements characterize the pocket. -/
theorem pocket_iff_repairs_of_blocked {R : Finset Point} {a c x : Point}
    (gp : GP (insert x R)) (old : E107AdjacentHull.Poly R) (size : 4≤R.card)
    (edge : Edge R a c) (fresh : x∉R) (blocked : ¬E107AdjacentHull.Poly (insert x R))
    (above : 0≤area a c x) :
    (∀y∈(R.erase a).erase c, Inside a c y x) ↔
      E107AdjacentHull.Poly (insert x (R.erase a)) ∧ E107AdjacentHull.Poly (insert x (R.erase c)) := by
  classical
  refine ⟨repairs_of_pocket gp old edge fresh,?_⟩
  rintro ⟨ra,rc⟩
  obtain ⟨u,v,t,same,ut,vt,uv,_,tri⟩ :=
    one_of_three_pockets gp old size edge.1 edge.2.1 edge.2.2.1 fresh blocked ra rc
  have nonneg (w : Point) (hw : w∈insert x R) : 0≤area w a c := by
    rw [cycle w a c]
    rcases mem_insert.mp hw with rfl|wr
    · exact above
    · exact edge_nonneg edge w wr
  have ca : c∈R.erase a := mem_erase.mpr ⟨edge.2.2.1.symm,edge.2.1⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<((R.erase a).erase c).card by
    rw [card_erase_of_mem ca,card_erase_of_mem edge.1]
    omega)
  obtain ⟨yc,ya,yr⟩ : y≠c ∧ y≠a ∧ y∈R := by simpa only [mem_erase] using hy
  have yp : 0<area y a c := by rw [cycle y a c]; exact edge.2.2.2 y yr ya yc
  have inTri := tri y hy
  have positive : 0<area a c t := by
    have sum := line_barycentric u v y t a c
    have scaled := add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg inTri.2.1.le (nonneg u uv.1))
        (mul_nonneg inTri.2.2.le (nonneg v uv.2.1))) (mul_pos inTri.1 yp)
    rw [←sum,cycle t a c] at scaled
    exact (mul_pos_iff_of_pos_left inTri.apex_pos).mp scaled
  have member {z : Point} (hz : z∈({u,v,t} : Finset Point)) : z=a ∨ z=c ∨ z=x := by
    rw [same] at hz
    simpa using hz
  have tm := member (z:=t) (by simp)
  have um := member (z:=u) (by simp)
  have vm := member (z:=v) (by simp)
  rcases tm with ta|tc|tx
  · simp [ta,area] at positive
  · simp [tc,area,mul_comm] at positive
  · subst t
    rcases um with ua|uc|ux
    · rcases vm with va|vc|vx
      · exact (uv.2.2.1 (ua.trans va.symm)).elim
      · intro k hk
        simpa only [ua,vc] using tri k hk
      · exact (vt vx).elim
    · rcases vm with va|vc|vx
      · have opp := inTri.1
        rw [uc,va,reverse a c x] at opp
        linarith
      · exact (uv.2.2.1 (uc.trans vc.symm)).elim
      · exact (vt vx).elim
    · exact (ut ux).elim

/-- For a fresh point of the old hull, the two endpoint replacements are
possible exactly in the intersection of the strict triangles on that edge. -/
theorem pocket_iff_repairs {R : Finset Point} {a c x : Point}
    (gp : GP (insert x R)) (old : E107AdjacentHull.Poly R) (size : 4≤R.card)
    (edge : Edge R a c) (fresh : x∉R) (inside : x∈convexHull ℚ (R : Set Point)) :
    (∀y∈(R.erase a).erase c, Inside a c y x) ↔
      E107AdjacentHull.Poly (insert x (R.erase a)) ∧ E107AdjacentHull.Poly (insert x (R.erase c)) :=
  pocket_iff_repairs_of_blocked gp old size edge fresh (hull_point_blocks_extension gp fresh (by omega) inside)
    (closed_halfplane inside (edge_nonneg edge))

/-- The same criterion for an explicitly given base and its remaining vertices. -/
theorem pocket_on_given_base_iff {Y : Finset Point} {a c x : Point}
    (gp : GP (insert x (insert a (insert c Y)))) (old : E107AdjacentHull.Poly (insert a (insert c Y)))
    (size : 2≤Y.card) (above : ∀y∈Y, 0<area a c y)
    (fresh : x∉insert a (insert c Y)) (inside : x∈convexHull ℚ (↑(insert a (insert c Y)) : Set Point)) :
    (∀y∈Y, Inside a c y x) ↔ E107AdjacentHull.Poly (insert x (insert c Y)) ∧
      E107AdjacentHull.Poly (insert x (insert a Y)) := by
  classical
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<Y.card by omega)
  have ac : a≠c := by rintro rfl; have h := above y hy; simp [area] at h
  have ay : a∉Y := by intro h; have bad := above a h; simp [area] at bad
  have cy : c∉Y := by intro h; have bad := above c h; simp [area,mul_comm] at bad
  have edge : Edge (insert a (insert c Y)) a c := by
    refine ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),ac,?_⟩
    intro z hz za zc
    exact above z ((mem_insert.mp ((mem_insert.mp hz).resolve_left za)).resolve_left zc)
  have count : 4≤(insert a (insert c Y)).card := by
    rw [card_insert_of_notMem (by simp [ac,ay]),card_insert_of_notMem cy]
    omega
  have remA : (insert a (insert c Y)).erase a=insert c Y := erase_insert (by simp [ac,ay])
  have remC : (insert a (insert c Y)).erase c=insert a Y := by
    rw [insert_comm a c,erase_insert (by simp [ac.symm,cy])]
  simpa only [remA,remC,erase_insert cy] using pocket_iff_repairs gp old count edge fresh inside

#print axioms pocket_on_given_base_iff

#print axioms one_of_three_pockets
#print axioms pocket_iff_repairs_of_blocked
#print axioms pocket_iff_repairs

#print axioms hull_point_blocks_extension
#print axioms repairs_of_pocket
end E107PocketRepairs
