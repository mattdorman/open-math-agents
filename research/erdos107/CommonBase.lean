import PairExtensions

/-! # A common triangle base for pairwise extensions

A set of exterior points that makes a nonconvex quadruple with each core vertex
and every exterior triple is contained in triangles sharing the same base.
The mixed hypothesis tests only two core and two exterior vertices at a time.
-/

namespace E107CommonBase
open Finset E107AdjacentHull
open scoped Classical

private theorem swap (p q r : Point) : area q p r = -area p q r := by unfold area; ring

private theorem cycle (p q r : Point) : area p q r = area q r p := by unfold area; ring

private theorem switch (p q r : Point) : area p r q = -area p q r := by unfold area; ring

private theorem positive_product {k l x y : Point} (mixed : 0<four k l x y)
    (side : 0<area k l x * area k l y) : 0<area k x y * area l x y := by
  apply (mul_pos_iff_of_pos_left side).mp
  simpa only [four,mul_assoc] using mixed

private theorem crossed {k l x z : Point} (hx : 0<area k l x) (hz : area k l z<0)
    (mixed : 0<four k l x z) : area k x z<0 ∧ 0<area l x z := by
  have bad := mul_neg_of_pos_of_neg hx hz
  have product : 0<(area k l x * area k l z) * (area k x z * area l x z) := by
    simpa only [four,mul_assoc] using mixed
  have opp := (mul_pos_iff.mp product).resolve_left (fun t=>bad.not_gt t.1)
  have dist : area l x z = area k x z + area k l x - area k l z := by unfold area; ring
  rcases mul_neg_iff.mp opp.2 with ⟨p,n⟩|⟨n,p⟩
  · linarith
  · exact ⟨n,p⟩

/-- If x,y are on one side of kl and z is on the other, the three convex
mixed quadruples force k,x,y,z to be convex as well. -/
theorem split_triple {k l x y z : Point}
    (hx : 0<area k l x) (hy : 0<area k l y) (hz : area k l z<0)
    (xy : 0<four k l x y) (xz : 0<four k l x z) (yz : 0<four k l y z) :
    0<four k x y z := by
  have xs := crossed hx hz xz
  have ys := crossed hy hz yz
  have pos := positive_product xy (mul_pos hx hy)
  have bracket : area k l x * area x y z =
      area l x z * area k x y - area k x z * area l x y := by unfold area; ring
  have weighted : area k l x * (area k x y * area x y z) =
      area l x z*(area k x y)^2 + (-area k x z)*(area k x y * area l x y) := by
    linear_combination (area k x y)*bracket
  have own : 0<area k x y * area x y z := by
    apply (mul_pos_iff_of_pos_left hx).mp
    rw [weighted]
    exact add_pos_of_nonneg_of_pos (mul_nonneg xs.2.le (sq_nonneg _)) (mul_pos (neg_pos.mpr xs.1) pos)
  have all := mul_pos own (mul_pos_of_neg_of_neg xs.1 ys.1)
  simpa only [four,mul_assoc,mul_left_comm,mul_comm] using all

structure Frame (K X : Finset Point) : Prop where
  general : GP (K∪X)
  disjoint : Disjoint K X
  mixed : ∀ k∈K, ∀ l∈K, k≠l → ∀ x∈X, ∀ y∈X, x≠y → 0<four k l x y
  rooted : ∀ k∈K, ∀ x∈X, ∀ y∈X, ∀ z∈X, x≠y → x≠z → y≠z → four k x y z<0

variable {K X : Finset Point}

private theorem outside (F : Frame K X) {k x : Point} (hk : k∈K) (hx : x∈X) : k≠x :=
  fun eq=>disjoint_left.mp F.disjoint hk (eq ▸ hx)

private theorem nonzero_side (F : Frame K X) {k l x : Point} (hk : k∈K) (hl : l∈K)
    (kl : k≠l) (hx : x∈X) : area k l x≠0 :=
  F.general k (mem_union_left _ hk) l (mem_union_left _ hl) x (mem_union_right _ hx)
    kl (outside F hk hx) (outside F hl hx)

private theorem no_split (F : Frame K X) (large : 3≤X.card) {k l x z : Point}
    (hk : k∈K) (hl : l∈K) (kl : k≠l) (mx : x∈X) (mz : z∈X)
    (xp : 0<area k l x) (zn : area k l z<0) : False := by
  have xz : x≠z := by rintro rfl; exact xp.not_gt zn
  obtain ⟨y,hy,yx,yz⟩ : ∃ y∈X, y≠x ∧ y≠z := by
    by_contra! fail
    have sub : X⊆{x,z} := by
      intro t ht
      by_cases e : t=x
      · simp [e]
      · simp [fail t ht e]
    have n := card_le_card sub
    rw [card_pair xz] at n
    omega
  rcases lt_or_gt_of_ne (nonzero_side F hk hl kl hy) with yn|yp
  · have zp : 0<area l k z := by rw [swap k l]; exact neg_pos.mpr zn
    have yp : 0<area l k y := by rw [swap k l]; exact neg_pos.mpr yn
    have xn : area l k x<0 := by rw [swap k l]; exact neg_lt_zero.mpr xp
    have good := split_triple zp yp xn (F.mixed l hl k hk kl.symm z mz y hy yz.symm)
      (F.mixed l hl k hk kl.symm z mz x mx xz.symm) (F.mixed l hl k hk kl.symm y hy x mx yx)
    exact good.not_gt (F.rooted l hl z mz y hy x mx yz.symm xz.symm yx)
  · have good := split_triple xp yp zn (F.mixed k hk l hl kl x mx y hy yx.symm)
      (F.mixed k hk l hl kl x mx z mz xz) (F.mixed k hk l hl kl y hy z mz yz)
    exact good.not_gt (F.rooted k hk x mx y hy z mz yx.symm xz yz)

/-- Every secant through two core vertices leaves all exterior points on one open side. -/
theorem core_secants (F : Frame K X) (large : 3≤X.card) {k l x y : Point}
    (hk : k∈K) (hl : l∈K) (kl : k≠l) (hx : x∈X) (hy : y∈X) :
    0<area k l x*area k l y := by
  rcases lt_or_gt_of_ne (nonzero_side F hk hl kl hx) with xn|xp <;>
    rcases lt_or_gt_of_ne (nonzero_side F hk hl kl hy) with yn|yp
  · exact mul_pos_of_neg_of_neg xn yn
  · exact (no_split F large hk hl kl hy hx yp xn).elim
  · exact (no_split F large hk hl kl hx hy xp yn).elim
  · exact mul_pos xp yp

/-- Every exterior secant likewise leaves all core vertices on one open side. -/
theorem exterior_secants (F : Frame K X) (large : 3≤X.card) {k l x y : Point}
    (hk : k∈K) (hl : l∈K) (kl : k≠l) (hx : x∈X) (hy : y∈X) (xy : x≠y) :
    0<area x y k*area x y l := by
  rw [←cycle k x y,←cycle l x y]
  exact positive_product (F.mixed k hk l hl kl x hx y hy xy) (core_secants F large hk hl kl hx hy)

private theorem same_view (F : Frame K X) (large : 3≤X.card) {k l x y : Point}
    (hk : k∈K) (hl : l∈K) (hx : x∈X) (hy : y∈X) (xy : x≠y) :
    0<area k x y ↔ 0<area l x y := by
  by_cases kl : k=l
  · subst l; rfl
  have pos := positive_product (F.mixed k hk l hl kl x hx y hy xy) (core_secants F large hk hl kl hx hy)
  rcases mul_pos_iff.mp pos with both|both
  · exact iff_of_true both.1 both.2
  · exact iff_of_false both.1.not_gt both.2.not_gt

/-- One ordered pair of exterior vertices bounds the angular interval viewed from every
core vertex, and every other exterior point is strictly inside each of these triangles. -/
theorem common_strict_base (F : Frame K X) (core : 2≤K.card) (large : 3≤X.card) :
    ∃ u∈X, ∃ v∈X, u≠v ∧
      (∀ k∈K, 0<area k u v) ∧
      ∀ k∈K, ∀ x∈X, x≠u → x≠v → 0<area k u x ∧ 0<area k x v ∧ 0<area u v x := by
  classical
  obtain ⟨k,hk,l,hl,kl⟩ := one_lt_card.mp (show 1<K.card by omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<X.card by omega)
  let h (x : Point) := area k l x
  let t (x : Point) := area k r x
  let key (x : Point) := h r * t x / h x
  have hne {x : Point} (hx : x∈X) : h x≠0 := nonzero_side F hk hl kl hx
  have ordered {x y : Point} (hx : x∈X) (hy : y∈X) : key x<key y ↔ 0<area k x y := by
    have pencil : t y*h x-t x*h y=h r*area k x y := by dsimp [t,h,area]; ring
    have equal : (h x*h y)*(key y-key x)=(h r)^2*area k x y := by
      calc
        (h x*h y)*(key y-key x) = h r*(t y*h x-t x*h y) := by
          dsimp only [key]
          field_simp [hne hx,hne hy]
        _ = _ := by rw [pencil]; ring
    calc
      key x<key y ↔ 0<(h x*h y)*(key y-key x) := by
        rw [mul_pos_iff_of_pos_left (core_secants F large hk hl kl hx hy),sub_pos]
      _ ↔ _ := by rw [equal,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (hne hr))]
  have inj : Set.InjOn key (X : Set Point) := by
    intro x hx y hy eq
    by_contra xy
    have nz := F.general k (mem_union_left _ hk) x (mem_union_right _ hx) y (mem_union_right _ hy)
      (outside F hk hx) (outside F hk hy) xy
    rcases lt_or_gt_of_ne nz with neg|pos
    · have other : 0<area k y x := by rw [switch k x y]; exact neg_pos.mpr neg
      exact ((ordered hy hx).mpr other).ne eq.symm
    · exact ((ordered hx hy).mpr pos).ne eq
  obtain ⟨u,hu,lo⟩ := X.exists_min_image key ⟨r,hr⟩
  obtain ⟨v,hv,hi⟩ := X.exists_max_image key ⟨r,hr⟩
  have uv : u≠v := by
    rintro rfl
    obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp (show 1<X.card by omega)
    exact ij (inj mi mj ((hi i mi).antisymm (lo i mi) |>.trans ((hi j mj).antisymm (lo j mj)).symm))
  have base := (ordered hu hv).mp (lt_of_le_of_ne (lo v hv) (fun eq=>uv (inj hu hv eq)))
  refine ⟨u,hu,v,hv,uv,fun s hs=>(same_view F large hk hs hu hv uv).mp base,?_⟩
  intro s hs x hx xu xv
  have start := (ordered hu hx).mp (lt_of_le_of_ne (lo x hx) (fun eq=>xu.symm (inj hu hx eq)))
  have finish := (ordered hx hv).mp (lt_of_le_of_ne (hi x hx) (fun eq=>xv (inj hx hv eq)))
  have low := F.rooted k hk u hu x hx v hv xu.symm uv xv
  have factor := mul_pos (mul_pos start base) finish
  change (area k u x * area k u v * area k x v)*area u x v<0 at low
  have negative := ((mul_neg_iff.mp low).resolve_right (fun h=>factor.not_gt h.1)).2
  refine ⟨(same_view F large hk hs hu hx xu.symm).mp start,
    (same_view F large hk hs hx hv xv).mp finish,?_⟩
  rw [switch u x v]
  exact neg_pos.mpr negative

#print axioms split_triple
#print axioms core_secants
#print axioms exterior_secants
#print axioms common_strict_base
private theorem triangle {a b c p : Point} (abc : 0<area a b c)
    (abp : 0≤area a b p) (bcp : 0≤area b c p) (cap : 0≤area c a p) :
    p∈convexHull ℚ ({a,b,c} : Set Point) := by
  let D:=area a b c
  let α:=area b c p / D
  let β:=area c a p / D
  let γ:=area a b p / D
  have na : 0≤α := div_nonneg bcp abc.le
  have nb : 0≤β := div_nonneg cap abc.le
  have nc : 0≤γ := div_nonneg abp abc.le
  have sum : α+β+γ=1 := by
    dsimp only [α,β,γ,D]
    field_simp [abc.ne']
    unfold area
    ring
  have equations : α • a+β • b+γ • c=p := by
    apply Prod.ext
    · change α*a.1+β*b.1+γ*c.1=p.1
      dsimp only [α,β,γ,D]
      field_simp [abc.ne']
      unfold area
      ring
    · change α*a.2+β*b.2+γ*c.2=p.2
      dsimp only [α,β,γ,D]
      field_simp [abc.ne']
      unfold area
      ring
  let w : Fin 3→ℚ := ![α,β,γ]
  let pts : Fin 3→Point := ![a,b,c]
  have nonneg : ∀i∈(univ : Finset (Fin 3)),0≤w i := by
    intro i _
    fin_cases i <;> assumption
  have total : ∑ i∈(univ : Finset (Fin 3)),w i=1 := by
    simpa [w,Fin.sum_univ_succ,add_assoc] using sum
  have inside : ∀i∈(univ : Finset (Fin 3)),pts i∈convexHull ℚ ({a,b,c} : Set Point) := by
    intro i _
    apply subset_convexHull
    fin_cases i <;> simp [pts]
  have result := (convex_convexHull ℚ ({a,b,c} : Set Point)).sum_mem nonneg total inside
  simpa [w,pts,Fin.sum_univ_succ,add_assoc,←equations] using result

/-- The pairwise extension premise of the heptagon reduction supplies the mixed
strict signs in general position. -/
theorem frame_of_pair_extensions (gp : GP (K∪X)) (dis : Disjoint K X)
    (pairs : ∀x∈X,∀y∈X,x≠y → E107AdjacentHull.Poly (insert x (insert y K)))
    (bad : ∀ k∈K, ∀x∈X, ∀y∈X, ∀z∈X, x≠y → x≠z → y≠z → four k x y z<0) : Frame K X := by
  refine ⟨gp,dis,?_,bad⟩
  intro k hk l hl kl x hx y hy xy
  have sep {p z} (pK : p∈K) (zX : z∈X) : p≠z := fun eq=>disjoint_left.mp dis pK (eq ▸ zX)
  have kz := mem_union_left X hk
  have lz := mem_union_left X hl
  have xz := mem_union_right K hx
  have yz := mem_union_right K hy
  have nz : four k l x y≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (gp _ kz _ lz _ xz kl (sep hk hx) (sep hl hx))
      (gp _ kz _ lz _ yz kl (sep hk hy) (sep hl hy)))
      (gp _ kz _ xz _ yz (sep hk hx) (sep hk hy) xy))
      (gp _ lz _ xz _ yz (sep hl hx) (sep hl hy) xy)
  have nonneg := pairs x hx y hy xy k (mem_insert_of_mem (mem_insert_of_mem hk))
    l (mem_insert_of_mem (mem_insert_of_mem hl)) x (mem_insert_self ..) y (mem_insert_of_mem (mem_insert_self ..))
  exact lt_of_le_of_ne nonneg nz.symm

/-- Every core vertex sees the same supporting edge of the exterior polygon.
The whole hull is generated by the core and the two endpoints. -/
theorem common_triangle_base (gp : GP (K∪X)) (dis : Disjoint K X)
    (core : 2≤K.card) (large : 3≤X.card)
    (pairs : ∀x∈X,∀y∈X,x≠y → E107AdjacentHull.Poly (insert x (insert y K)))
    (bad : ∀ k∈K, ∀x∈X, ∀y∈X, ∀z∈X, x≠y → x≠z → y≠z → four k x y z<0) :
    ∃ u∈X, ∃ v∈X, u≠v ∧ Edge (K∪X) u v ∧
      (∀ k∈K, (↑X : Set Point)⊆convexHull ℚ ({k,u,v} : Set Point)) ∧
      convexHull ℚ (↑(K∪X) : Set Point)=convexHull ℚ (↑(insert u (insert v K)) : Set Point) := by
  classical
  have F := frame_of_pair_extensions gp dis pairs bad
  obtain ⟨u,hu,v,hv,uv,base,strict⟩ := common_strict_base F core large
  obtain ⟨k0,h0⟩ := card_pos.mp (show 0<K.card by omega)
  have cover (k : Point) (hk : k∈K) : (↑X : Set Point)⊆convexHull ℚ ({k,u,v} : Set Point) := by
    intro x hx
    by_cases xu : x=u
    · subst x; exact subset_convexHull ℚ _ (by simp)
    by_cases xv : x=v
    · subst x; exact subset_convexHull ℚ _ (by simp)
    obtain ⟨ku,kv,b⟩ := strict k hk x hx xu xv
    apply triangle (base k hk) ku.le b.le
    rw [cycle v k x]
    exact kv.le
  have edge : Edge (K∪X) u v := by
    refine ⟨mem_union_right _ hu,mem_union_right _ hv,uv,?_⟩
    intro z hz zu zv
    rcases mem_union.mp hz with zk|zx
    · rw [←cycle z u v]
      exact base z zk
    · exact (strict k0 h0 z zx zu zv).2.2
  refine ⟨u,hu,v,hv,uv,edge,cover,?_⟩
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℚ _)
    intro p hp
    rcases mem_union.mp hp with pk|px
    · exact subset_convexHull ℚ _ (mem_insert_of_mem (mem_insert_of_mem pk))
    · have sub : ({k0,u,v} : Set Point) ⊆ (↑(insert u (insert v K)) : Set Point) := by
        intro z hz
        rcases (show z=k0 ∨ z=u ∨ z=v by simpa using hz) with rfl|rfl|rfl
        · exact mem_insert_of_mem (mem_insert_of_mem h0)
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_insert_self ..)
      exact convexHull_mono sub (cover k0 h0 px)
  · apply convexHull_mono
    exact Finset.coe_subset.mpr (insert_subset (mem_union_right _ hu)
      (insert_subset (mem_union_right _ hv) subset_union_left))

#print axioms common_triangle_base
end E107CommonBase
