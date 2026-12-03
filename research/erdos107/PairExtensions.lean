import Mathlib

/-! # Pair extensions in the Erdős–Szekeres heptagon problem

The nontriangular 33-point step uses rational coordinates and the product of
the four triangle determinants to test a four-point set for convexity. These
lemmas give sufficient configurations for a heptagon in that predicate.
The general pair-extension theorem and its seven-point specialization use
no restriction on the relative positions of the core and the other points.
-/

namespace E107AdjacentHull
open Finset
open scoped Classical

abbrev Point := ℚ × ℚ
def area (p q r : Point) : ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def four (p q r s : Point) : ℚ := area p q r * area p q s * area p r s * area q r s
def Poly (S : Finset Point) : Prop := ∀ p∈S, ∀ q∈S, ∀ r∈S, ∀ s∈S, 0≤four p q r s
def GP (S : Finset Point) : Prop := ∀ p∈S, ∀ q∈S, ∀ r∈S, p≠q → p≠r → q≠r → area p q r≠0
def Edge (S : Finset Point) (p q : Point) : Prop :=
  p∈S ∧ q∈S ∧ p≠q ∧ ∀ z∈S, z≠p → z≠q → 0<area p q z

def Faces (p : Point) (S : Finset Point) : Prop :=
  ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, 0 ≤ four p q r s

def Pairs (p q : Point) (S : Finset Point) : Prop :=
  ∀ r ∈ S, ∀ s ∈ S, 0 ≤ four p q r s

private theorem area_swap12 (p q r : Point) : area q p r = -area p q r := by
  unfold area
  ring

private theorem area_swap23 (p q r : Point) : area p r q = -area p q r := by
  unfold area
  ring

theorem quad_swap12 (p q r s : Point) : four q p r s = four p q r s := by
  unfold four
  rw [area_swap12 p q r, area_swap12 p q s]
  ring

theorem quad_swap23 (p q r s : Point) : four p r q s = four p q r s := by
  unfold four
  rw [area_swap23 p q r, area_swap12 q r s]
  ring

theorem quad_swap34 (p q r s : Point) : four p q s r = four p q r s := by
  unfold four
  rw [area_swap23 p r s, area_swap23 q r s]
  ring

theorem faces_insert (p q : Point) (S : Finset Point) :
    Faces p (insert q S) ↔ Faces p S ∧ Pairs p q S := by
  classical
  constructor
  · intro h
    exact ⟨fun _ ha _ hb _ hc => h _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc),
      fun _ ha _ hb => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb)⟩
  · rintro ⟨three, two⟩ a ha b hb c hc
    rcases Finset.mem_insert.mp ha with ea | haS
    · subst a
      rcases Finset.mem_insert.mp hb with eb | hbS
      · subst b
        simp [four, area, mul_comm]
      rcases Finset.mem_insert.mp hc with ec | hcS
      · subst c
        simp [four, area, mul_comm]
      exact two _ hbS _ hcS
    rcases Finset.mem_insert.mp hb with eb | hbS
    · subst b
      rcases Finset.mem_insert.mp hc with ec | hcS
      · subst c
        simp [four, area, mul_comm]
      rw [quad_swap23 p q a c]
      exact two _ haS _ hcS
    rcases Finset.mem_insert.mp hc with ec | hcS
    · subst c
      rw [quad_swap34 p a q b, quad_swap23 p q a b]
      exact two _ haS _ hbS
    exact three _ haS _ hbS _ hcS

theorem poly_insert (p : Point) (S : Finset Point) :
    Poly (insert p S) ↔ Poly S ∧ Faces p S := by
  classical
  constructor
  · intro h
    exact ⟨fun _ ha _ hb _ hc _ hd => h _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc)
        _ (Finset.mem_insert_of_mem hd),
      fun _ ha _ hb _ hc => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ha)
        _ (Finset.mem_insert_of_mem hb) _ (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨oldPoly, three⟩ a ha b hb c hc d hd
    have face : Faces p (insert p S) := (faces_insert p p S).mpr
      ⟨three, fun r _ s _ => by simp [four, area]⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact face _ hb _ hc _ hd
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [quad_swap12 b a c d]
      exact face _ ha _ hc _ hd
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [quad_swap23 a c b d, quad_swap12 c a b d]
      exact face _ ha _ hb _ hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rw [quad_swap34 a b d c, quad_swap23 a d b c, quad_swap12 d a b c]
      exact face _ ha _ hb _ hc
    exact oldPoly _ ha' _ hb' _ hc' _ hd'

private theorem cycle (p q r : Point) : area p q r = area q r p := by unfold area; ring
private theorem recover {t z : ℚ} (pos : 0<t) (given : 0≤t*z) : 0≤z := by
  by_contra! neg
  exact (not_lt_of_ge given) (mul_neg_of_pos_of_neg pos neg)

/-- The two known four-point inequalities and the two supporting edges fill the missing faces. -/
private theorem ordered_faces {a b c x y : Point}
    (bcx : 0<area b c x) (bcy : 0<area b c y)
    (bxa : 0<area b x a) (bya : 0<area b y a) (bxy : 0<area b x y)
    (one : 0≤four b c x y) (two : 0≤four b x y a) :
    0≤area c x a ∧ 0≤area c y a ∧ 0≤four a c x y := by
  have cxy := recover (mul_pos (mul_pos bcx bcy) bxy) one
  have xya := recover (mul_pos (mul_pos bxy bxa) bya) two
  have id₁ : area b x y * area c x a =
      area b x a * area c x y + area b c x * area x y a := by unfold area; ring
  have id₂ : area b x y * area c y a =
      area b y a * area c x y + area b c y * area x y a := by unfold area; ring
  have cxa := recover bxy (id₁.symm ▸ add_nonneg (mul_nonneg bxa.le cxy) (mul_nonneg bcx.le xya))
  have cya := recover bxy (id₂.symm ▸ add_nonneg (mul_nonneg bya.le cxy) (mul_nonneg bcy.le xya))
  refine ⟨cxa,cya,?_⟩
  change 0 ≤ area a c x * area a c y * area a x y * area c x y
  rw [cycle a c x,cycle a c y,cycle a x y]
  exact mul_nonneg (mul_nonneg (mul_nonneg cxa cya) xya) cxy

/-- Two hexagons sharing a pentagon at the common vertex of consecutive hull edges
force the seven specified points in convex position, in the rational predicate of R3.H2. -/
theorem shared_pentagon_at_ear {M P : Finset Point} {a b c : Point}
    (gp : GP M) (ab : Edge M a b) (bc : Edge M b c) (ac : a≠c)
    (sub : P⊆M) (sz : P.card=5) (bp : b∈P) (ap : a∉P) (cp : c∉P)
    (left : Poly (insert a P)) (right : Poly (insert c P)) :
    (insert a (insert c P)).card=7 ∧ insert a (insert c P) ⊆ M ∧ Poly (insert a (insert c P)) := by
  classical
  have bca := bc.2.2.2 a ab.1 ab.2.2.1 ac
  have front (x : Point) (hx : x∈P) (xb : x≠b) : 0<area b c x :=
    bc.2.2.2 x (sub hx) xb (fun eq=>cp (eq ▸ hx))
  have back (x : Point) (hx : x∈P) (xb : x≠b) : 0<area b x a := by
    rw [←cycle a b x]
    exact ab.2.2.2 x (sub hx) (fun eq=>ap (eq ▸ hx)) xb
  have pair (x y : Point) (hx : x∈P) (hy : y∈P) (xb : x≠b) (yb : y≠b)
      (xy : 0<area b x y) : 0≤area c x a ∧ 0≤area c y a ∧ 0≤four a c x y := by
    apply ordered_faces (front x hx xb) (front y hy yb) (back x hx xb) (back y hy yb) xy
    · exact right b (mem_insert_of_mem bp) c (mem_insert_self ..) x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    · exact left b (mem_insert_of_mem bp) x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) a (mem_insert_self ..)
  have swap (x y : Point) : area b y x = -area b x y := by unfold area; ring
  have faces (x y : Point) (hx : x∈P) (hy : y∈P) (xb : x≠b) (yb : y≠b) (diff : x≠y) :
      0≤area c x a ∧ 0≤four a c x y := by
    have nz:=gp b ab.2.1 x (sub hx) y (sub hy) xb.symm yb.symm diff
    rcases lt_or_gt_of_ne nz with neg|pos
    · have pos' : 0<area b y x := by rw [swap]; exact neg_pos.mpr neg
      have h:=pair y x hy hx yb xb pos'
      have eq : four a c y x = four a c x y := quad_swap34 a c x y
      exact ⟨h.2.1,eq ▸ h.2.2⟩
    · have h:=pair x y hx hy xb yb pos
      exact ⟨h.1,h.2.2⟩
  have bface (x : Point) (hx:x∈P) (xb:x≠b) : 0≤four a c b x := by
    have pick : ∃ y∈P, y≠b ∧ y≠x := by
      by_contra! no
      have small : P⊆{b,x} := by
        intro y hy
        by_cases yb:y=b
        · simp [yb]
        · simp [no y hy yb]
      have upper:=card_le_card small
      have pairbound:=card_insert_le b ({x}:Finset Point)
      rw [card_singleton] at pairbound
      omega
    obtain ⟨y,hy,yb,yx⟩:=pick
    have cxa:=(faces x y hx hy xb yb yx.symm).1
    have eq : four a c b x = four b c x a := by unfold four area; ring
    rw [eq];unfold four
    exact mul_nonneg (mul_nonneg (mul_nonneg (front x hx xb).le bca.le) (back x hx xb).le) cxa
  have allpairs : ∀ x∈P,∀ y∈P,0≤four a c x y := by
    intro x hx y hy
    by_cases eq:x=y
    · subst y
      rw [show four a c x x=0 by unfold four area; ring]
    by_cases xb:x=b
    · subst x; exact bface y hy (Ne.symm eq)
    by_cases yb:y=b
    · subst y
      have sw : four a c x b = four a c b x := quad_swap34 a c b x
      rw [sw];exact bface x hx xb
    exact (faces x y hx hy xb yb eq).2
  have fresh:a∉insert c P:=by simp [ac,ap]
  refine ⟨by rw [card_insert_of_notMem fresh,card_insert_of_notMem cp,sz],insert_subset ab.1 (insert_subset bc.2.1 sub),?_⟩
  exact (poly_insert a (insert c P)).mpr ⟨right,(faces_insert a c P).mpr ⟨((poly_insert a P).mp left).2,allpairs⟩⟩

#print axioms shared_pentagon_at_ear
end E107AdjacentHull

namespace E107RepairClique
open Finset E107AdjacentHull
open scoped Classical

/-- For a pentad the product of its five quadruple determinants is a perfect square. -/
theorem pentad (e x y z w : Point) :
    0 ≤ four e x y z * four e x y w * four e x z w * four e y z w * four x y z w := by
  have eq : four e x y z * four e x y w * four e x z w * four e y z w * four x y z w =
    (area e x y * area e x z * area e x w * area e y z * area e y w * area e z w *
      area x y z * area x y w * area x z w * area y z w)^2 := by unfold four; ring
  rw [eq]; exact sq_nonneg _

private theorem factor {u v : ℚ} (pos : 0<u) (huv : 0≤u*v) : 0≤v := by
  by_contra! neg
  exact (not_lt_of_ge huv) (mul_neg_of_pos_of_neg pos neg)

private theorem rotate (a b c d : Point) : four a b c d = four d a b c := by
  calc
    four a b c d = four a b d c := (quad_swap34 a b c d).symm
    _ = four a d b c := (quad_swap23 a b d c).symm
    _ = four d a b c := (quad_swap12 a d b c).symm

private theorem eqzero (x y z : Point) : four x y z z=0 := by
  unfold four; rw [show area x z z=0 by unfold area; ring];ring

private theorem distinct {x y z : Point} (nz:area x y z≠0) : x≠y ∧ x≠z ∧ y≠z := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> apply nz <;> unfold area <;> ring

theorem distinct_of_four_neg {x y z w : Point} (neg : four x y z w < 0) :
    x≠y ∧ x≠z ∧ x≠w ∧ y≠z ∧ y≠w ∧ z≠w := by
  have nz := ne_of_lt neg
  change area x y z * area x y w * area x z w * area y z w ≠ 0 at nz
  have p := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).1
  have q := mul_ne_zero_iff.mp p.1
  have t := distinct q.1
  have u := distinct q.2
  exact ⟨t.1,t.2.1,u.2.1,t.2.2,u.2.2,(distinct p.2).2.2⟩

theorem quad_pos_of_gp {M : Finset Point} (gp:GP M) {a b c d : Point}
    (ha:a∈M) (hb:b∈M) (hc:c∈M) (hd:d∈M)
    (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d)
    (nonneg:0≤four a b c d) : 0<four a b c d := by
  have nz : four a b c d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (gp _ ha _ hb _ hc ab ac bc) (gp _ ha _ hb _ hd ab ad bd))
      (gp _ ha _ hc _ hd ac ad cd)) (gp _ hb _ hc _ hd bc bd cd)
  exact lt_of_le_of_ne nonneg (Ne.symm nz)

theorem adjoin_three {K:Finset Point} {x y z : Point}
    (xy:E107AdjacentHull.Poly (insert x (insert y K))) (xz:E107AdjacentHull.Poly (insert x (insert z K)))
    (yz:E107AdjacentHull.Poly (insert y (insert z K)))
    (joined:∀ k∈K,0≤four k x y z) : E107AdjacentHull.Poly (insert x (insert y (insert z K))) := by
  apply (poly_insert x _).mpr
  refine ⟨yz,(faces_insert x y _).mpr ⟨((poly_insert x _).mp xz).2,?_⟩⟩
  intro u hu v hv
  rcases mem_insert.mp hu with uz|uk
  · subst u
    rcases mem_insert.mp hv with vz|vk
    · subst v; rw [eqzero]
    · rw [rotate x y z v];exact joined v vk
  · rcases mem_insert.mp hv with vz|vk
    · subst v
      rw [show four x y u z=four x y z u from quad_swap34 x y z u,rotate x y z u]
      exact joined u uk
    · exact xy x (mem_insert_self ..) y (mem_insert_of_mem (mem_insert_self ..))
        u (mem_insert_of_mem (mem_insert_of_mem uk)) v (mem_insert_of_mem (mem_insert_of_mem vk))

/-- All quadruple tests containing a fixed exterior point determine
convexity of the old set by the five-point product identity. -/
theorem poly_of_root_faces {M X : Finset Point} {a : Point} (gp : GP M)
    (am : a∈M) (sub : X⊆M) (fresh : a∉X) (faces : Faces a X) : E107AdjacentHull.Poly X := by
  intro i hi j hj k hk l hl
  by_contra! bad
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := distinct_of_four_neg bad
  have away {t} (ht:t∈X) : a≠t := fun eq=>fresh (eq ▸ ht)
  have root {u v w} (hu:u∈X) (hv:v∈X) (hw:w∈X) (uv:u≠v) (uw:u≠w) (vw:v≠w) :=
    quad_pos_of_gp gp am (sub hu) (sub hv) (sub hw) (away hu) (away hv) (away hw)
      uv uw vw (faces _ hu _ hv _ hw)
  exact (pentad a i j k l).not_gt (mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos
    (root hi hj hk ij ik jk) (root hi hj hl ij il jl)) (root hi hk hl ik il kl))
    (root hj hk hl jk jl kl)) bad)

/-- Once the three pairs extend the core, the entire triple extends it exactly
when a single chosen core vertex forms a convex quadruple with the triple. -/
theorem triple_iff_at {K X : Finset Point} {e u v t : Point}
    (gp : GP (K∪X)) (dis : Disjoint K X) (he : e∈K)
    (pairs : ∀ x∈X, ∀ y∈X, x≠y → E107AdjacentHull.Poly (insert x (insert y K)))
    (hu : u∈X) (hv : v∈X) (ht : t∈X) (uv : u≠v) (ut : u≠t) (vt : v≠t) :
    E107AdjacentHull.Poly (insert u (insert v (insert t K))) ↔ 0≤four e u v t := by
  constructor
  · intro poly
    exact poly e (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem he))) u (mem_insert_self ..)
      v (mem_insert_of_mem (mem_insert_self ..)) t (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..)))
  · intro quad
    have separate {k p:Point} (km:k∈K) (pm:p∈X) : k≠p :=
      fun eq=>disjoint_left.mp dis km (eq.symm ▸ pm)
    have pos := quad_pos_of_gp gp (mem_union_left _ he) (mem_union_right _ hu) (mem_union_right _ hv) (mem_union_right _ ht)
      (separate he hu) (separate he hv) (separate he ht) uv ut vt quad
    apply adjoin_three (pairs u hu v hv uv) (pairs u hu t ht ut) (pairs v hv t ht vt)
    intro k hk
    by_cases eq:e=k
    · exact eq ▸ quad
    have cross {p q:Point} (pm:p∈X) (qm:q∈X) (pq:p≠q) : 0<four e k p q := by
      have poly:=pairs p pm q qm pq
      exact quad_pos_of_gp gp (mem_union_left _ he) (mem_union_left _ hk) (mem_union_right _ pm) (mem_union_right _ qm)
        eq (separate he pm) (separate he qm) (separate hk pm) (separate hk qm) pq
        (poly e (mem_insert_of_mem (mem_insert_of_mem he)) k (mem_insert_of_mem (mem_insert_of_mem hk))
          p (mem_insert_self ..) q (mem_insert_of_mem (mem_insert_self ..)))
    exact factor (mul_pos (mul_pos (mul_pos (cross hu hv uv) (cross hu ht ut)) (cross hv ht vt)) pos)
      (pentad e k u v t)

/-- If a core extends with every pair, any nonconvex four-set outside it supplies
a triple that extends the entire core. No projection or separation premise is needed. -/
theorem three_extenders {K X:Finset Point} (gp:GP (K∪X)) (dis:Disjoint K X) (old:K.Nonempty)
    (pairs:∀x∈X,∀y∈X,x≠y → E107AdjacentHull.Poly (insert x (insert y K))) (fails:¬E107AdjacentHull.Poly X) :
    ∃x∈X,∃y∈X,∃z∈X, x≠y ∧ x≠z ∧ y≠z ∧ E107AdjacentHull.Poly (insert x (insert y (insert z K))) := by
  classical
  obtain ⟨e,he⟩:=old
  obtain ⟨x,hx,y,hy,z,hz,w,hw,bad⟩ :
      ∃x∈X,∃y∈X,∃z∈X,∃w∈X,four x y z w<0 := by
    simpa only [E107AdjacentHull.Poly,not_forall,not_le,exists_prop] using fails
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := distinct_of_four_neg bad
  have pick : ∃u∈X,∃v∈X,∃t∈X,u≠v ∧ u≠t ∧ v≠t ∧ 0≤four e u v t := by
    by_cases p : 0≤four e x y z
    · exact ⟨x,hx,y,hy,z,hz,xy,xz,yz,p⟩
    by_cases q : 0≤four e x y w
    · exact ⟨x,hx,y,hy,w,hw,xy,xw,yw,q⟩
    by_cases r : 0≤four e x z w
    · exact ⟨x,hx,z,hz,w,hw,xz,xw,zw,r⟩
    by_cases s : 0≤four e y z w
    · exact ⟨y,hy,z,hz,w,hw,yz,yw,zw,s⟩
    have pq := mul_pos_of_neg_of_neg (lt_of_not_ge p) (lt_of_not_ge q)
    have rs := mul_pos_of_neg_of_neg (lt_of_not_ge r) (lt_of_not_ge s)
    have pos : 0<four e x y z * four e x y w * four e x z w * four e y z w := by
      simpa only [mul_assoc] using mul_pos pq rs
    exact False.elim ((not_lt_of_ge (pentad e x y z w)) (mul_neg_of_pos_of_neg pos bad))
  obtain ⟨u,hu,v,hv,t,ht,uv,ut,vt,quad⟩:=pick
  exact ⟨u,hu,v,hv,t,ht,uv,ut,vt,(triple_iff_at gp dis he pairs hu hv ht uv ut vt).mpr quad⟩

/-- Pairwise extensions of any nonempty convex core of size m by at least m+3 points
force a convex (m+3)-gon. -/
theorem pairwise_extensions_force {K X:Finset Point} (gp:GP (K∪X)) (dis:Disjoint K X)
    (old:K.Nonempty) (enough:K.card+3≤X.card)
    (pairs:∀x∈X,∀y∈X,x≠y → E107AdjacentHull.Poly (insert x (insert y K))) :
    ∃ H⊆K∪X, H.card=K.card+3 ∧ E107AdjacentHull.Poly H := by
  classical
  by_cases yes:E107AdjacentHull.Poly X
  · obtain ⟨H,sub,sz⟩:=X.exists_subset_card_eq enough
    exact ⟨H,sub.trans subset_union_right,sz,
      fun i hi j hj k hk l hl=>yes i (sub hi) j (sub hj) k (sub hk) l (sub hl)⟩
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,good⟩ := three_extenders gp dis old pairs yes
  have fresh {p:Point} (hp:p∈X) : p∉K := fun h=>disjoint_left.mp dis h hp
  refine ⟨insert x (insert y (insert z K)),insert_subset (mem_union_right _ hx)
    (insert_subset (mem_union_right _ hy) (insert_subset (mem_union_right _ hz) subset_union_left)),?_,good⟩
  rw [card_insert_of_notMem (by simp [xy,xz,fresh hx]),card_insert_of_notMem (by simp [yz,fresh hy]),
    card_insert_of_notMem (fresh hz)]

theorem seven_pairwise_extensions {K X:Finset Point} (gp:GP (K∪X)) (dis:Disjoint K X)
    (fourPts:K.card=4) (enough:7≤X.card)
    (pairs:∀x∈X,∀y∈X,x≠y → E107AdjacentHull.Poly (insert x (insert y K))) :
    ∃ H⊆K∪X, H.card=7 ∧ E107AdjacentHull.Poly H := by
  have old:K.Nonempty:=card_pos.mp (by omega)
  have bound:K.card+3≤X.card:=by omega
  simpa only [fourPts] using pairwise_extensions_force gp dis old bound pairs

#print axioms poly_of_root_faces
#print axioms triple_iff_at
#print axioms pairwise_extensions_force
#print axioms three_extenders
#print axioms seven_pairwise_extensions
end E107RepairClique

namespace E107RepairCliqueSharp
open Finset E107AdjacentHull E107RepairClique

private theorem blocked {K X : Finset Point} (core : K.card=4) (six : X.card=6)
    (bad : ∀k∈K,∀x∈X,∀y∈X,∀z∈X,x≠y → x≠z → y≠z → four k x y z<0) :
    ¬∃ H⊆K∪X, H.card=7 ∧ E107AdjacentHull.Poly H := by
  classical
  rintro ⟨H,sub,ct,poly⟩
  have covered : H∩K ∪ H∩X = H := by rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  have lo := card_union_le (H∩K) (H∩X)
  rw [covered,ct] at lo
  have hk : (H∩K).card ≤ 4 := core ▸ card_le_card (inter_subset_right (s₁:=H) (s₂:=K))
  have hx : (H∩X).card ≤ 6 := six ▸ card_le_card (inter_subset_right (s₁:=H) (s₂:=X))
  obtain ⟨k,km⟩:=card_pos.mp (show 0<(H∩K).card by omega)
  obtain ⟨T,ts,sz⟩:=(H∩X).exists_subset_card_eq (show 3≤(H∩X).card by omega)
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩:=card_eq_three.mp sz
  have xm:=mem_inter.mp (ts (show x ∈ ({x,y,z}:Finset Point) by simp))
  have ym:=mem_inter.mp (ts (show y ∈ ({x,y,z}:Finset Point) by simp))
  have zm:=mem_inter.mp (ts (show z ∈ ({x,y,z}:Finset Point) by simp))
  exact (not_lt_of_ge (poly k (mem_inter.mp km).1 x xm.1 y ym.1 z zm.1))
    (bad k (mem_inter.mp km).2 x xm.2 y ym.2 z zm.2 xy xz yz)

def coreList : List Point := [(6,64),(7,51),(8,36),(9,19)]
def freeList : List Point := [(0,0),(1,-1),(2,-4),(3,-9),(4,-16),(5,-25)]
def core : Finset Point := coreList.toFinset
def free : Finset Point := freeList.toFinset
private def good (A : List Point) : Bool :=
  A.all (fun p => A.all (fun q => A.all (fun r => A.all (fun s => decide (0≤four p q r s)))))
private theorem good_iff (A : List Point) : good A=true ↔ E107AdjacentHull.Poly A.toFinset := by
  simp only [good, List.all_eq_true, decide_eq_true_eq, E107AdjacentHull.Poly, List.mem_toFinset]

theorem six_can_fail : GP (core∪free) ∧ Disjoint core free ∧ core.card=4 ∧ free.card=6 ∧
    (∀x∈free,∀y∈free,x≠y → E107AdjacentHull.Poly (insert x (insert y core))) ∧
    ¬∃ H⊆core∪free, H.card=7 ∧ E107AdjacentHull.Poly H := by
  have ps : ∀x∈free,∀y∈free,x≠y → good (x::y::coreList)=true := by decide +kernel
  refine ⟨?_,?_,by decide +kernel,by decide +kernel,?_,blocked (by decide +kernel) (by decide +kernel) ?_⟩
  · unfold GP
    decide +kernel
  · rw [disjoint_left];decide +kernel
  · intro x hx y hy xy
    simpa only [core,List.toFinset_cons] using (good_iff _).mp (ps x hx y hy xy)
  · decide +kernel

#print axioms six_can_fail
end E107RepairCliqueSharp

namespace E107H2RepairGraph
open Finset E107AdjacentHull E107RepairClique
open scoped Classical

private theorem from_nonconvex_clique {M K X:Finset Point} (g:GP M) (km:K⊆M) (xm:X⊆M)
    (d:Disjoint K X) (size:K.card=4)
    (pairs:∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (bad:¬E107AdjacentHull.Poly X) :
    ∃ H⊆M, K⊆H ∧ H.card=7 ∧ E107AdjacentHull.Poly H := by
  have inside := union_subset km xm
  have gp : GP (K∪X) := fun a ha b hb c hc => g a (inside ha) b (inside hb) c (inside hc)
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,poly⟩ :=
    three_extenders gp d (card_pos.mp (by omega)) pairs bad
  have fresh {p} (hp:p∈X) : p∉K := fun h=>disjoint_left.mp d h hp
  refine ⟨insert u (insert v (insert w K)),insert_subset (xm hu) (insert_subset (xm hv) (insert_subset (xm hw) km)),
    fun _ hk=>mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hk)),?_,poly⟩
  rw [card_insert_of_notMem (by simp [uv,uw,fresh hu]),card_insert_of_notMem (by simp [vw,fresh hv]),
    card_insert_of_notMem (fresh hw),size]

/-- A seven-clique or a nonconvex clique in this graph supplies the exact H2 conclusion. -/
theorem two_exits {M K X:Finset Point} (g:GP M) (km:K⊆M) (xm:X⊆M)
    (d:Disjoint K X) (size:K.card=4)
    (pairs:∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (certificate : 7≤X.card ∨ ¬E107AdjacentHull.Poly X) :
    ∃ H⊆M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  rcases certificate with large|bad
  · have inside:=union_subset km xm
    have gp : GP (K∪X) := fun a ha b hb c hc => g a (inside ha) b (inside hb) c (inside hc)
    obtain ⟨H,h,ct,poly⟩:=seven_pairwise_extensions gp d size large pairs
    exact ⟨H,h.trans inside,ct,poly⟩
  · obtain ⟨H,h,_,ct,poly⟩:=from_nonconvex_clique g km xm d size pairs bad
    exact ⟨H,h,ct,poly⟩

/-- If a named corner cannot lie on a heptagon, every clique based at a
quadrilateral containing that corner is itself a convex set. -/
theorem cliques_at_excluded_corner {M K X:Finset Point} {c:Point}
    (g:GP M) (km:K⊆M) (xm:X⊆M) (d:Disjoint K X) (size:K.card=4) (ck:c∈K)
    (pairs:∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (excluded:∀H⊆M, H.card=7 → E107AdjacentHull.Poly H → c∉H) : E107AdjacentHull.Poly X := by
  by_contra bad
  obtain ⟨H,h,kh,ct,poly⟩:=from_nonconvex_clique g km xm d size pairs bad
  exact excluded H h ct poly (kh ck)

#print axioms two_exits
#print axioms cliques_at_excluded_corner
end E107H2RepairGraph
