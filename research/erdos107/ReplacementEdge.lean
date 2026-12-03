import ExtensionGeometry

/-! # One-point replacements along a supporting edge

If two distinct removals admit the same new vertex, those removals are adjacent
on the old polygon. The enlarged hull loses exactly one of the three disputed
vertices. Its surviving two form a supporting edge.
-/

namespace E107ReplacementEdge
open Finset E107AdjacentHull E107CommonBase E107ExtensionGeometry
open scoped Classical

/-- The original set and both replacements omit one member of the same triple. -/
structure ReplacementPicture (H : Finset Point) (u v w : Point) : Prop where
  oldEdge : Edge H u v ∨ Edge H v u
  onlyRemovals : ∀ s∈H, E107AdjacentHull.Poly (insert w (H.erase s)) → s=u ∨ s=v
  newHull : ∃ a b t : Point, ({a,b,t} : Finset Point)={u,v,w} ∧ a≠b ∧ a≠t ∧ b≠t ∧
    Edge (insert w H) a b ∧ E107AdjacentHull.Poly ((insert w H).erase t) ∧
    convexHull ℚ (↑(insert w H) : Set Point) = convexHull ℚ (↑((insert w H).erase t) : Set Point) ∧
    ∀ k∈(H.erase u).erase v, t∈convexHull ℚ ({k,a,b} : Set Point) ∧
      0<area k a t ∧ 0<area a b t ∧ 0<area b k t

private theorem closed_side {k a b t p q : Point} (inside : t∈convexHull ℚ ({k,a,b} : Set Point))
    (hk : 0≤area p q k) (ha : 0≤area p q a) (hb : 0≤area p q b) : 0≤area p q t := by
  let half : Set Point := {z | 0≤area p q z}
  have convex : Convex ℚ half := by
    intro x hx y hy s r hs hr sum
    change 0≤area p q (s • x+r • y)
    have affine : area p q (s • x+r • y)=s*area p q x+r*area p q y := by
      change (q.1-p.1)*(s*x.2+r*y.2-p.2)-(q.2-p.2)*(s*x.1+r*y.1-p.1)=_
      unfold area
      rw [show r=1-s by linarith]
      ring
    rw [affine]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg hr hy)
  apply convexHull_min (t:=half) _ convex inside
  intro z hz
  rcases (show z=k ∨ z=a ∨ z=b by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz) with rfl|rfl|rfl
  exacts [hk,ha,hb]

private theorem edge_from_secants {K X : Finset Point} (F : Frame K X) (large : 3≤X.card)
    (ne : K.Nonempty) {u v : Point} (ux : u∈X) (vx : v∈X) (uv : u≠v) :
    Edge (insert u (insert v K)) u v ∨ Edge (insert u (insert v K)) v u := by
  obtain ⟨k,hk⟩ := ne
  have ku : k≠u := fun e=>disjoint_left.mp F.disjoint hk (e ▸ ux)
  have kv : k≠v := fun e=>disjoint_left.mp F.disjoint hk (e ▸ vx)
  have nz := F.general u (mem_union_right _ ux) v (mem_union_right _ vx) k (mem_union_left _ hk)
    uv ku.symm kv.symm
  have pos (z : Point) (hz : z∈K) : 0<area u v k*area u v z := by
    by_cases same : k=z
    · rw [←same]
      exact mul_self_pos.mpr nz
    · exact exterior_secants F large hk hz same ux vx uv
  rcases lt_or_gt_of_ne nz with neg|plus
  · right
    refine ⟨mem_insert_of_mem (mem_insert_self ..),mem_insert_self ..,uv.symm,?_⟩
    intro z hz zv zu
    have zk := (mem_insert.mp ((mem_insert.mp hz).resolve_left zu)).resolve_left zv
    have n := ((mul_pos_iff.mp (pos z zk)).resolve_left (fun e=>neg.not_gt e.1)).2
    have swap : area v u z= -area u v z := by unfold area; ring
    rw [swap]; exact neg_pos.mpr n
  · left
    refine ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),uv,?_⟩
    intro z hz zu zv
    have zk := (mem_insert.mp ((mem_insert.mp hz).resolve_left zu)).resolve_left zv
    exact ((mul_pos_iff.mp (pos z zk)).resolve_right (fun e=>plus.not_gt e.1)).2

/-- Two successful replacements determine both the old repair edge and the exact enlarged hull. -/
theorem two_replacements {H : Finset Point} {u v w : Point} (gp : GP (insert w H))
    (old : E107AdjacentHull.Poly H) (large : 4≤H.card) (hu : u∈H) (hv : v∈H) (uv : u≠v)
    (fresh : w∉H) (blocked : ¬E107AdjacentHull.Poly (insert w H))
    (atU : E107AdjacentHull.Poly (insert w (H.erase u)))
    (atV : E107AdjacentHull.Poly (insert w (H.erase v))) : ReplacementPicture H u v w := by
  classical
  let M := insert w H
  let K := (H.erase u).erase v
  let X : Finset Point := {u,v,w}
  have vu : v∈H.erase u := mem_erase.mpr ⟨uv.symm,hv⟩
  have uv' : u∈H.erase v := mem_erase.mpr ⟨uv,hu⟩
  have plusV : insert v K=H.erase u := insert_erase vu
  have plusU : insert u K=H.erase v := by
    change insert u ((H.erase u).erase v)=_
    rw [erase_right_comm,insert_erase uv']
  have recover : insert u (insert v K)=H := by rw [plusV,insert_erase hu]
  have kSize : K.card+2=H.card := by
    have n1 := card_erase_add_one hu
    have n2 := card_erase_add_one vu
    change K.card+1=(H.erase u).card at n2
    omega
  have k2 : 2≤K.card := by omega
  have uw : u≠w := fun e=>fresh (e ▸ hu)
  have vw : v≠w := fun e=>fresh (e ▸ hv)
  have xSize : X.card=3 := by simp [X,uv,uw,vw]
  have inK {p} (m : p∈K) : p≠v ∧ p≠u ∧ p∈H := by simpa only [K,mem_erase] using m
  have inX {p} (m : p∈X) : p=u ∨ p=v ∨ p=w := by simpa only [X,mem_insert,mem_singleton] using m
  have cover : K∪X=M := by
    ext z
    simp only [K,X,M,mem_union,mem_erase,mem_insert,mem_singleton]
    grind
  have km : K⊆M := fun z hz => mem_insert_of_mem (inK hz).2.2
  have xm : X⊆M := cover ▸ subset_union_right
  have dis : Disjoint K X := by
    apply disjoint_left.mpr
    intro z zk zx
    obtain ⟨zv,zu,zh⟩ := inK zk
    rcases inX zx with rfl|rfl|rfl <;> contradiction
  have pairs : ∀a∈X,∀b∈X,a≠b → E107AdjacentHull.Poly (insert a (insert b K)) := by
    have pUV : E107AdjacentHull.Poly (insert u (insert v K)) := recover.symm ▸ old
    have pVU : E107AdjacentHull.Poly (insert v (insert u K)) := by rw [insert_comm v u]; exact pUV
    have pWU : E107AdjacentHull.Poly (insert w (insert u K)) := by rwa [plusU]
    have pUW : E107AdjacentHull.Poly (insert u (insert w K)) := by rw [insert_comm u w]; exact pWU
    have pWV : E107AdjacentHull.Poly (insert w (insert v K)) := by rwa [plusV]
    have pVW : E107AdjacentHull.Poly (insert v (insert w K)) := by rw [insert_comm v w]; exact pWV
    intro a ma b mb ne
    rcases inX ma with rfl|rfl|rfl <;> rcases inX mb with rfl|rfl|rfl <;> first | exact (ne rfl).elim | assumption
  have missing : ¬GainsThree M K := by
    rintro ⟨T,sub,_,ct,poly⟩
    have mSize : M.card=H.card+1 := card_insert_of_notMem fresh
    have eq : T=M := eq_of_subset_of_card_le sub (by omega)
    have all : E107AdjacentHull.Poly M := eq ▸ poly
    exact blocked all
  have F := frame_of_no_gain (M:=M) gp km xm dis pairs missing
  have ux : u∈X := by simp [X]
  have vx : v∈X := by simp [X]
  have wx : w∈X := by simp [X]
  have oldEdge := edge_from_secants F xSize.ge (card_pos.mp (by omega)) ux vx uv
  rw [recover] at oldEdge
  refine ⟨oldEdge,?_,?_⟩
  · intro s sh replacement
    by_contra! neither
    have sk : s∈K := mem_erase.mpr ⟨neither.2,mem_erase.mpr ⟨neither.1,sh⟩⟩
    have enough := card_erase_add_one sk
    obtain ⟨k,hk⟩ := card_pos.mp (show 0<(K.erase s).card by omega)
    obtain ⟨ks,memK⟩ := mem_erase.mp hk
    have bad := F.rooted k memK u ux v vx w wx uv uw vw
    have repairK : k∈insert w (H.erase s) := mem_insert_of_mem (mem_erase.mpr ⟨ks,(inK memK).2.2⟩)
    have repairU : u∈insert w (H.erase s) := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm neither.1,hu⟩)
    have repairV : v∈insert w (H.erase s) := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm neither.2,hv⟩)
    exact bad.not_ge (replacement k repairK u repairU v repairV w (mem_insert_self ..))
  · obtain ⟨_,a,ma,b,mb,ab,edge,tri,hull⟩ := shape_of_no_gain gp km xm dis k2 xSize.ge pairs missing
    have pairSub : ({a,b} : Finset Point)⊆X := insert_subset ma (singleton_subset_iff.mpr mb)
    have rem : (X\{a,b}).card=1 := by rw [card_sdiff_of_subset pairSub,xSize,card_pair ab]
    obtain ⟨t,other⟩ := card_eq_one.mp rem
    have tm : t∈X\{a,b} := other.symm ▸ mem_singleton_self t
    obtain ⟨tx,tn⟩ := mem_sdiff.mp tm
    have ta : t≠a := fun eq=>tn (eq ▸ mem_insert_self ..)
    have tb : t≠b := fun eq=>tn (mem_insert.mpr (Or.inr (mem_singleton.mpr eq)))
    have xeq : ({a,b,t} : Finset Point)=X := by
      apply eq_of_subset_of_card_le (insert_subset ma (insert_subset mb (singleton_subset_iff.mpr tx)))
      simp [xSize,ab,ta.symm,tb.symm]
    have tk : t∉K := fun tK=>disjoint_left.mp dis tK tx
    have er : M.erase t=insert a (insert b K) := by
      rw [←cover,←xeq]
      ext z
      simp only [mem_erase,mem_union,mem_insert,mem_singleton]
      grind
    have genuine : Edge M a b := cover ▸ edge
    refine ⟨a,b,t,xeq,ab,ta.symm,tb.symm,genuine,er.symm ▸ pairs a ma b mb ab,?_,?_⟩
    · change convexHull ℚ (M : Set Point)=convexHull ℚ (↑(M.erase t) : Set Point)
      rw [er,←cover]; exact hull
    · intro k hk
      have kM := km hk
      have aM := xm ma
      have bM := xm mb
      have tM := xm tx
      have notIn {p} (px : p∈X) : k≠p := fun eq=>disjoint_left.mp dis hk (eq ▸ px)
      have kt := notIn tx
      have ka := notIn ma
      have kb := notIn mb
      have inside := tri k hk tx
      have outer := genuine.2.2.2 k kM ka kb
      have ktArea : 0<area k a b := by
        have cyc : area k a b=area a b k := by unfold area; ring
        rwa [cyc]
      have bka : 0<area b k a := by
        have cyc : area b k a=area a b k := by unfold area; ring
        rwa [cyc]
      refine ⟨inside,lt_of_le_of_ne (closed_side inside ?_ ?_ ktArea.le)
        (gp k kM a aM t tM ka kt ta.symm).symm,genuine.2.2.2 t tM ta tb,
        lt_of_le_of_ne (closed_side inside ?_ bka.le ?_) (gp b bM k kM t tM kb.symm tb.symm kt).symm⟩
      all_goals simp [area,mul_comm]

theorem replacement_edge {H : Finset Point} {u v w : Point} (gp : GP (insert w H))
    (old : E107AdjacentHull.Poly H) (large : 4≤H.card) (hu : u∈H) (hv : v∈H) (uv : u≠v)
    (fresh : w∉H) (blocked : ¬E107AdjacentHull.Poly (insert w H))
    (atU : E107AdjacentHull.Poly (insert w (H.erase u)))
    (atV : E107AdjacentHull.Poly (insert w (H.erase v))) : Edge H u v ∨ Edge H v u :=
  (two_replacements gp old large hu hv uv fresh blocked atU atV).oldEdge

/-- Any two successful replacements on a hexagon containing an excluded corner
are the sole removals, and they give the same enlarged-hull description. -/
theorem at_excluded_corner {M H : Finset Point} {c u v w : Point} (gp : GP M)
    (within : H⊆M) (six : H.card=6) (corner : c∈H) (extra : w∈M) (fresh : w∉H)
    (excluded : ∀S⊆M, S.card=7 → E107AdjacentHull.Poly S → c∉S)
    (old : E107AdjacentHull.Poly H) (hu : u∈H) (hv : v∈H) (uv : u≠v)
    (atU : E107AdjacentHull.Poly (insert w (H.erase u)))
    (atV : E107AdjacentHull.Poly (insert w (H.erase v))) : ReplacementPicture H u v w := by
  have sub := insert_subset extra within
  have localGP : GP (insert w H) := fun p hp q hq r hr=>gp p (sub hp) q (sub hq) r (sub hr)
  have blocked : ¬E107AdjacentHull.Poly (insert w H) := fun poly=>
    excluded _ sub (by rw [card_insert_of_notMem fresh,six]) poly (mem_insert_of_mem corner)
  exact two_replacements localGP old (by omega) hu hv uv fresh blocked atU atV

/-- A nonconvex one-point extension has at most two old vertices whose removal
restores convexity. At size two the two vertices form an edge of the old polygon. -/
theorem successful_removals_card_le_two {H : Finset Point} {w : Point} (gp : GP (insert w H))
    (old : E107AdjacentHull.Poly H) (large : 4≤H.card) (fresh : w∉H)
    (blocked : ¬E107AdjacentHull.Poly (insert w H)) :
    (H.filter (fun s=>E107AdjacentHull.Poly (insert w (H.erase s)))).card≤2 := by
  classical
  let R := H.filter fun s=>E107AdjacentHull.Poly (insert w (H.erase s))
  by_contra! above
  change 2<R.card at above
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1<R.card by omega)
  have data := two_replacements gp old large (mem_filter.mp hu).1 (mem_filter.mp hv).1 uv fresh blocked
    (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have sub : R⊆{u,v} := by
    intro s sr
    rcases data.onlyRemovals s (mem_filter.mp sr).1 (mem_filter.mp sr).2 with rfl|rfl <;> simp
  have bound := card_le_card sub
  rw [card_pair uv] at bound
  omega

/-- Even without naming two replacements, an excluded-corner hexagon admits at most
two successful removals for each outside point. -/
theorem excluded_corner_removal_bound {M H : Finset Point} {c w : Point} (gp : GP M)
    (within : H⊆M) (six : H.card=6) (corner : c∈H) (extra : w∈M) (fresh : w∉H)
    (excluded : ∀S⊆M, S.card=7 → E107AdjacentHull.Poly S → c∉S)
    (old : E107AdjacentHull.Poly H) :
    (H.filter (fun s=>E107AdjacentHull.Poly (insert w (H.erase s)))).card≤2 := by
  have sub := insert_subset extra within
  have localGP : GP (insert w H) := fun p hp q hq r hr=>gp p (sub hp) q (sub hq) r (sub hr)
  exact successful_removals_card_le_two localGP old (by omega) fresh
    (fun poly=>excluded _ sub (by rw [card_insert_of_notMem fresh,six]) poly (mem_insert_of_mem corner))

#print axioms excluded_corner_removal_bound
#print axioms two_replacements
#print axioms successful_removals_card_le_two
#print axioms replacement_edge
#print axioms at_excluded_corner
end E107ReplacementEdge
