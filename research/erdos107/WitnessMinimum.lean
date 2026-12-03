import WitnessCore

/-! # Optimality of the fourteen-point witness cloud

The radial pairs at the first and third corners already force fourteen
distinct labels in this fixed ambient configuration. No deletion condition
is needed for the lower bound.
-/
namespace E107WitnessMinimum
open Finset E107AdjacentHull E107UnanchoredExample E107WitnessCloud
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def blockIds : Finset I := {31,30,29,28,0,32}
private def B : Finset Point := blockIds.map emb
private theorem bcard : B.card=6 := by rw [B,card_map];decide +kernel

private abbrev J := Fin 28
private def ids : Array I := #[32,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
private def ranks : Array ℕ := #[0x0,0x492492492492492492480,0x4924924924924db6db400,0x4924924924924db6db000,0x492492492492524890000,0x4924924924925248c0000,0x492492492492524800000,0x492492492492492000000,0x4924924924924d8000000,0x492492492492500000000,0x492492492492400000000,0x6db6db6db6db000000000,0x6db6dc9248d8000000000,0x6db6dc9248c0000000000,0x6db6dc924800000000000,0x6db6db6db000000000000,0x6db6dc918000000000000,0x6db6dc900000000000000,0x6db6db600000000000000,0x6db6dc000000000000000,0x6db6d8000000000000000,0x924900000000000000000,0x924800000000000000000,0x924000000000000000000,0x920000000000000000000,0x900000000000000000000,0x800000000000000000000,0x0]

private def label (v : J) : I := ids[v.val]!
private def height (u v:J) := (ranks[u.val]! >>> (3*v.val)) &&& 7
private def relabel : J ↪ I := ⟨label,by change ∀ i j : J,label i=label j → i=j;decide +kernel⟩
private def point : J ↪ Point := relabel.trans emb

private theorem hits_block {V : Finset Point} (inside:V⊆S) (sz:V.card=6)
    (root:emb 32∈V) (conv:E107AdjacentHull.Poly V) : ∃ v∈V,v∈B ∧ v≠emb 32 := by
  classical
  by_contra! missing
  have all : V⊆univ.map point := by
    intro v vm
    obtain ⟨i,_,rfl⟩:=mem_map.mp (inside vm)
    have allowed : i=32 ∨ i∉blockIds := by
      by_cases bi:i∈blockIds
      · exact Or.inl (emb.injective (missing _ vm (mem_map.mpr ⟨i,bi,rfl⟩)))
      · exact Or.inr bi
    have rows : ∀i:I,i=32 ∨ i∉blockIds → ∃j:J,label j=i := by decide +kernel
    obtain ⟨j,eq⟩:=rows i allowed
    exact mem_map.mpr ⟨j,mem_univ _,congrArg emb eq⟩
  let T:=univ.filter (fun i:J=>point i∈V)
  have same : T.map point=V := by
    ext v;constructor
    · intro vm;obtain ⟨i,hi,rfl⟩:=mem_map.mp vm;exact (mem_filter.mp hi).2
    · intro vm;obtain ⟨i,_,rfl⟩:=mem_map.mp (all vm)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,vm⟩,rfl⟩
  have six : T.card=6 := by simpa only [card_map] using (congrArg Finset.card same).trans sz
  have root_eq : point 0=emb 32 := congrArg emb (by decide +kernel : label 0=32)
  have zero : 0∈T := mem_filter.mpr ⟨mem_univ _,root_eq ▸ root⟩
  have five : (T.erase 0).card=5 := by have h:=card_erase_add_one zero;omega
  let v:=(T.erase 0).orderEmbOfFin five
  have member (i:Fin 5) : v i∈T.erase 0 := (T.erase 0).orderEmbOfFin_mem five i
  have nz (i:Fin 5) : 0 < v i := Fin.pos_iff_ne_zero.mpr (mem_erase.mp (member i)).1
  have inV (i:Fin 5) : point (v i)∈V := (mem_filter.mp (mem_erase.mp (member i)).2).2
  have rad : ∀i:J,0 < i → ∀j:J,i<j → 0 < ar (label 0) (label i) (label j) := by decide +kernel
  have bound : ∀i:J,0 < i → ∀j:J,i<j → 2 ≤ height i j ∧ height i j ≤ 4 := by decide +kernel
  have step : ∀i:J,0 < i → ∀j:J,i<j → ∀k:J,j<k →
      0 ≤ ar (label i) (label j) (label k) → height i j < height j k := by decide +kernel
  have grows (i j k:Fin 5) (ij:i<j) (jk:j<k) : height (v i) (v j) < height (v j) (v k) := by
    have ab:=v.strictMono ij;have bc:=v.strictMono jk
    have q:=conv _ (show point 0∈V from root_eq ▸ root) _ (inV i) _ (inV j) _ (inV k)
    change 0 ≤ four (emb (label 0)) (emb (label (v i))) (emb (label (v j))) (emb (label (v k))) at q
    simp only [four,forms] at q
    have prod := mul_pos (mul_pos (rad _ (nz i) _ ab) (rad _ (nz i) _ (ab.trans bc))) (rad _ (nz j) _ bc)
    apply step _ (nz i) _ ab _ bc
    by_contra! neg
    have bad:=mul_neg_of_pos_of_neg prod neg
    exact (not_lt_of_ge q) (by exact_mod_cast bad)
  have first := (bound _ (nz 0) _ (v.strictMono (by decide : (0:Fin 5)<1))).1
  have last := (bound _ (nz 3) _ (v.strictMono (by decide : (3:Fin 5)<4))).2
  have e0:=grows 0 1 2 (by decide) (by decide)
  have e1:=grows 1 2 3 (by decide) (by decide)
  have e2:=grows 2 3 4 (by decide) (by decide)
  omega

private theorem forced_six {C : Finset Point} (sub:C⊆S) (pair:Radial C (emb 32)) : B⊆C := by
  classical
  obtain ⟨U,V,⟨uc,us,ur,up⟩,⟨vc,vs,vr,vp⟩,ord⟩:=pair
  obtain ⟨y,yV,yB,ne⟩:=hits_block (vc.trans sub) (by omega) vr vp
  have first : U⊆B := by
    intro x ux
    by_contra xb
    have xr : x≠emb 32 := by rintro rfl;exact xb (mem_map.mpr ⟨32,by decide +kernel,rfl⟩)
    have pos:=ord x ux xr y yV ne
    obtain ⟨i,_,rfl⟩:=mem_map.mp (sub (uc ux))
    obtain ⟨j,jB,rfl⟩:=mem_map.mp yB
    have ni : i∉blockIds := fun hi=>xb (mem_map.mpr ⟨i,hi,rfl⟩)
    have nj : j≠32 := fun h=>ne (congrArg emb h)
    have signs : ∀ i:I,i∉blockIds → ∀j∈blockIds,j≠32 → ar 32 i j<0 := by decide +kernel
    rw [forms] at pos
    exact (not_lt_of_ge pos) (by exact_mod_cast signs i ni j jB nj)
  have eq : U=B := eq_of_subset_of_card_le first (by have := bcard;omega)
  exact eq ▸ uc

private theorem limited_block {V:Finset Point} (root:emb 1∈V) (conv:E107AdjacentHull.Poly V) :
    (V∩B).card≤2 := by
  classical
  by_contra! three
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩:=two_lt_card.mp three
  obtain ⟨i,iB,rfl⟩:=mem_map.mp (mem_inter.mp hx).2
  obtain ⟨j,jB,rfl⟩:=mem_map.mp (mem_inter.mp hy).2
  obtain ⟨k,kB,rfl⟩:=mem_map.mp (mem_inter.mp hz).2
  have neg : ∀i∈blockIds,∀j∈blockIds,∀k∈blockIds,
      i≠j → i≠k → j≠k → qr 1 i j k<0 := by decide +kernel
  have bad:=neg _ iB _ jB _ kB (fun e=>xy (congrArg emb e)) (fun e=>xz (congrArg emb e)) (fun e=>yz (congrArg emb e))
  have good:=conv _ root _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 _ (mem_inter.mp hz).1
  simp only [four,forms] at good
  exact (not_lt_of_ge good) (by exact_mod_cast bad)

private theorem disjoint_early {C U V:Finset Point} (sub:C⊆S) (vc:V⊆C)
    (vs:V.card+1=7) (vr:emb 1∈V) (vp:E107AdjacentHull.Poly V)
    (ord:∀x∈U,x≠emb 1 → ∀y∈V,y≠emb 1 → 0≤area (emb 1) x y) : Disjoint U B := by
  classical
  apply disjoint_left.mpr
  intro x xu xB
  obtain ⟨i,iB,rfl⟩:=mem_map.mp xB
  have i1 : i≠1 := fun e=> (show (1:I)∉blockIds by decide +kernel) (e ▸ iB)
  have subset : V.erase (emb 1)⊆V∩B := by
    intro y hy
    obtain ⟨yr,yv⟩:=mem_erase.mp hy
    refine mem_inter.mpr ⟨yv,?_⟩
    by_contra yb
    obtain ⟨j,_,rfl⟩:=mem_map.mp (sub (vc yv))
    have jB : j∉blockIds := fun m=>yb (mem_map.mpr ⟨j,m,rfl⟩)
    have signs : ∀i∈blockIds,∀j:I,j∉blockIds → j≠1 → ar 1 i j<0 := by decide +kernel
    have neg:=signs i iB j jB (fun e=>yr (congrArg emb e))
    have good:=ord (emb i) xu (emb.injective.ne i1) _ yv yr
    rw [forms] at good
    exact (not_lt_of_ge good) (by exact_mod_cast neg)
  have steps:=card_le_card subset
  have five:=card_erase_add_one vr
  have two:=limited_block vr vp
  omega

private theorem thin_overlap {U V:Finset Point} {r:Point} (gp:GP S) (us:U⊆S) (vs:V⊆S)
    (ur:r∈U) (vr:r∈V) (ord:∀x∈U,x≠r → ∀y∈V,y≠r → 0≤area r x y) : (U∩V).card≤2 := by
  classical
  by_contra! three
  have rm:=mem_inter.mpr ⟨ur,vr⟩
  have er:=card_erase_add_one rm
  obtain ⟨x,xm,y,ym,xy⟩:=one_lt_card.mp (show 1<((U∩V).erase r).card by omega)
  obtain ⟨xr,xi⟩:=mem_erase.mp xm
  obtain ⟨yr,yi⟩:=mem_erase.mp ym
  have p:=ord x (mem_inter.mp xi).1 xr y (mem_inter.mp yi).2 yr
  have q:=ord y (mem_inter.mp yi).1 yr x (mem_inter.mp xi).2 xr
  have rev : area r y x= -area r x y := by unfold area;ring
  have zero : area r x y=0 := by rw [rev] at q;linarith
  exact gp r (us ur) x (us (mem_inter.mp xi).1) y (vs (mem_inter.mp yi).2) xr.symm yr.symm xy zero

/-- The first and third radial pairs alone require fourteen points in this ambient configuration. -/
theorem radial_lower_bound {C:Finset Point} (sub:C⊆S) (ra:Radial C (emb 32)) (rc:Radial C (emb 1)) :
    14≤C.card := by
  classical
  have bC:=forced_six sub ra
  obtain ⟨U,V,⟨uc,us,ur,up⟩,⟨vc,vs,vr,vp⟩,ord⟩:=rc
  have d:=disjoint_early sub vc vs vr vp ord
  have ii : (U∪V)∩B=V∩B := by
    ext x
    by_cases ub:x∈U ∧ x∈B
    · exact (disjoint_left.mp d ub.1 ub.2).elim
    · simp only [mem_inter,mem_union];tauto
  have cap:=limited_block vr vp
  have gp : GP S := by simpa only [union_self] using satisfies_nontriangular_step.1
  have overlap:=thin_overlap gp (uc.trans sub) (vc.trans sub) ur vr ord
  have one:=card_union_add_card_inter U V
  have two:=card_union_add_card_inter (U∪V) B
  rw [ii] at two
  have inside:=card_le_card (union_subset (union_subset uc vc) bC)
  have six:=bcard
  omega

theorem exact_for_this_configuration : W.card=14 ∧
    ∀C⊆S,Radial C (emb 32) → Radial C (emb 1) → W.card≤C.card := by
  have size:=concentrated.2.1
  exact ⟨size,fun C cS a c=>size ▸ radial_lower_bound cS a c⟩

#print axioms radial_lower_bound
#print axioms exact_for_this_configuration
end E107WitnessMinimum
