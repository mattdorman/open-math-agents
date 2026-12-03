import HullChord

/-! # A full nontriangular H2 instance whose heptagons are all interior

This 33-point rational configuration admits heptagons and none of them
contains a vertex incident to an ambient supporting edge. The coordinates are
a sign-preserving integer realization of a one-point replacement in the
published rational control. A radial positive-chain rank table excludes each
of the four possible hull labels. The rank argument and witness interpretation
are adapted from the public CornerObstruction module in this research directory.
-/
namespace E107InteriorExample
open Finset E107AdjacentHull E107HullChord
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev I := Fin 33
private def xs : Array ℤ := #[0,1,2385613329271010599290407289575112919898,2385613329271010655915856093323478984054,15019249493105482610574507032288894362495790,15019249501505642418663465483159884469298460,15019253602808791221359646813249946186590951,15019253602808806587538926575045020082667660,34281242521125654510573954308811066679538160,34281242521125654510573954308811066799665923,61088115543782924777985108918494915972533229,61089515165190570122980711479724183260685464,72264057285463063620022127247961784430891734,72355652020934104345381979118476387804531232,72356112085553174208675609708705084149385040,77560904130272909118284552806403237532414763,77617172764408751460162644133564842423510285,77675284938276890499169783569668440429857029,77679123342540461590024904697497528665839438,77679192264923676596714153799704823040243342,77679192273251989941064608795674285671541297,78830249452406870883919175033296208131596357,78832679662360496627987330099297576401146795,79221585605240110082481620801830834297106682,84224599901254449787473317123414123850573926,61089515154646747928803435092362563182795900,85549244541391394095132174237377356593471037,85562610533920964275962235587721395730734393,88875959098412007743495690672128406827060126,88875959325228846553140895192664557451292157,88883898967039972340614607722410559923135000,88883898967041106083130276636108676493057639,89202980794122492566142873090593446023921664]
private def ys : Array ℤ := #[89202980794122492566142873090593446023921664,93049120863214886674278609132921755336784,93049265275905258063747950078609011356633,93049265275905258063751400826490008842710,76558125534166557768381093690152949714198,76558125524941714927879996983890693799713,76558126480819820964158781528069807452729,76558126480819804089415297717188825182486,80842376622123952196460579939374862270786,80842376622123952196460579939374862087412,100347811553725283345317424789050726525686,100347441175025651508500959842357087504109,97452883620386812131545874849655654145068,97429157746587317632319129224789592623456,132838027843229715503224903676515367316243,139959570843274526424812720657244692332825,73968840619731464896147209483550355686736,7237723588985416314932887616959005229421,7746051938786411469484963122356271077008,7746562120715391743097508584090601790077,7746562182279246184532571923586668625320,113264156330777495808937894570950037961132,113259256400643432719277701626984728222330,19148111190875452902805544752553878333443,0,100347441198975092629320098017455752355999,103267570458876908810085759989432241995761,103269166160351062131280389527009532258822,92995017607556957086740898157764302101219,92995017658035294296715305595401002712613,92992905543901914493517832795939699494555,92992905543902166749623804777970755727870,93049120863214886674278609132921755336784]
def xx (i:I) : ℤ := xs[i.val]!
def yy (i:I) : ℤ := ys[i.val]!
def ar (i j k:I) : ℤ := (xx j-xx i)*(yy k-yy i)-(yy j-yy i)*(xx k-xx i)
def qr (i j k l:I) : ℤ := ar i j k*ar i j l*ar i k l*ar j k l
def indexPoly (A:Finset I) : Prop := ∀ i∈A,∀ j∈A,∀ k∈A,∀ l∈A,0≤qr i j k l
def checked (A:List I) : Bool := A.all (fun i => A.all (fun j => A.all (fun k => A.all (fun l => decide (0≤qr i j k l)))))
private theorem of_checked {A:List I} (ok:checked A=true) : indexPoly A.toFinset := by
  simpa only [checked, List.all_eq_true, decide_eq_true_eq, indexPoly, List.mem_toFinset] using ok

def emb : I ↪ Point where
  toFun i := ((xx i:ℚ),(yy i:ℚ))
  inj' := by
    have hx : ∀ i j:I, xx i=xx j → i=j := by decide +kernel
    intro i j eq; apply hx i j
    have e:=congrArg Prod.fst eq
    change (xx i:ℚ) = (xx j:ℚ) at e
    exact_mod_cast e
def S : Finset Point := univ.map emb
private theorem mapped (i:I) : emb i∈S := mem_map.mpr ⟨i,mem_univ _,rfl⟩
theorem forms (i j k:I) : area (emb i) (emb j) (emb k)=(ar i j k:ℚ) := by
  change ((xx j:ℚ)-xx i)*((yy k:ℚ)-yy i)-((yy j:ℚ)-yy i)*((xx k:ℚ)-xx i)=_
  simp [ar]
private theorem quads (i j k l:I) : four (emb i) (emb j) (emb k) (emb l)=(qr i j k l:ℚ) := by
  simp [four,qr,forms]
private theorem poly_iff (A:Finset I) : Poly (A.map emb) ↔ indexPoly A := by
  constructor
  · intro poly i hi j hj k hk l hl
    have good:=poly _ (mem_map.mpr ⟨_,hi,rfl⟩) _ (mem_map.mpr ⟨_,hj,rfl⟩)
      _ (mem_map.mpr ⟨_,hk,rfl⟩) _ (mem_map.mpr ⟨_,hl,rfl⟩)
    rw [quads] at good; exact_mod_cast good
  · intro poly u hu v hv w hw t ht
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hu; obtain ⟨j,hj,rfl⟩:=mem_map.mp hv
    obtain ⟨k,hk,rfl⟩:=mem_map.mp hw; obtain ⟨l,hl,rfl⟩:=mem_map.mp ht
    rw [quads]; exact_mod_cast poly i hi j hj k hk l hl

private theorem general : GP S := by
  have nz : ∀ i j k:I, i≠j → i≠k → j≠k → ar i j k≠0 := by decide +kernel
  intro x hx y hy z hz xy xz yz
  obtain ⟨i,_,rfl⟩:=mem_map.mp hx; obtain ⟨j,_,rfl⟩:=mem_map.mp hy
  obtain ⟨k,_,rfl⟩:=mem_map.mp hz
  rw [forms]
  exact_mod_cast nz i j k (fun eq=>xy (congrArg emb eq)) (fun eq=>xz (congrArg emb eq)) (fun eq=>yz (congrArg emb eq))
private theorem edge_of {a b:I} (diff:a≠b) (sg:∀ z:I, z≠a → z≠b → 0<ar a b z) : Edge S (emb a) (emb b) := by
  refine ⟨mapped _,mapped _,emb.injective.ne diff,?_⟩
  intro z hz za zb; obtain ⟨k,_,rfl⟩:=mem_map.mp hz
  rw [forms];exact_mod_cast sg k (fun eq=>za (congrArg emb eq)) (fun eq=>zb (congrArg emb eq))
def Radial (T:Finset Point) (r:Point) : Prop := ∃ A B:Finset Point,
  (A⊆T ∧ A.card+1=7 ∧ r∈A ∧ Poly A) ∧ (B⊆T ∧ B.card+1=7 ∧ r∈B ∧ Poly B) ∧
  ∀x∈A,x≠r → ∀y∈B,y≠r → 0≤area r x y
def Repairs (T:Finset Point) (a b:Point) : Prop := ∀ z∈T,z≠a → z≠b →
  ∃ A⊆T.erase z, A.card+1=7 ∧ Poly A ∧ ((a∈A ∧ b∉A) ∨ (b∈A ∧ a∉A))
private theorem radial_of (i:I) (A B:List I)
    (hs:A.toFinset.card+1=7 ∧ B.toFinset.card+1=7) (mem:i∈A.toFinset ∧ i∈B.toFinset)
    (poly:checked A=true ∧ checked B=true)
    (ord:∀ x∈A.toFinset,x≠i → ∀y∈B.toFinset,y≠i → 0≤ar i x y) : Radial S (emb i) := by
  refine ⟨A.toFinset.map emb,B.toFinset.map emb,
    ⟨map_subset_map.mpr (subset_univ _),by simpa only [card_map] using hs.1,by simpa using mem.1,(poly_iff _).mpr (of_checked poly.1)⟩,
    ⟨map_subset_map.mpr (subset_univ _),by simpa only [card_map] using hs.2,by simpa using mem.2,(poly_iff _).mpr (of_checked poly.2)⟩,?_⟩
  intro x hx xi y hy yi
  obtain ⟨j,jm,rfl⟩:=mem_map.mp hx;obtain ⟨k,km,rfl⟩:=mem_map.mp hy
  rw [forms];exact_mod_cast ord j jm (fun eq=>xi (congrArg emb eq)) k km (fun eq=>yi (congrArg emb eq))
private theorem repairs_of {n:ℕ} (a b:I) (bags:Fin n → List I)
    (valid:∀i, (bags i).toFinset.card+1=7 ∧ checked (bags i)=true ∧
       ((a∈(bags i).toFinset ∧ b∉(bags i).toFinset) ∨ (b∈(bags i).toFinset ∧ a∉(bags i).toFinset)))
    (cover:∀z:I,z≠a → z≠b → ∃i:Fin n,z∉(bags i).toFinset) : Repairs S (emb a) (emb b) := by
  intro z hz za zb;obtain ⟨k,_,rfl⟩:=mem_map.mp hz
  obtain ⟨i,miss⟩:=cover k (fun eq=>za (congrArg emb eq)) (fun eq=>zb (congrArg emb eq))
  have v:=valid i
  refine ⟨(bags i).toFinset.map emb,?_,by simpa only [card_map] using v.1,(poly_iff _).mpr (of_checked v.2.1),by simpa using v.2.2⟩
  intro x hx;obtain ⟨j,hj,rfl⟩:=mem_map.mp hx
  exact mem_erase.mpr ⟨emb.injective.ne (fun eq=>miss (eq ▸ hj)),mapped j⟩

private theorem ra : Radial S (emb 32) := by
  apply radial_of _ ([10,11,14,15,29,32]) ([4,5,6,9,16,32]) <;> decide +kernel
private theorem rb : Radial S (emb 0) := by
  apply radial_of _ ([0,1,2,3,10,14]) ([0,15,21,22,26,27]) <;> decide +kernel
private theorem rc : Radial S (emb 1) := by
  apply radial_of _ ([1,2,4,5,17,18]) ([0,1,2,3,10,14]) <;> decide +kernel
private def abRows : Array (List I) := #[[0,1,2,3,10,14],[0,4,5,6,11,15]]
private theorem abRepairs : Repairs S (emb 32) (emb 0) := by
  apply repairs_of _ _ (fun i : Fin 2=>abRows[i.val]!) <;> decide +kernel
private def bcRows : Array (List I) := #[[0,2,4,6,10,14],[0,3,5,7,11,15]]
private theorem bcRepairs : Repairs S (emb 0) (emb 1) := by
  apply repairs_of _ _ (fun i : Fin 2=>bcRows[i.val]!) <;> decide +kernel

theorem satisfies_nontriangular_step : GP (S∪S) ∧ S.card=33 ∧ 8≤(S∩S).card ∧
    ((emb 32 ≠ emb 1) ∧ Edge (S∪S) (emb 32) (emb 0) ∧ Edge (S∪S) (emb 0) (emb 1)) ∧
    (emb 32∈S ∧ emb 0∈S ∧ emb 1∈S) ∧ (∃z∈S,area (emb 1) (emb 32) z<0) ∧
    Radial S (emb 32) ∧ Radial S (emb 0) ∧ Radial S (emb 1) ∧
    Repairs S (emb 32) (emb 0) ∧ Repairs S (emb 0) (emb 1) := by
  have ct : S.card=33 := by simp [S]
  rw [union_self,inter_self]
  refine ⟨general,ct,by omega,⟨emb.injective.ne (by decide),edge_of (by decide) (by decide +kernel),
    edge_of (by decide) (by decide +kernel)⟩,⟨mapped _,mapped _,mapped _⟩,?_,ra,rb,rc,abRepairs,bcRepairs⟩
  refine ⟨emb 4,mapped _,?_⟩
  rw [forms];exact_mod_cast (by decide +kernel : ar 1 32 4 < 0)


private def seven : List I := [10,11,12,13,14,15,21]
theorem actual_heptagon : ∃ V⊆S,V.card=7 ∧ Poly V := by
  refine ⟨seven.toFinset.map emb,map_subset_map.mpr (subset_univ _),?_,(poly_iff _).mpr (of_checked ?_)⟩
  · rw [card_map]; decide +kernel
  · decide +kernel

private theorem rank_failure (ar : I → I → I → ℤ) (sc : I → I → ℕ)
    (radial : ∀i j:I, 0 < i → i<j → 0 < ar 0 i j)
    (bounded : ∀i j:I, 0 < i → i<j → 2 ≤ sc i j ∧ sc i j ≤ 5)
    (grows : ∀i j k:I, 0 < i → i<j → j<k → 0≤ar i j k → sc i j < sc j k)
    (V:Finset I) (has:0∈V) (sz:V.card=7)
    (poly:∀i∈V,∀j∈V,∀k∈V,∀l∈V,0≤ar i j k * ar i j l * ar i k l * ar j k l) : False := by
  have six : (V.erase 0).card=6 := by have h:=card_erase_add_one has;omega
  let v := (V.erase 0).orderEmbOfFin six
  have member (i : Fin 6) : v i∈V.erase 0 := (V.erase 0).orderEmbOfFin_mem six i
  have nz (i : Fin 6) : 0<v i := Fin.pos_iff_ne_zero.mpr (mem_erase.mp (member i)).1
  have old (i : Fin 6) : v i∈V := (mem_erase.mp (member i)).2
  have chain (i j k:Fin 6) (ij:i<j) (jk:j<k) : sc (v i) (v j) < sc (v j) (v k) := by
    have uv:=v.strictMono ij;have vw:=v.strictMono jk
    have q:=poly 0 has (v i) (old i) (v j) (old j) (v k) (old k)
    have product:=mul_pos (mul_pos (radial _ _ (nz i) uv) (radial _ _ (nz i) (uv.trans vw))) (radial _ _ (nz j) vw)
    apply grows _ _ _ (nz i) uv vw
    by_contra! negative
    exact (not_lt_of_ge q) (mul_neg_of_pos_of_neg product negative)
  have e0:=chain 0 1 2 (by decide) (by decide)
  have e1:=chain 1 2 3 (by decide) (by decide)
  have e2:=chain 2 3 4 (by decide) (by decide)
  have e3:=chain 3 4 5 (by decide) (by decide)
  have low:=(bounded (v 0) (v 1) (nz 0) (v.strictMono (by decide))).1
  have top:=(bounded (v 4) (v 5) (nz 4) (v.strictMono (by decide))).2
  omega



private theorem transfer (v : I ↪ I) (onto : ∀i:I, ∃j:I, v j=i)
    (score : I → I → ℕ)
    (radial : ∀i j:I, 0 < i → i<j → 0 < ar (v 0) (v i) (v j))
    (bounded : ∀i j:I, 0 < i → i<j → 2 ≤ score i j ∧ score i j ≤ 5)
    (grows : ∀i j k:I, 0 < i → i<j → j<k → 0≤ar (v i) (v j) (v k) → score i j < score j k)
    (V:Finset Point) (sub:V⊆S) (size:V.card=7) (hit:emb (v 0)∈V) (poly:E107AdjacentHull.Poly V) : False := by
  classical
  let map := v.trans emb
  let W := univ.filter (fun j:I => map j∈V)
  have eq : W.map map=V := by
    ext t;constructor
    · intro z;obtain ⟨k,km,rfl⟩:=mem_map.mp z;exact (mem_filter.mp km).2
    · intro z;obtain ⟨i,_,rfl⟩:=mem_map.mp (sub z)
      obtain ⟨j,eq⟩:=onto i;subst i
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,z⟩,rfl⟩
  have sz : W.card=7 := by simpa only [card_map] using (congrArg Finset.card eq).trans size
  apply rank_failure (fun i j k=>ar (v i) (v j) (v k)) score radial bounded grows W
    (mem_filter.mpr ⟨mem_univ _,hit⟩) sz
  intro i hi j hj k hk l hl
  have q:=poly (map i) (mem_filter.mp hi).2 (map j) (mem_filter.mp hj).2 (map k) (mem_filter.mp hk).2 (map l) (mem_filter.mp hl).2
  change 0 ≤ four (emb (v i)) (emb (v j)) (emb (v k)) (emb (v l)) at q
  have areas (i j k:I) : area (emb i) (emb j) (emb k)=(ar i j k:ℚ) := by
    change ((xx j:ℚ)-xx i)*((yy k:ℚ)-yy i)-((yy j:ℚ)-yy i)*((xx k:ℚ)-xx i)=_
    simp [ar]
  simp only [four,areas] at q
  exact_mod_cast q

private def orders : Array (Array I) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,25,11,12,13,14,16,17,15,18,19,20,21,22,23,24,26,27,28,29,30,31,32],
  #[1,24,17,18,19,20,5,4,7,6,23,9,8,16,30,31,28,29,32,13,2,3,12,27,26,11,25,10,22,21,14,15,0],
  #[24,32,31,30,29,28,27,26,0,22,15,21,16,14,13,12,11,25,10,23,9,8,20,19,18,7,6,5,4,17,3,2,1],
  #[32,0,15,27,26,14,21,22,13,12,10,25,11,3,2,1,29,28,31,30,8,9,6,7,4,5,16,18,19,20,23,17,24]]
private def packed : Array (Array ℕ) := #[
  #[0x0,0x2492492492492492492492480,0x24926d26d24d269b6d2492600,0x24929129125128a4912492000,0x36db6d36d24d36db6db6d0000,0x36db6d36d24d36db6db6c0000,0x36db91391251392491b400000,0x36db91391251392491b000000,0x3924912912513924910000000,0x3924913912513924900000000,0x2492492b52552a92400000000,0x36db6d2b52552ada000000000,0x36db6d2b52553ad8000000000,0x2492b52b52552b00000000000,0x2492b52b52552a00000000000,0x2492492492552000000000000,0x4924912912510000000000000,0x36db6db6db6c0000000000000,0x2492492492400000000000000,0x36db6db6db000000000000000,0x492491b918000000000000000,0x492491b900000000000000000,0x36db6da600000000000000000,0x46db912000000000000000000,0x4924918000000000000000000,0x4924900000000000000000000,0x36dba00000000000000000000,0x36db000000000000000000000,0x4920000000000000000000000,0x4900000000000000000000000,0x5a00000000000000000000000,0x5000000000000000000000000,0x0],
  #[0x0,0x2492492492492492492492480,0x249249249b492492492492400,0x36d26da4db69249b69b6d2000,0x36db6db6db6db6db69b6d0000,0x36db6db6db6db6db69b6c0000,0x24924924a4492492492800000,0x24924924ad492492492000000,0x36db6db6e46924924a0000000,0x36db6db6ed692492480000000,0x36db6db6db6db6db600000000,0x36db6db6e469b6d4000000000,0x36db6db6ed69b6d0000000000,0x371b9237248db6c0000000000,0x49249249248a4600000000000,0x49249249248a4000000000000,0x4924b6c92d898000000000000,0x4924b6c92d880000000000000,0x4924924924800000000000000,0x4924b6c96d000000000000000,0x2492492490000000000000000,0x36db6db6c0000000000000000,0x4924b6c800000000000000000,0x5b6db6d000000000000000000,0x5b6db68000000000000000000,0x4924b00000000000000000000,0x4924a00000000000000000000,0x4924000000000000000000000,0x5b68000000000000000000000,0x5b40000000000000000000000,0x5800000000000000000000000,0x5000000000000000000000000,0x0],
  #[0x0,0x2492492492492492492492480,0x249b6db6db692493492492600,0x24a38dc924892494492492000,0x36db6db6db6db493492498000,0x36e48dc9248db494492480000,0x36db6db6db6db6db69a600000,0x49249249248db91c69a000000,0x36db6db6db6db6db6d8000000,0x4924924924924914680000000,0x36db6dc91b8db6db800000000,0x4924924924924914000000000,0x24aa495b52a92490000000000,0x4924924924924900000000000,0x36eb6ddb5badb600000000000,0x492c925b64adb000000000000,0x492c925b64ad0000000000000,0x492c925b64ac0000000000000,0x492c925b64a00000000000000,0x24aa492492000000000000000,0x36eb6ddb50000000000000000,0x36eb6ddb40000000000000000,0x24aa493600000000000000000,0x24aa494000000000000000000,0x24aa490000000000000000000,0x36ec8c0000000000000000000,0x492c800000000000000000000,0x36eb000000000000000000000,0x4928000000000000000000000,0x2480000000000000000000000,0x5a00000000000000000000000,0x5000000000000000000000000,0x0],
  #[0x0,0x2492492492492492492492480,0x34db6924926db4924926d3600,0x2492492492924492492492000,0x36db6db6db9246da49b490000,0x36db6db6db6db6db6db6c0000,0x46db6db6db9246db6db800000,0x36db6db6db9246db6db000000,0x4924912492924492490000000,0x492491b6db9246da480000000,0x492491b6db9246dc800000000,0x492491b6dbb6d6dc000000000,0x492495b6dbb6d6d8000000000,0x49249249249246c0000000000,0x4924924924924600000000000,0x4924924924924000000000000,0x2492492492b50000000000000,0x36db6db49bb40000000000000,0x2492492492400000000000000,0x36db6da49b000000000000000,0x49249524a0000000000000000,0x4964952480000000000000000,0x496495b800000000000000000,0x496495b000000000000000000,0x4964960000000000000000000,0x4964940000000000000000000,0x4924800000000000000000000,0x596d000000000000000000000,0x5968000000000000000000000,0x5940000000000000000000000,0x5800000000000000000000000,0x5000000000000000000000000,0x0]]

private def perm (q : Fin 4) (i : I) : I := (orders[q.val]!)[i.val]!
private def score (q : Fin 4) (i j : I) : ℕ := (((packed[q.val]!)[i.val]!) >>> (3*j.val)) &&& 7
private theorem perm_injective : ∀ q : Fin 4,∀ i j:I,perm q i=perm q j → i=j := by decide +kernel
private def view (q : Fin 4) : I ↪ I := ⟨perm q,fun i j eq=>perm_injective q i j eq⟩

private theorem radial_ok : ∀q : Fin 4,∀i:I,0 < i → ∀j:I,i<j →
    0<ar (perm q 0) (perm q i) (perm q j) := by decide +kernel
private theorem rank_ok : ∀q : Fin 4,∀i:I,0 < i → ∀j:I,i<j →
    2 ≤ score q i j ∧ score q i j≤5 := by decide +kernel
private theorem advance_ok : ∀q : Fin 4,∀i:I,0 < i → ∀j:I,i<j → ∀k:I,j<k →
    0≤ar (perm q i) (perm q j) (perm q k) → score q i j < score q j k := by decide +kernel
private theorem onto : ∀q : Fin 4,∀ i:I,∃j:I,perm q j=i := by decide +kernel

private theorem omit_root (q : Fin 4) {T:Finset Point} (sub:T⊆S) (size:T.card=7) (conv:E107AdjacentHull.Poly T) :
    emb (perm q 0)∉T := by
  intro hit
  exact transfer (view q) (onto q) (score q)
    (fun i j h₁ h₂=>radial_ok q i h₁ j h₂) (fun i j h₁ h₂=>rank_ok q i h₁ j h₂)
    (fun i j k h₁ h₂ h₃=>advance_ok q i h₁ j h₂ k h₃) T sub size hit conv

private abbrev IsEdge (i j:I) := i≠j ∧ ∀k:I,k≠i → k≠j → 0<ar i j k
private theorem edge_indices {i j:I} (ed:Edge S (emb i) (emb j)) : IsEdge i j := by
  refine ⟨fun h=>ed.2.2.1 (congrArg emb h),?_⟩
  intro k ki kj
  have good := ed.2.2.2 (emb k) (mapped k) (emb.injective.ne ki) (emb.injective.ne kj)
  rw [forms] at good
  exact_mod_cast good

private theorem support_roots : ∀i j:I,IsEdge i j →
    (∃q:Fin 4,perm q 0=i) ∧ (∃q:Fin 4,perm q 0=j) := by decide +kernel

/-- Every convex heptagon avoids every vertex of the ambient convex hull. -/
theorem all_heptagons_interior {T : Finset Point} (sub : T⊆S) (size : T.card=7) (conv : E107AdjacentHull.Poly T) :
    ∀ v∈T, ¬Supported S v := by
  intro v vt supported
  obtain ⟨i,_,rfl⟩ := mem_map.mp (sub vt)
  obtain ⟨u,ed|ed⟩ := supported
  · obtain ⟨j,_,rfl⟩ := mem_map.mp ed.2.1
    obtain ⟨q,eq⟩ := (support_roots i j (edge_indices ed)).1
    exact omit_root q sub size conv (eq ▸ vt)
  · obtain ⟨j,_,rfl⟩ := mem_map.mp ed.1
    obtain ⟨q,eq⟩ := (support_roots j i (edge_indices ed)).2
    exact omit_root q sub size conv (eq ▸ vt)

def HullStrengthening : Prop :=
  let Point:=ℚ×ℚ
  let det (p q r:Point):ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let quad (p q r s:Point):ℚ := det p q r*det p q s*det p r s*det q r s
  let Poly (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,∀d∈S,0≤ quad a b c d
  let GP (S:Finset Point):Prop := ∀a∈S,∀b∈S,∀c∈S,a≠b → a≠c → b≠c → det a b c≠0
  let Edge (S:Finset Point) (a b:Point):Prop :=
    a∈S ∧ b∈S ∧ a≠b ∧ ∀z∈S,z≠a → z≠b → 0< det a b z
  let Ears (S:Finset Point) (l r u:Point):Prop := l≠u ∧ Edge S l r ∧ Edge S r u
  let Rooted (k:Nat) (S:Finset Point) (r:Point) (U:Finset Point):Prop :=
    U⊆S ∧ U.card+1=k ∧ r∈U ∧ Poly U
  let OrderedPair (r:Point) (U V:Finset Point) : Prop :=
    ∀x∈U,x≠r → ∀y∈V,y≠r → 0≤ det r x y
  let Exclusive (k:Nat) (p q:Point) (U:Finset Point):Prop :=
    U.card+1=k ∧ Poly U ∧ ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
  let Repairs (k:Nat) (T:Finset Point) (p q:Point):Prop :=
    ∀z∈T,z≠p → z≠q → ∃U⊆T.erase z,Exclusive k p q U
  let Radial (k:Nat) (T:Finset Point) (a:Point):Prop :=
    ∃U V:Finset Point,Rooted k T a U ∧ Rooted k T a V ∧ OrderedPair a U V
  ∀T U:Finset Point,∀a b c:Point,GP (T∪U) → T.card=33 → U.card=33 →
  8≤(T∩U).card → Ears (T∪U) a b c → a∈U → b∈U → c∈U → (∃z∈U,det c a z< 0) →
  Radial 7 T a → Radial 7 T b → Radial 7 T c → Repairs 7 U a b → Repairs 7 U b c →
  ∃V⊆T∪U,V.card=7 ∧ Poly V ∧ ∃z∈V,E107HullChord.Supported (T∪U) z

/-- Keep the registered H2 hypotheses and require the heptagon to contain a hull vertex. -/
theorem hull_strengthening_is_false : ¬HullStrengthening := by
  intro force
  obtain ⟨gp,card,overlap,ears,mem,out,ra,rb,rc,ab,bc⟩ := satisfies_nontriangular_step
  obtain ⟨T,sub,ct,poly,z,hit,supported⟩ := force S S (emb 32) (emb 0) (emb 1) gp card card overlap ears
    mem.1 mem.2.1 mem.2.2 out ra rb rc ab bc
  exact all_heptagons_interior (by simpa only [union_self] using sub) ct poly z hit
    (by simpa only [union_self] using supported)

#print axioms satisfies_nontriangular_step
#print axioms actual_heptagon
#print axioms all_heptagons_interior
#print axioms hull_strengthening_is_false
end E107InteriorExample
