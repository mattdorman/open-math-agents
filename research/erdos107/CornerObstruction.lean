import PairExtensions

/-! A rational 33-point instance of the nontriangular paired-hull step with no heptagon through its middle corner. Coordinates are a subset of the 64-point construction posted by animeinc in Erdős 107 desk note 931163. -/
namespace E107UnanchoredExample
open Finset E107AdjacentHull
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
abbrev I := Fin 33
def xs : Array ℤ := #[908633454,681475099,681475098,681475097,681475095,681475094,681475090,681475089,681475087,681475086,681475081,454316734,454316733,454316732,454316731,454316729,454316728,454316727,454316725,454316724,454316722,227158365,227158364,227158363,227158362,227158361,227158360,0,908633453,908633451,908633448,908633440,1135791805]
def ys : Array ℤ := #[-3633359567,-2042836741,-2042916297,-2042995743,-2043157524,-2043236970,-2043554914,-2043706958,-2043865833,-2043945469,-2044345635,-907463458,-907543826,-907623382,-907702828,-907915267,-907994823,-908074269,-908236050,-908315496,-908474561,-226752435,-226839561,-226919929,-226999485,-227078931,-227158360,0,-3633439013,-3633598078,-3633839365,-3634533760,-5678546756]
def ranks : Array (Array ℕ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,2,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3],#[0,0,0,0,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3],#[0,0,0,0,0,2,2,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4],#[0,0,0,0,0,0,3,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4],#[0,0,0,0,0,0,0,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4],#[0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,4,4,4,4,4,4,3,3,3,3,3,3,3,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,4,4,4,4,4,3,3,3,3,3,3,3,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,3,3,3,3,3,3,3,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,4,4,3,3,3,3,3,3,3,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,3,3,3,3,3,3,3,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,3,3,3,3,3,3,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

def xx (i:I) : ℤ := xs[i.val]!
def yy (i:I) : ℤ := ys[i.val]!
def sc (i j:I) : ℕ := (ranks[i.val]!)[j.val]!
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
  apply radial_of _ ([32,0,28,29,30,31]) ([32,31,10,20,26,27]) <;> decide +kernel
private theorem rb : Radial S (emb 0) := by
  apply radial_of _ ([0,1,2,4,7,28]) ([0,28,29,30,31,32]) <;> decide +kernel
private theorem rc : Radial S (emb 1) := by
  apply radial_of _ ([1,11,12,15,3,2]) ([1,2,4,7,28,0]) <;> decide +kernel
private def abData : Array (List I) := #[[32,28,1,2,4,7],[32,28,1,2,4,8],[32,28,1,2,5,7],[32,28,1,3,4,7],[32,28,2,3,4,7],[32,29,1,2,4,7]]
private def abBags (i:Fin 6) : List I := abData[i.val]!
private theorem abRepairs : Repairs S (emb 32) (emb 0) := by
  apply repairs_of _ _ abBags <;> decide +kernel
private def bcData : Array (List I) := #[[0,2,3,4,7,28],[0,2,3,4,8,28],[0,2,3,5,7,28],[0,4,5,6,7,28],[0,2,3,4,7,29]]
private def bcBags (i:Fin 5) : List I := bcData[i.val]!
private theorem bcRepairs : Repairs S (emb 0) (emb 1) := by
  apply repairs_of _ _ bcBags <;> decide +kernel

theorem satisfies_nontriangular_step : GP (S∪S) ∧ S.card=33 ∧ 8≤(S∩S).card ∧
    ((emb 32 ≠ emb 1) ∧ Edge (S∪S) (emb 32) (emb 0) ∧ Edge (S∪S) (emb 0) (emb 1)) ∧
    (emb 32∈S ∧ emb 0∈S ∧ emb 1∈S) ∧ (∃z∈S,area (emb 1) (emb 32) z<0) ∧
    Radial S (emb 32) ∧ Radial S (emb 0) ∧ Radial S (emb 1) ∧
    Repairs S (emb 32) (emb 0) ∧ Repairs S (emb 0) (emb 1) := by
  have ct : S.card=33 := by simp [S]
  rw [union_self,inter_self]
  refine ⟨general,ct,by omega,⟨emb.injective.ne (by decide),edge_of (by decide) (by decide +kernel),
    edge_of (by decide) (by decide +kernel)⟩,⟨mapped _,mapped _,mapped _⟩,?_,ra,rb,rc,abRepairs,bcRepairs⟩
  refine ⟨emb 27,mapped _,?_⟩
  rw [forms];exact_mod_cast (by decide +kernel : ar 1 32 27 < 0)

private theorem no_anchored_labels (V:Finset I) (has:0∈V) (sz:V.card=7) (poly:indexPoly V) : False := by
  have six : (V.erase 0).card=6 := by have h:=card_erase_add_one has;omega
  let v := (V.erase 0).orderEmbOfFin six
  have member (i : Fin 6) : v i∈V.erase 0 := (V.erase 0).orderEmbOfFin_mem six i
  have nz (i : Fin 6) : 0<v i := Fin.pos_iff_ne_zero.mpr (mem_erase.mp (member i)).1
  have old (i : Fin 6) : v i∈V := (mem_erase.mp (member i)).2
  have radial : ∀i j:I,0 < i → i<j → 0<ar 0 i j := by decide +kernel
  have bounded : ∀i j:I,0 < i → i<j → 2 ≤ sc i j ∧ sc i j≤5 := by decide +kernel
  have grows : ∀i j k:I,0 < i → i<j → j<k → 0≤ar i j k → sc i j < sc j k := by decide +kernel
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

theorem no_heptagon_at_middle (V:Finset Point) (sub:V⊆S) (size:V.card=7) (root:emb 0∈V) : ¬Poly V := by
  classical
  let U:=univ.filter (fun i:I => emb i∈V)
  have eq : U.map emb=V := by
    ext z;constructor
    · rintro hz;obtain ⟨i,hi,rfl⟩:=mem_map.mp hz;exact (mem_filter.mp hi).2
    · intro hz;obtain ⟨i,_,rfl⟩:=mem_map.mp (sub hz)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  intro poly
  have sz:U.card=7:=by simpa only [card_map] using (congrArg Finset.card eq).trans size
  exact no_anchored_labels U (mem_filter.mpr ⟨mem_univ _,root⟩) sz ((poly_iff _).mp (eq.symm ▸ poly))

def actualSeven : List I := [27,26,25,24,23,22,21]
/-- The seven specified labels give the convex heptagon in this control. -/
theorem actual_seven_spec : actualSeven.toFinset.map emb⊆S ∧
    (actualSeven.toFinset.map emb).card=7 ∧ Poly (actualSeven.toFinset.map emb) := by
  refine ⟨map_subset_map.mpr (subset_univ _),?_,(poly_iff _).mpr (of_checked (by decide +kernel))⟩
  rw [card_map];decide +kernel

theorem actual_heptagon : ∃ V⊆S,V.card=7 ∧ Poly V := ⟨_,actual_seven_spec⟩

#print axioms actual_seven_spec
#print axioms satisfies_nontriangular_step
#print axioms no_heptagon_at_middle
#print axioms actual_heptagon
end E107UnanchoredExample

namespace E107FreeCorners
open Finset E107AdjacentHull E107UnanchoredExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private def idsA : Array I := #[32,0,28,29,30,31,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
private def subsA (i:I) : I := idsA[i.val]!
private def viewA : I ↪ I := ⟨subsA, by change ∀ i j:I, subsA i=subsA j → i=j; decide +kernel⟩
private def valuesA : Array (Array ℕ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,0,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,0,0,5,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,3,4,4,4,4,4,4,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,3,3,5,5,5,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,4,5,5,5,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,5,5,5,5,5,5,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,5,5,5,5,5,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5,5,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,5,5,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def scoreA (i j:I) : ℕ := (valuesA[i.val]!)[j.val]!
private theorem omitA (V:Finset Point) (sub:V⊆S) (ct:V.card=7) (poly:E107AdjacentHull.Poly V) : emb 32∉V := by
  intro hit
  have base:viewA 0=32:=by decide +kernel
  apply transfer viewA (by decide +kernel) scoreA (by decide +kernel) (by decide +kernel) (by decide +kernel) V sub ct _ poly
  exact base.symm ▸ hit

private def idsC : Array I := #[1,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,3,2,6,5,4,10,9,8,7,32,31,30,29,28,0]
private def subsC (i:I) : I := idsC[i.val]!
private def viewC : I ↪ I := ⟨subsC, by change ∀ i j:I, subsC i=subsC j → i=j; decide +kernel⟩
private def valuesC : Array (Array ℕ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,2,2,3,3,3,3,3,3,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,2,3,3,3,3,3,3,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,3,3,3,3,3,3,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,2,3,3,3,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,3,3,3,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,3,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
private def scoreC (i j:I) : ℕ := (valuesC[i.val]!)[j.val]!
private theorem omitC (V:Finset Point) (sub:V⊆S) (ct:V.card=7) (poly:E107AdjacentHull.Poly V) : emb 1∉V := by
  intro hit
  have base:viewC 0=1:=by decide +kernel
  apply transfer viewC (by decide +kernel) scoreC (by decide +kernel) (by decide +kernel) (by decide +kernel) V sub ct _ poly
  exact base.symm ▸ hit


theorem all_corners_omitted (V:Finset Point) (sub:V⊆S) (ct:V.card=7) (poly:E107AdjacentHull.Poly V) :
    emb 32∉V ∧ emb 0∉V ∧ emb 1∉V :=
  ⟨omitA V sub ct poly,fun hit => no_heptagon_at_middle V sub ct hit poly,omitC V sub ct poly⟩

def CornerStrengthening : Prop :=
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
  ∃V⊆T∪U,V.card=7 ∧ Poly V ∧ (a∈V ∨ b∈V ∨ c∈V)

/-- The registered step's hypotheses do not imply that its seven vertices include any one of the three named corners. -/
theorem corner_strengthening_is_false : ¬ CornerStrengthening := by
  intro theta
  obtain ⟨gp,card,overlap,ears,mem,out,ra,rb,rc,ab,bc⟩ := satisfies_nontriangular_step
  obtain ⟨H,sub,ct,poly,hit⟩ := theta S S (emb 32) (emb 0) (emb 1) gp card card overlap ears
    mem.1 mem.2.1 mem.2.2 out ra rb rc ab bc
  have om := all_corners_omitted H (by simpa using sub) ct poly
  exact hit.elim om.1 (fun h=>h.elim om.2.1 om.2.2)

#print axioms all_corners_omitted
#print axioms corner_strengthening_is_false
end E107FreeCorners
