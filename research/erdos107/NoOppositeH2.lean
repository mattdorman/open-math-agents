import CornerObstruction

/-! A second binomial 33-point instance satisfying the nontriangular H2
hypotheses. The sorted source labels come from the unique-heptagon control
by replacing label 0 with label 7. The witness interpretation follows the
public CornerObstruction construction. -/

namespace E107NoOppositeControl
open Finset E107AdjacentHull
open E107UnanchoredExample (Radial Repairs)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
abbrev I := Fin 33
def sourceLabels : Array ℕ := #[1,2,3,4,5,6,7,9,11,12,14,15,16,18,19,20,21,23,28,29,31,32,36,37,39,40,41,42,50,53,55,56,62]
def xs : Array ℤ := #[227158360,227158361,227158362,227158363,227158364,227158365,454316720,454316722,454316724,454316725,454316727,454316728,454316729,454316731,454316732,454316733,454316734,681475081,681475086,681475087,681475089,681475090,681475094,681475095,681475097,681475098,681475099,908633440,908633448,908633451,908633453,908633454,1135791805]
def ys : Array ℤ := #[-227158360,-227078931,-226999485,-226919929,-226839561,-226752435,-908633440,-908474561,-908315496,-908236050,-908074269,-907994823,-907915267,-907702828,-907623382,-907543826,-907463458,-2044345635,-2043945469,-2043865833,-2043706958,-2043554914,-2043236970,-2043157524,-2042995743,-2042916297,-2042836741,-3634533760,-3633839365,-3633598078,-3633439013,-3633359567,-5678546756]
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

private theorem radial32 : Radial S (emb 32) := by
  apply radial_of _ [27,28,29,30,31,32] [0,1,6,17,27,32] <;> decide +kernel
private theorem radial31 : Radial S (emb 31) := by
  apply radial_of _ [0,1,6,17,30,31] [27,28,29,30,31,32] <;> decide +kernel
private theorem radial26 : Radial S (emb 26) := by
  apply radial_of _ [0,1,6,24,25,26] [17,21,25,26,27,28] <;> decide +kernel
private def rows32_31 : Array (List I) := #[[0,1,6,17,27,31],[2,3,7,18,28,31]]
private theorem repairs32_31 : Repairs S (emb 32) (emb 31) := by
  apply repairs_of _ _ (fun i : Fin 2 => rows32_31[i.val]!) <;> decide +kernel
private def rows31_26 : Array (List I) := #[[0,1,6,17,18,26],[2,3,7,19,20,26]]
private theorem repairs31_26 : Repairs S (emb 31) (emb 26) := by
  apply repairs_of _ _ (fun i : Fin 2 => rows31_26[i.val]!) <;> decide +kernel

/-- The actual rational point set satisfies all nontriangular H2 input
hypotheses at source labels 62, 56 and 41. -/
theorem satisfies_nontriangular_step : GP (S∪S) ∧ S.card=33 ∧ 8≤(S∩S).card ∧
    ((emb 32 ≠ emb 26) ∧ Edge (S∪S) (emb 32) (emb 31) ∧ Edge (S∪S) (emb 31) (emb 26)) ∧
    (emb 32∈S ∧ emb 31∈S ∧ emb 26∈S) ∧ (∃z∈S,area (emb 26) (emb 32) z<0) ∧
    Radial S (emb 32) ∧ Radial S (emb 31) ∧ Radial S (emb 26) ∧
    Repairs S (emb 32) (emb 31) ∧ Repairs S (emb 31) (emb 26) := by
  have ct : S.card=33 := by simp [S]
  rw [union_self,inter_self]
  refine ⟨general,ct,by omega,⟨emb.injective.ne (by decide),edge_of (by decide) (by decide +kernel),
    edge_of (by decide) (by decide +kernel)⟩,⟨mapped _,mapped _,mapped _⟩,?_,
    radial32,radial31,radial26,repairs32_31,repairs31_26⟩
  refine ⟨emb 0,mapped _,?_⟩
  rw [forms]
  exact_mod_cast (by decide +kernel : ar 26 32 0 < 0)

#print axioms satisfies_nontriangular_step
end E107NoOppositeControl
