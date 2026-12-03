import CornerObstruction

/-! # Fourteen points carry all radial and full-cloud deletion witnesses

The ambient set and its three consecutive corners are the published rational
unique-heptagon control. The deleting quantifier ranges over all 33 original
points. Each successful hexagon lies in W, whereas W has no convex heptagon.
-/
namespace E107WitnessCloud
open Finset E107AdjacentHull E107UnanchoredExample
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def members : Finset I := ([25,22,12,9,6,3,2,1,31,30,29,28,0,32] : List I).toFinset
def W : Finset Point := members.map emb

private theorem in_full (i:I) : emb i∈S := mem_map.mpr ⟨i,mem_univ _,rfl⟩
private theorem subset_full : W⊆S := map_subset_map.mpr (subset_univ members)
private theorem mapped_poly {L : List I} (good : checked L=true) : E107AdjacentHull.Poly (L.toFinset.map emb) := by
  have test : indexPoly L.toFinset := by
    simpa only [checked,List.all_eq_true,decide_eq_true_eq,indexPoly,List.mem_toFinset] using good
  intro a ha b hb c hc d hd
  obtain ⟨i,hi,rfl⟩:=mem_map.mp ha; obtain ⟨j,hj,rfl⟩:=mem_map.mp hb
  obtain ⟨k,hk,rfl⟩:=mem_map.mp hc; obtain ⟨l,hl,rfl⟩:=mem_map.mp hd
  simp only [four,forms]
  exact_mod_cast test i hi j hj k hk l hl

private theorem radial_in_W (r:I) (L R : List I)
    (ls:L.toFinset⊆members) (rs:R.toFinset⊆members)
    (card:L.toFinset.card+1=7 ∧ R.toFinset.card+1=7)
    (mem:r∈L.toFinset ∧ r∈R.toFinset) (poly:checked L=true ∧ checked R=true)
    (ord:∀i∈L.toFinset,i≠r → ∀j∈R.toFinset,j≠r → 0≤ar r i j) : Radial W (emb r) := by
  refine ⟨L.toFinset.map emb,R.toFinset.map emb,
    ⟨map_subset_map.mpr ls,by simpa only [card_map] using card.1,by simpa using mem.1,mapped_poly poly.1⟩,
    ⟨map_subset_map.mpr rs,by simpa only [card_map] using card.2,by simpa using mem.2,mapped_poly poly.2⟩,?_⟩
  intro x hx xr y hy yr
  obtain ⟨i,hi,rfl⟩:=mem_map.mp hx;obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
  rw [forms]
  exact_mod_cast ord i hi (fun h=>xr (congrArg emb h)) j hj (fun h=>yr (congrArg emb h))

def UniformRepairs (ambient cloud : Finset Point) (p q : Point) : Prop :=
  ∀ z∈ambient,z≠p → z≠q → ∃ U⊆cloud,U⊆ambient.erase z ∧ U.card=6 ∧ E107AdjacentHull.Poly U ∧
    ((p∈U ∧ q∉U) ∨ (q∈U ∧ p∉U))
private theorem repairs_in_W {n : ℕ} (a b:I) (bags:Fin n→List I)
    (valid : ∀i,(bags i).toFinset⊆members ∧ (bags i).toFinset.card=6 ∧ checked (bags i)=true ∧
       ((a∈(bags i).toFinset ∧ b∉(bags i).toFinset) ∨ (b∈(bags i).toFinset ∧ a∉(bags i).toFinset)))
    (cover : ∀z:I,z≠a → z≠b → ∃i:Fin n,z∉(bags i).toFinset) : UniformRepairs S W (emb a) (emb b) := by
  intro z hz za zb
  obtain ⟨j,_,rfl⟩:=mem_map.mp hz
  obtain ⟨i,miss⟩:=cover j (fun h=>za (congrArg emb h)) (fun h=>zb (congrArg emb h))
  obtain ⟨sub,size,good,sides⟩:=valid i
  refine ⟨(bags i).toFinset.map emb,map_subset_map.mpr sub,?_,
    by simpa only [card_map] using size,mapped_poly good,by simpa using sides⟩
  intro p hp
  obtain ⟨k,km,rfl⟩:=mem_map.mp hp
  exact mem_erase.mpr ⟨emb.injective.ne (fun eq=>miss (eq ▸ km)),in_full _⟩

private theorem radiala : Radial W (emb 32) := by
  apply radial_in_W _ ([31,30,29,28,0,32]) ([25,22,12,9,31,32]) <;> decide +kernel
private theorem radialb : Radial W (emb 0) := by
  apply radial_in_W _ ([25,22,12,9,28,0]) ([31,30,29,28,0,32]) <;> decide +kernel
private theorem radialc : Radial W (emb 1) := by
  apply radial_in_W _ ([25,22,12,3,2,1]) ([9,6,2,1,31,30]) <;> decide +kernel
private def abBags : Array (List I) := #[[25,22,12,9,31,0],[9,6,3,2,30,0],[25,22,12,6,31,0]]
private theorem abRepair : UniformRepairs S W (emb 32) (emb 0) := by
  apply repairs_in_W _ _ (fun i:Fin 3=>abBags[i.val]!) <;> decide +kernel
private def bcBags : Array (List I) := #[[25,22,12,3,2,1],[31,30,29,28,0,32]]
private theorem bcRepair : UniformRepairs S W (emb 0) (emb 1) := by
  apply repairs_in_W _ _ (fun i:Fin 2=>bcBags[i.val]!) <;> decide +kernel


private abbrev J := Fin 11
private def innerIds : Array I := #[25,22,12,9,6,3,2,31,30,29,28]
private def key (i:J) : I := innerIds[i.val]!
private def inn : J ↪ I := ⟨key,by change ∀ i j:J,key i=key j → i=j;decide +kernel⟩
private def labelPoint : J ↪ Point := inn.trans emb
private abbrev FourLabels := J × J × J × J
private def bad : List FourLabels := [
(0,3,4,5),
  (1,7,8,9),
  (2,3,6,10),
  (0,4,6,7),
  (5,8,9,10),
  (1,3,5,7),
  (1,4,6,8),
  (2,5,6,9),
  (0,7,8,10),
  (2,3,4,9),
  (1,4,5,10),
  (0,3,6,9),
  (0,7,9,10),
  (2,5,6,8),
  (0,8,9,10),
  (4,7,8,10),
  (0,3,5,8),
  (0,4,5,7),
  (1,3,4,7),
  (1,4,6,9),
  (0,3,4,8),
  (0,3,5,9),
  (0,3,6,7),
  (0,4,5,8),
  (0,5,6,7),
  (3,7,8,9),
  (3,7,9,10)]

private def catches (U : Finset J) : Bool :=
  bad.any (fun q=>decide (q.1∈U ∧ q.2.1∈U ∧ q.2.2.1∈U ∧ q.2.2.2∈U))
private theorem every_bad : ∀q∈bad,qr (key q.1) (key q.2.1) (key q.2.2.1) (key q.2.2.2)<0 := by decide +kernel
private theorem cover_seven : ∀ U∈(univ : Finset J).powersetCard 7,catches U=true := by decide +kernel

theorem no_heptagon : ¬∃ T⊆W,T.card=7 ∧ E107AdjacentHull.Poly T := by
  classical
  rintro ⟨T,tW,size,conv⟩
  have om:=E107FreeCorners.all_corners_omitted T (tW.trans subset_full) size conv
  have only : T⊆univ.map labelPoint := by
    intro z hz
    obtain ⟨i,mi,rfl⟩:=mem_map.mp (tW hz)
    have i32 : i≠32 := fun e=>om.1 (e ▸ hz)
    have i0 : i≠0 := fun e=>om.2.1 (e ▸ hz)
    have i1 : i≠1 := fun e=>om.2.2 (e ▸ hz)
    have table : ∀i∈members,i≠32 → i≠0 → i≠1 → ∃ j:J,key j=i := by decide +kernel
    obtain ⟨j,eq⟩:=table i mi i32 i0 i1
    exact mem_map.mpr ⟨j,mem_univ _,congrArg emb eq⟩
  let U:=univ.filter (fun i:J=>labelPoint i∈T)
  have eq : U.map labelPoint=T := by
    ext z
    constructor
    · intro hz;obtain ⟨i,hi,rfl⟩:=mem_map.mp hz;exact (mem_filter.mp hi).2
    · intro hz;obtain ⟨i,_,rfl⟩:=mem_map.mp (only hz)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have ct : U.card=7 := by simpa only [card_map] using (congrArg Finset.card eq).trans size
  have blocked := cover_seven U (mem_powersetCard.mpr ⟨subset_univ U,ct⟩)
  obtain ⟨q,qb,hit⟩:=List.any_eq_true.mp blocked
  obtain ⟨ha,hb,hc,hd⟩:=of_decide_eq_true hit
  have result:=conv _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2
  change 0 ≤ four (emb (key q.1)) (emb (key q.2.1)) (emb (key q.2.2.1)) (emb (key q.2.2.2)) at result
  simp only [four,forms] at result
  have notbad : 0≤qr (key q.1) (key q.2.1) (key q.2.2.1) (key q.2.2.2) := by exact_mod_cast result
  exact not_lt_of_ge notbad (every_bad q qb)

/-- All positive radial and deletion witnesses can be drawn from fourteen points;
the deletion is still permitted at any of the thirty-three ambient points. -/
theorem concentrated :
    W⊆S ∧ W.card=14 ∧ emb 32∈W ∧ emb 0∈W ∧ emb 1∈W ∧
    (∃z∈W,area (emb 1) (emb 32) z<0) ∧
    Radial W (emb 32) ∧ Radial W (emb 0) ∧ Radial W (emb 1) ∧
    UniformRepairs S W (emb 32) (emb 0) ∧ UniformRepairs S W (emb 0) (emb 1) ∧
    ¬∃ T⊆W,T.card=7 ∧ E107AdjacentHull.Poly T := by
  refine ⟨subset_full,?_,?_,?_,?_,?_,radiala,radialb,radialc,abRepair,bcRepair,no_heptagon⟩
  · change (members.map emb).card=14;rw [card_map];decide +kernel
  · exact mem_map.mpr ⟨32,by decide +kernel,rfl⟩
  · exact mem_map.mpr ⟨0,by decide +kernel,rfl⟩
  · exact mem_map.mpr ⟨1,by decide +kernel,rfl⟩
  · refine ⟨emb 25,mem_map.mpr ⟨25,by decide +kernel,rfl⟩,?_⟩
    rw [forms]
    exact_mod_cast (by decide +kernel : ar 1 32 25<0)

#print axioms no_heptagon
#print axioms concentrated
end E107WitnessCloud
